#include "third_party/gl_core/gl_core_3_1.h"
#include <SDL.h>
#include <stdio.h>
#include <stdbool.h>
#include "types.h"
#include "util.h"
#include "glsl_shader.h"
#include "config.h"
#include "room3d.h"
#include "world_view.h"

#define CODE(...) #__VA_ARGS__

static SDL_Window *g_window;
static SDL_GLContext g_context;
static uint8 *g_screen_buffer;
static size_t g_screen_buffer_size;
static int g_draw_width, g_draw_height;
static unsigned int g_program, g_VAO;
static int g_crt_params_loc, g_crt_origin_loc;
static GlTextureWithSize g_texture;
static GlslShader *g_glsl_shader;
static bool g_opengl_es;

// Matches the sdl renderer's crt filter (see CrtFilter_Build in main.c).
static const float kCrtScanlineDepth = 0.28f;
static const float kCrtMaskDepth = 0.12f;

int ZeldaGetSnesHeight(void);  // main.c
const uint32 *ZeldaGetPerfNumber(void);  // main.c, 64x16 pixels or NULL

static void GL_APIENTRY MessageCallback(GLenum source,
                GLenum type,
                GLuint id,
                GLenum severity,
                GLsizei length,
                const GLchar *message,
                const void *userParam) {
  if (type == GL_DEBUG_TYPE_OTHER)
    return;

  fprintf(stderr, "GL CALLBACK: %s type = 0x%x, severity = 0x%x, message = %s\n",
          (type == GL_DEBUG_TYPE_ERROR ? "** GL ERROR **" : ""),
          type, severity, message);
  if (type == GL_DEBUG_TYPE_ERROR)
    Die("OpenGL error!\n");
}

// The flat game from further away or closer: a part of a larger picture, with the hud
// over it at its usual size. |step| is how many of its pixels there are per pixel of the screen.
static int g_remake;  // the textures of the zoom have another format, and a shader may keep up to eight of them
static GLuint g_zoom_prog, g_zoom_tex[3], g_zoom_vao, g_zoom_fbo;

static GLuint ZoomShader(GLenum type, const char *code) {
  const char *parts[2] = { g_opengl_es ? "#version 300 es\nprecision highp float;\n" : "#version 330 core\n", code };
  GLuint s = glCreateShader(type);
  glShaderSource(s, 2, parts, NULL);
  glCompileShader(s);
  GLint ok = 0;
  glGetShaderiv(s, GL_COMPILE_STATUS, &ok);
  if (!ok) {
    char log[512];
    glGetShaderInfoLog(s, sizeof(log), NULL, log);
    SDL_Log("zoom shader: %s", log);
  }
  return s;
}

static void InitZoom(GLuint vbo) {
  static const char vs[] = CODE(
  layout(location = 0) in vec3 aPos;
  layout(location = 1) in vec2 aTexCoord;
  out vec2 at;
  uniform float flip;
  void main() {
    gl_Position = vec4(aPos.x, aPos.y * flip, aPos.z, 1.0);
    at = aTexCoord;
  }
);
  static const char fs[] = CODE(
  out vec4 FragColor;
  in vec2 at;
  uniform sampler2D world;
  uniform sampler2D hud;
  uniform sampler2D number;
  uniform float has_number;
  uniform vec4 part;
  uniform vec4 sizes;
  uniform vec2 step_size;
  uniform vec4 hud_part;
  uniform vec3 crtParams;
  uniform vec2 crtOrigin;
  void main() {
    vec2 p = mix(part.xy, part.zw, at);
    if (step_size.x > 0.0) {
      vec2 f = fract(p);
      vec2 s = min(step_size, vec2(1.0));
      p = floor(p) + clamp(f / s, 0.0, 0.5) + clamp((f - 1.0) / s + 0.5, 0.0, 0.5);
    }
    vec3 c = texture(world, p / sizes.xy).rgb;
    vec2 h = at * hud_part.zw - hud_part.xy;
    if (h.x >= 0.0 && h.x < sizes.z && h.y < sizes.w) {
      vec4 t = texelFetch(hud, ivec2(h), 0);
      c = mix(c, t.rgb, t.a);
    }
    vec2 n = at * hud_part.zw - vec2(0.0, 1.0);
    if (has_number > 0.0 && n.y >= 0.0 && n.x < 64.0 && n.y < 16.0) {
      vec4 t = texelFetch(number, ivec2(n), 0);
      c = mix(c, t.rgb, t.a);
    }
    if (crtParams.z > 0.0) {
      vec2 q = gl_FragCoord.xy - crtOrigin;
      float f = fract(q.y / crtParams.z);
      c *= 1.0 - crtParams.x * (0.5 + 0.5 * cos(f * 6.2831853));
      float m = mod(q.x, 3.0);
      vec3 sel = vec3(float(m < 1.0), float(m >= 1.0 && m < 2.0), float(m >= 2.0));
      c *= vec3(1.0 - crtParams.y) + crtParams.y * sel;
    }
    FragColor = vec4(c, 1.0);
  }
);
  g_zoom_prog = glCreateProgram();
  glAttachShader(g_zoom_prog, ZoomShader(GL_VERTEX_SHADER, vs));
  glAttachShader(g_zoom_prog, ZoomShader(GL_FRAGMENT_SHADER, fs));
  glLinkProgram(g_zoom_prog);
  GLint ok = 0;
  glGetProgramiv(g_zoom_prog, GL_LINK_STATUS, &ok);
  if (!ok) {
    glDeleteProgram(g_zoom_prog);
    g_zoom_prog = 0;
    return;
  }
  glGenTextures(3, g_zoom_tex);
  glGenFramebuffers(1, &g_zoom_fbo);
  // the shaders of the user change the other one
  glGenVertexArrays(1, &g_zoom_vao);
  glBindVertexArray(g_zoom_vao);
  glBindBuffer(GL_ARRAY_BUFFER, vbo);
  glVertexAttribPointer(0, 3, GL_FLOAT, GL_FALSE, 5 * sizeof(float), (void *)0);
  glEnableVertexAttribArray(0);
  glVertexAttribPointer(1, 2, GL_FLOAT, GL_FALSE, 5 * sizeof(float), (void *)(3 * sizeof(float)));
  glEnableVertexAttribArray(1);
  glBindVertexArray(g_VAO);
}

static void ZoomTexture(int i, int width, int rows, int height, const uint32 *px) {
  static bool made[3];
  GLenum type = g_opengl_es ? GL_UNSIGNED_BYTE : GL_UNSIGNED_INT_8_8_8_8_REV;
  glActiveTexture(GL_TEXTURE0 + i);
  glBindTexture(GL_TEXTURE_2D, g_zoom_tex[i]);
  if (!made[i]) {
    made[i] = true;
    glTexImage2D(GL_TEXTURE_2D, 0, g_opengl_es ? GL_BGRA : GL_RGBA8, width, height, 0, GL_BGRA, type, NULL);
    int filter = i ? GL_NEAREST : GL_LINEAR;
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, filter);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, filter);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
  }
  glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, width, rows, GL_BGRA, type, px);
}

static void DrawZoomView(const WorldZoomView *v, int x, int y, int width, int height, bool to_texture) {
  const uint32 *number = ZeldaGetPerfNumber();
  if (number) ZoomTexture(2, 64, 16, 16, number);
  ZoomTexture(1, 256, v->hud_height, v->hud_height, v->hud);
  ZoomTexture(0, v->stride, v->height, v->max_height, v->px);  // leaves the first unit active
  glClearColor(0, 0, 0, 1);
  glClear(GL_COLOR_BUFFER_BIT);
  glViewport(x, y, width, height);
  glUseProgram(g_zoom_prog);
#define ZOOM_LOC(name) glGetUniformLocation(g_zoom_prog, name)
  glUniform1i(ZOOM_LOC("world"), 0);
  glUniform1i(ZOOM_LOC("hud"), 1);
  glUniform1i(ZOOM_LOC("number"), 2);
  glUniform1f(ZOOM_LOC("has_number"), number ? 1 : 0);
  glUniform1f(ZOOM_LOC("flip"), to_texture ? -1 : 1);  // there the first row goes at the bottom
  glUniform4f(ZOOM_LOC("part"), v->x0, v->y0, v->x1, v->y1);
  glUniform4f(ZOOM_LOC("sizes"), v->stride, v->max_height, 256, v->hud_height);
  float sharp = g_config.linear_filtering ? 0 : 1;
  glUniform2f(ZOOM_LOC("step_size"), sharp * (v->x1 - v->x0) / width, sharp * (v->y1 - v->y0) / height);
  glUniform4f(ZOOM_LOC("hud_part"), (v->screen_width - 256) * 0.5f, 0, v->screen_width, v->screen_height);
  float line_h = g_config.crt_filter && !to_texture ? height / (v->y1 - v->y0) : 0.0f;
  float depth = kCrtScanlineDepth * (line_h >= 2.0f ? 1.0f : line_h - 1.0f);
  glUniform3f(ZOOM_LOC("crtParams"), depth > 0.0f ? depth : 0.0f, kCrtMaskDepth, line_h);
  glUniform2f(ZOOM_LOC("crtOrigin"), x, y);
#undef ZOOM_LOC
  glBindVertexArray(g_zoom_vao);
  glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
}

// A shader of the user gets the picture as if the game had drawn it, with the pixels it has at this distance.
static bool DrawZoomToTexture(const WorldZoomView *v) {
  float scale = (v->y1 - v->y0) / v->screen_height;
  if (scale < 1) scale = 1;
  int width = (int)(v->screen_width * scale + 0.5f), height = (int)(v->screen_height * scale + 0.5f);
  glActiveTexture(GL_TEXTURE0);
  glBindTexture(GL_TEXTURE_2D, g_texture.gl_texture);
  glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, width, height, 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
  GLint previous;
  glGetIntegerv(GL_FRAMEBUFFER_BINDING, &previous);
  glBindFramebuffer(GL_FRAMEBUFFER, g_zoom_fbo);
  glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, g_texture.gl_texture, 0);
  bool ok = glCheckFramebufferStatus(GL_FRAMEBUFFER) == GL_FRAMEBUFFER_COMPLETE;
  if (ok) DrawZoomView(v, 0, 0, width, height, true);
  glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, 0, 0);
  glBindFramebuffer(GL_FRAMEBUFFER, previous);
  g_texture.width = width, g_texture.height = height;
  return ok;
}

// The 3d view has the number of frames and the shaders of the user too.
static GLuint g_number_prog, g_lines_prog, g_shrink_prog, g_room_fbo, g_room_tex;
static int g_room_w, g_room_h;

static GLuint LinkSimple(const char *fs) {
  static const char vs[] = CODE(
  layout(location = 0) in vec3 aPos;
  layout(location = 1) in vec2 aTexCoord;
  out vec2 at;
  void main() {
    gl_Position = vec4(aPos, 1.0);
    at = aTexCoord;
  }
);
  GLuint prog = glCreateProgram();
  glAttachShader(prog, ZoomShader(GL_VERTEX_SHADER, vs));
  glAttachShader(prog, ZoomShader(GL_FRAGMENT_SHADER, fs));
  glLinkProgram(prog);
  GLint ok = 0;
  glGetProgramiv(prog, GL_LINK_STATUS, &ok);
  if (ok) return prog;
  glDeleteProgram(prog);
  return 0;
}

static void InitRoom(void) {
  g_number_prog = LinkSimple(CODE(
  out vec4 FragColor;
  in vec2 at;
  uniform sampler2D number;
  void main() {
    FragColor = texture(number, at);
    if (FragColor.a < 0.5) discard;
  }
));
  // what the crt filter leaves of each color, as in OpenGLRenderer_Init
  g_lines_prog = LinkSimple(CODE(
  out vec4 FragColor;
  uniform vec3 crtParams;
  uniform vec2 crtOrigin;
  void main() {
    vec2 p = gl_FragCoord.xy - crtOrigin;
    float m = mod(p.x, 3.0);
    vec3 sel = vec3(float(m < 1.0), float(m >= 1.0 && m < 2.0), float(m >= 2.0));
    vec3 c = vec3(1.0 - crtParams.y) + crtParams.y * sel;
    c *= 1.0 - crtParams.x * (0.5 + 0.5 * cos(fract(p.y / crtParams.z) * 6.2831853));
    FragColor = vec4(c, 1.0);
  }
));
  // the average of |many| by |many| pixels, upside down as the pictures of the game come
  g_shrink_prog = LinkSimple(CODE(
  out vec4 FragColor;
  in vec2 at;
  uniform sampler2D room;
  uniform int many;
  void main() {
    ivec2 p = ivec2(gl_FragCoord.xy);
    p = ivec2(p.x * many, textureSize(room, 0).y - (p.y + 1) * many);
    vec3 sum = vec3(0.0);
    for (int y = 0; y < many; y++)
      for (int x = 0; x < many; x++) sum += texelFetch(room, p + ivec2(x, y), 0).rgb;
    FragColor = vec4(sum / float(many * many), 1.0);
  }
));
  glGenFramebuffers(1, &g_room_fbo);
  glGenTextures(1, &g_room_tex);
}

static void DrawRoomNumber(int x, int y, int width, int height) {
  const uint32 *px = g_number_prog && g_zoom_prog ? ZeldaGetPerfNumber() : NULL;
  if (!px) return;
  float one = (float)height / ZeldaGetSnesHeight();
  ZoomTexture(2, 64, 16, 16, px);
  glActiveTexture(GL_TEXTURE0);
  glBindTexture(GL_TEXTURE_2D, g_zoom_tex[2]);
  int top = y + height - (int)(one + 0.5f), bottom = y + height - (int)(17 * one + 0.5f);
  glViewport(x, bottom, (int)(64 * one + 0.5f), top - bottom);
  glUseProgram(g_number_prog);
  glUniform1i(glGetUniformLocation(g_number_prog, "number"), 0);
  glBindVertexArray(g_zoom_vao);
  glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
}

// The crt filter over the finished 3d view.
static void DrawRoomLines(int drawable_width, int drawable_height, int x, int y, int height) {
  float line_h = (float)height / ZeldaGetSnesHeight();
  if (!g_config.crt_filter || g_glsl_shader || !g_lines_prog || !g_zoom_prog || line_h <= 0) return;
  float depth = kCrtScanlineDepth * (line_h >= 2.0f ? 1.0f : line_h - 1.0f);
  glViewport(0, 0, drawable_width, drawable_height);
  glUseProgram(g_lines_prog);
  glUniform3f(glGetUniformLocation(g_lines_prog, "crtParams"), depth > 0.0f ? depth : 0.0f, kCrtMaskDepth, line_h);
  glUniform2f(glGetUniformLocation(g_lines_prog, "crtOrigin"), (float)x, (float)y);
  glEnable(GL_BLEND);
  glBlendFunc(GL_DST_COLOR, GL_ZERO);
  glBindVertexArray(g_zoom_vao);
  glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
  glDisable(GL_BLEND);
}

// The shaders of the user count the lines of the game. It is drawn with a whole number of pixels for
// each of the ones they are given, so that the letters stay sharp.
static bool DrawRoomWithShader(int drawable_width, int drawable_height, int x, int y, int width, int height) {
  if (!g_glsl_shader || !g_shrink_prog || !g_zoom_prog || !Room3D_HasEffects() || height <= 0) return false;
  int lines = ZeldaGetSnesHeight(), many = (height + lines - 1) / lines;
  float scale = (float)lines / height;  // from the screen to what the shader is given
  int w = (int)(drawable_width * scale + 0.5f), h = (int)(drawable_height * scale + 0.5f);
  int vx = (int)(x * scale + 0.5f), vy = (int)(y * scale + 0.5f), vw = (int)(width * scale + 0.5f);
  glActiveTexture(GL_TEXTURE0);
  glBindFramebuffer(GL_FRAMEBUFFER, g_room_fbo);
  if (g_room_w != w * many || g_room_h != h * many) {
    g_room_w = w * many, g_room_h = h * many;
    glBindTexture(GL_TEXTURE_2D, g_room_tex);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, g_room_w, g_room_h, 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
    glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, g_room_tex, 0);
  }
  if (glCheckFramebufferStatus(GL_FRAMEBUFFER) != GL_FRAMEBUFFER_COMPLETE) {
    glBindFramebuffer(GL_FRAMEBUFFER, 0);
    return false;
  }
  Room3D_SetTarget(g_room_fbo);
  Room3D_Render(g_room_w, g_room_h, vx * many, vy * many, vw * many, lines * many);
  Room3D_SetTarget(0);
  DrawRoomNumber(vx * many, vy * many, vw * many, lines * many);

  glActiveTexture(GL_TEXTURE0);
  glBindTexture(GL_TEXTURE_2D, g_texture.gl_texture);
  glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, w, h, 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
  glBindFramebuffer(GL_FRAMEBUFFER, g_zoom_fbo);
  glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, g_texture.gl_texture, 0);
  glViewport(0, 0, w, h);
  glUseProgram(g_shrink_prog);
  glUniform1i(glGetUniformLocation(g_shrink_prog, "room"), 0);
  glUniform1i(glGetUniformLocation(g_shrink_prog, "many"), many);
  glBindTexture(GL_TEXTURE_2D, g_room_tex);
  glBindVertexArray(g_zoom_vao);
  glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
  glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, 0, 0);
  glBindFramebuffer(GL_FRAMEBUFFER, 0);
  g_texture.width = w, g_texture.height = h;

  glBindVertexArray(g_VAO);
  GlslShader_Render(g_glsl_shader, &g_texture, 0, 0, drawable_width, drawable_height);
  g_remake = 9;
  return true;
}

static bool OpenGLRenderer_Init(SDL_Window *window) {
  g_window = window;
  SDL_GLContext context = SDL_GL_CreateContext(window);
  g_context = context;
  (void)context;

  SDL_GL_SetSwapInterval(1);
  ogl_LoadFunctions();

  if (!g_opengl_es) {
    if (!ogl_IsVersionGEQ(3, 3))
      Die("You need OpenGL 3.3");
  } else {
    int majorVersion = 0, minorVersion = 0;
    SDL_GL_GetAttribute(SDL_GL_CONTEXT_MAJOR_VERSION, &majorVersion);
    SDL_GL_GetAttribute(SDL_GL_CONTEXT_MINOR_VERSION, &minorVersion);
    if (majorVersion < 3)
      Die("You need OpenGL ES 3.0");

  }

  if (kDebugFlag) {
    glEnable(GL_DEBUG_OUTPUT);
    glEnable(GL_DEBUG_OUTPUT_SYNCHRONOUS);
    glDebugMessageCallback(MessageCallback, 0);
  }

  glGenTextures(1, &g_texture.gl_texture);

  static const float kVertices[] = {
    // positions          // texture coords
    -1.0f,  1.0f, 0.0f,   0.0f, 0.0f, // top left
    -1.0f, -1.0f, 0.0f,   0.0f, 1.0f, // bottom left
     1.0f,  1.0f, 0.0f,   1.0f, 0.0f, // top right
     1.0f, -1.0f, 0.0f,   1.0f, 1.0f,  // bottom right
  };

  // create a vertex buffer object
  unsigned int vbo;
  glGenBuffers(1, &vbo);

  // vertex array object
  glGenVertexArrays(1, &g_VAO);
  // 1. bind Vertex Array Object
  glBindVertexArray(g_VAO);
  // 2. copy our vertices array in a buffer for OpenGL to use
  glBindBuffer(GL_ARRAY_BUFFER, vbo);
  glBufferData(GL_ARRAY_BUFFER, sizeof(kVertices), kVertices, GL_STATIC_DRAW);
  // position attribute
  glVertexAttribPointer(0, 3, GL_FLOAT, GL_FALSE, 5 * sizeof(float), (void *)0);
  glEnableVertexAttribArray(0);
  // texture coord attribute
  glVertexAttribPointer(1, 2, GL_FLOAT, GL_FALSE, 5 * sizeof(float), (void *)(3 * sizeof(float)));
  glEnableVertexAttribArray(1);

  // vertex shader
  const GLchar *vs_code_core = "#version 330 core\n" CODE(
  layout(location = 0) in vec3 aPos;
  layout(location = 1) in vec2 aTexCoord;
  out vec2 TexCoord;
  void main() {
    gl_Position = vec4(aPos, 1.0);
    TexCoord = vec2(aTexCoord.x, aTexCoord.y);
  }
);

  const GLchar *vs_code_es = "#version 300 es\n" CODE(
  layout(location = 0) in vec3 aPos;
  layout(location = 1) in vec2 aTexCoord;
  out vec2 TexCoord;
  void main() {
    gl_Position = vec4(aPos, 1.0);
    TexCoord = vec2(aTexCoord.x, aTexCoord.y);
  }
);

  const GLchar *vs_code = g_opengl_es ? vs_code_es : vs_code_core;
  unsigned int vs = glCreateShader(GL_VERTEX_SHADER);
  glShaderSource(vs, 1, &vs_code, NULL);
  glCompileShader(vs);

  int success;
  char infolog[512];
  glGetShaderiv(vs, GL_COMPILE_STATUS, &success);
  if (!success) {
    glGetShaderInfoLog(vs, 512, NULL, infolog);
    printf("%s\n", infolog);
  }

  // fragment shader. crtParams is (scanline depth, mask depth, output rows per
  // snes scanline), the last one 0 when the crt filter is off; crtOrigin is the
  // viewport corner, so the pattern is counted from the picture, not the window.
  const GLchar *fs_code_core = "#version 330 core\n" CODE(
  out vec4 FragColor;
  in vec2 TexCoord;
  // texture samplers
  uniform sampler2D texture1;
  uniform vec3 crtParams;
  uniform vec2 crtOrigin;
  void main() {
    vec4 c = texture(texture1, TexCoord);
    if (crtParams.z > 0.0) {
      vec2 p = gl_FragCoord.xy - crtOrigin;
      // brightest across the middle of a scanline, darkest at the seam
      float f = fract(p.y / crtParams.z);
      c.rgb *= 1.0 - crtParams.x * (0.5 + 0.5 * cos(f * 6.2831853));
      // aperture grille: every pixel keeps one channel and dims the other two
      float m = mod(p.x, 3.0);
      vec3 sel = vec3(float(m < 1.0), float(m >= 1.0 && m < 2.0), float(m >= 2.0));
      c.rgb *= vec3(1.0 - crtParams.y) + crtParams.y * sel;
    }
    FragColor = c;
  }
);

  // highp, else fract() of a screen row over a scanline height is too coarse
  const GLchar *fs_code_es = "#version 300 es\n" CODE(
  precision highp float;
  out vec4 FragColor;
  in vec2 TexCoord;
  // texture samplers
  uniform sampler2D texture1;
  uniform vec3 crtParams;
  uniform vec2 crtOrigin;
  void main() {
    vec4 c = texture(texture1, TexCoord);
    if (crtParams.z > 0.0) {
      vec2 p = gl_FragCoord.xy - crtOrigin;
      // brightest across the middle of a scanline, darkest at the seam
      float f = fract(p.y / crtParams.z);
      c.rgb *= 1.0 - crtParams.x * (0.5 + 0.5 * cos(f * 6.2831853));
      // aperture grille: every pixel keeps one channel and dims the other two
      float m = mod(p.x, 3.0);
      vec3 sel = vec3(float(m < 1.0), float(m >= 1.0 && m < 2.0), float(m >= 2.0));
      c.rgb *= vec3(1.0 - crtParams.y) + crtParams.y * sel;
    }
    FragColor = c;
  }
);

  const GLchar *fs_code = g_opengl_es ? fs_code_es : fs_code_core;
  unsigned int fs = glCreateShader(GL_FRAGMENT_SHADER);
  glShaderSource(fs, 1, &fs_code, NULL);
  glCompileShader(fs);

  glGetShaderiv(fs, GL_COMPILE_STATUS, &success);
  if (!success) {
    glGetShaderInfoLog(fs, 512, NULL, infolog);
    printf("%s\n", infolog);
  }

  // create program
  int program = g_program = glCreateProgram();
  glAttachShader(program, vs);
  glAttachShader(program, fs);
  glLinkProgram(program);
  glGetProgramiv(program, GL_LINK_STATUS, &success);

  if (!success) {
    glGetProgramInfoLog(program, 512, NULL, infolog);
    printf("%s\n", infolog);
  }

  g_crt_params_loc = glGetUniformLocation(program, "crtParams");
  g_crt_origin_loc = glGetUniformLocation(program, "crtOrigin");

  if (g_config.shader)
    g_glsl_shader = GlslShader_CreateFromFile(g_config.shader, g_opengl_es);

  InitZoom(vbo);
  InitRoom();
  Room3D_InitGL(g_opengl_es);  // even if off: it can be switched on while playing
  
  return true;
}

static void OpenGLRenderer_Destroy() {
}

static void OpenGLRenderer_BeginDraw(int width, int height, uint8 **pixels, int *pitch) {
  // a second window can change the current GL context; re-bind
  if (SDL_GL_GetCurrentContext() != g_context)
    SDL_GL_MakeCurrent(g_window, g_context);
  int size = width * height;

  if (size > g_screen_buffer_size) {
    g_screen_buffer_size = size;
    free(g_screen_buffer);
    g_screen_buffer = malloc(size * 4);
  }

  g_draw_width = width;
  g_draw_height = height;
  *pixels = g_screen_buffer;
  *pitch = width * 4;
}

static void OpenGLRenderer_EndDraw() {
  int drawable_width, drawable_height;

  SDL_GL_GetDrawableSize(g_window, &drawable_width, &drawable_height);
  
  int viewport_width = drawable_width, viewport_height = drawable_height;

  if (!g_config.ignore_aspect_ratio) {
    if (viewport_width * g_draw_height < viewport_height * g_draw_width)
      viewport_height = viewport_width * g_draw_height / g_draw_width;  // limit height
    else
      viewport_width = viewport_height * g_draw_width / g_draw_height;  // limit width
  }

  int viewport_x = (drawable_width - viewport_width) >> 1;
  int viewport_y = (drawable_height - viewport_height) >> 1;

  if (Room3D_IsActive()) {
    if (!DrawRoomWithShader(drawable_width, drawable_height, viewport_x, viewport_y, viewport_width, viewport_height)) {
      Room3D_Render(drawable_width, drawable_height,
                    viewport_x, viewport_y, viewport_width, viewport_height);
      DrawRoomNumber(viewport_x, viewport_y, viewport_width, viewport_height);
      DrawRoomLines(drawable_width, drawable_height, viewport_x, viewport_y, viewport_height);
    }
    SDL_GL_SwapWindow(g_window);
    return;
  }

  const WorldZoomView *zoom = g_zoom_prog ? World_ZoomView() : NULL;
  if (zoom) {
    if (g_glsl_shader && DrawZoomToTexture(zoom)) {
      glClearColor(0.0f, 0.0f, 0.0f, 1.0f);
      glClear(GL_COLOR_BUFFER_BIT);
      glBindVertexArray(g_VAO);
      GlslShader_Render(g_glsl_shader, &g_texture, viewport_x, viewport_y, viewport_width, viewport_height);
      g_remake = 9;
    } else {
      DrawZoomView(zoom, viewport_x, viewport_y, viewport_width, viewport_height, false);
    }
    SDL_GL_SwapWindow(g_window);
    return;
  }

  if (g_remake) g_remake--, g_texture.width = 0;
  glBindTexture(GL_TEXTURE_2D, g_texture.gl_texture);
  if (g_draw_width == g_texture.width && g_draw_height == g_texture.height) {
    if (!g_opengl_es)
      glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, g_draw_width, g_draw_height, GL_BGRA, GL_UNSIGNED_INT_8_8_8_8_REV, g_screen_buffer);
    else
      glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, g_draw_width, g_draw_height, GL_BGRA, GL_UNSIGNED_BYTE, g_screen_buffer);
  } else {
    g_texture.width = g_draw_width;
    g_texture.height = g_draw_height;
    if (!g_opengl_es)
      //According to OpenGL ES 2 specification, internalformat must match format.
      glTexImage2D(GL_TEXTURE_2D, 0, GL_BGRA, g_draw_width, g_draw_height, 0, GL_BGRA, GL_UNSIGNED_INT_8_8_8_8_REV, g_screen_buffer);
    else
      glTexImage2D(GL_TEXTURE_2D, 0, GL_BGRA, g_draw_width, g_draw_height, 0, GL_BGRA, GL_UNSIGNED_BYTE, g_screen_buffer);
  }

  glClearColor(0.0f, 0.0f, 0.0f, 1.0f);
  glClear(GL_COLOR_BUFFER_BIT);

  if (g_glsl_shader == NULL) {
    glViewport(viewport_x, viewport_y, viewport_width, viewport_height);
    glUseProgram(g_program);
    if (g_crt_params_loc >= 0) {
      // below two rows per scanline there's nothing to draw lines into
      float line_h = g_config.crt_filter ? (float)viewport_height / ZeldaGetSnesHeight() : 0.0f;
      float depth = kCrtScanlineDepth * (line_h >= 2.0f ? 1.0f : line_h - 1.0f);
      glUniform3f(g_crt_params_loc, depth > 0.0f ? depth : 0.0f, kCrtMaskDepth, line_h);
      glUniform2f(g_crt_origin_loc, (float)viewport_x, (float)viewport_y);
    }
    int filter = g_config.linear_filtering ? GL_LINEAR : GL_NEAREST;
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, filter);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, filter);
    glBindVertexArray(g_VAO);
    glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
  } else {
    glBindVertexArray(g_VAO);  // the 3d view leaves none
    GlslShader_Render(g_glsl_shader, &g_texture, viewport_x, viewport_y, viewport_width, viewport_height);
  }

  SDL_GL_SwapWindow(g_window);
}

static const struct RendererFuncs kOpenGLRendererFuncs = {
  &OpenGLRenderer_Init,
  &OpenGLRenderer_Destroy,
  &OpenGLRenderer_BeginDraw,
  &OpenGLRenderer_EndDraw,
};

void OpenGLRenderer_Create(struct RendererFuncs *funcs, bool use_opengl_es) {
  g_opengl_es = use_opengl_es;
  SDL_GL_SetAttribute(SDL_GL_DEPTH_SIZE, 24);
  if (!g_opengl_es) {
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_PROFILE_MASK, SDL_GL_CONTEXT_PROFILE_CORE);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MAJOR_VERSION, 3);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MINOR_VERSION, 3);
  } else {
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_PROFILE_MASK, SDL_GL_CONTEXT_PROFILE_ES);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MAJOR_VERSION, 3);
    SDL_GL_SetAttribute(SDL_GL_CONTEXT_MINOR_VERSION, 0);
  }
  *funcs = kOpenGLRendererFuncs;
}

