// The overworld in 3d. Included by room3d.c.
//
// The drawings of the game are an oblique view: what is h high appears h
// further up. Turning that around, a point drawn at (x, y) with height h stands
// at depth y + h. Seen from the angle of the game everything falls into its
// place again, and from any other there is depth.

enum {
  kWCols = 88, kWRows = 96,        // the piece of the world around the camera, in tiles; more than
                                   // can be seen, for the sake of what throws its shadow into it
  kWAbove = 50,                    // of those, rows beyond the camera
  kWTexW = kWCols * 8, kWTexH = kWRows * 16,  // the tiles, and below them the ground under things
};
static const float kWorldSun[3] = { 0.62f, -0.72f, -0.25f };
static const float kFocusWorld[2] = { 40, 190 };

static uint8 g_world_px[kWTexW * kWTexH * 4];
static bool g_world_dirty;               // the texture has to be sent again
static int g_wx, g_wy;                   // first tile of the piece
static uint16 g_wmap[kWRows][kWCols], g_wfill[kWRows][kWCols];
static uint8 g_wkind[kWRows][kWCols];
static int16 g_wfoot[kWRows][kWCols];    // row where the thing on this tile touches the ground
static uint8 g_wcap[kWRows][kWCols];     // how far up it goes before leaning back
static const float *g_heights;

// Height at a corner between tiles.
static float CornerHeight(int tx, int ty) {
  int x0 = IntMax(IntMin(tx - 1, kWorldTiles - 1), 0), x1 = IntMax(IntMin(tx, kWorldTiles - 1), 0);
  int y0 = IntMax(IntMin(ty - 1, kWorldTiles - 1), 0), y1 = IntMax(IntMin(ty, kWorldTiles - 1), 0);
  const float *h = g_heights;
  return (h[y0 * kWorldTiles + x0] + h[y0 * kWorldTiles + x1] + h[y1 * kWorldTiles + x0] + h[y1 * kWorldTiles + x1]) * 0.25f;
}

static float WorldHeight(float x, float y) {
  int tx = (int)floorf(x / 8), ty = (int)floorf(y / 8);
  float fx = x / 8 - tx, fy = y / 8 - ty;
  float a = CornerHeight(tx, ty), b = CornerHeight(tx + 1, ty), c = CornerHeight(tx, ty + 1), d = CornerHeight(tx + 1, ty + 1);
  return (a + (b - a) * fx) * (1 - fy) + (c + (d - c) * fx) * fy;
}

static bool ShouldDrawWorld(void) {
  const Ppu *ppu = g_zenv.ppu;
  if (!Room3D_IsOn() || player_is_indoors || ppu->forcedBlank || ppu->mode != 1)
    return false;
  g_heights = World_Heights();
  return g_heights != NULL;
}

// How a thing rises from its foot: straight up at first, then leaning back.
static float RiseOf(int kind, int cap, float s) {
  static const float kLean[] = { 0, 0, 0.45f, 0, 0, 0, 0, 0 };
  if (kind == kWorldTree) return cap * (1 - expf(-s / cap));  // round, without a fold
  return s <= cap ? s : cap + fminf((s - cap) * kLean[kind], 50);
}

static bool IsPlainGround(int t) {
  static const uint16 kPlain[] = { 0x1e3, 0xaa, 0xba, 0xbb, 0xab, 0x8b, 0x79, 0x7c, 0x10d, 0x11c, 0x13f, 0x10c, 0x11d, 0x105, 0x174, 0x13e };
  for (int i = 0; i < countof(kPlain); i++)
    if (kPlain[i] == t) return true;
  return false;
}

static uint16 FindFill(int x, int y) {
  static uint16 last = 0x1e3;
  static const int8 kDirs[4][2] = { {0, 1}, {-1, 0}, {1, 0}, {0, -1} };
  for (int r = 1; r < 24; r++) {
    for (int k = 0; k < 4; k++) {
      int i = x + kDirs[k][0] * r, j = y + kDirs[k][1] * r;
      if (i < 0 || j < 0 || i >= kWCols || j >= kWRows || g_wkind[j][i] || g_wmap[j][i] == 0xffff) continue;
      if (IsPlainGround(g_wmap[j][i] & 0x1ff) || ((g_wmap[j][i] & 0x1ff) == 0x100 && g_wx + i < 128 && g_wy + j < 128))
        return last = g_wmap[j][i];
    }
  }
  return last;
}

static void FindThings(void) {
  static const uint8 kCap[] = { 0, 72, 28, 28, 16, 32, 16, 12 };
  static uint8 run[kWRows][kWCols];
  // slabs have a rim drawn with other tiles
  for (int pass = 0; pass < 3; pass++) {
    for (int y = 1; y < kWRows - 1; y++) {
      for (int x = 1; x < kWCols - 1; x++) {
        if (g_wkind[y][x] != kWorldBlock) continue;
        for (int i = 0; i < 9; i++)
          if (g_wkind[y + i / 3 - 1][x + i % 3 - 1] == kWorldSlab) g_wkind[y][x] = kWorldSlab;
      }
    }
  }
  // chimneys, signs and such: whatever has the same house on all four sides
  for (int x = 0; x < kWCols; x++) {
    for (int y = 1; y < kWRows; y++) {
      if (g_wkind[y][x] == kWorldHouse || g_wkind[y - 1][x] != kWorldHouse) continue;
      int end = y, l = x, r = x;
      while (end < kWRows && end - y < 5 && g_wkind[end][x] != kWorldHouse) end++;
      while (l >= 0 && x - l < 7 && g_wkind[y][l] != kWorldHouse) l--;
      while (r < kWCols && r - x < 7 && g_wkind[y][r] != kWorldHouse) r++;
      if (end >= kWRows || l < 0 || r >= kWCols || g_wkind[end][x] != kWorldHouse ||
          g_wkind[y][l] != kWorldHouse || g_wkind[y][r] != kWorldHouse) continue;
      // two rows of the wall next to it tell it from the path between two houses
      if (y + 1 < kWRows && (g_wkind[y + 1][l] != kWorldHouse || g_wkind[y + 1][r] != kWorldHouse)) continue;
      while (y < end) g_wkind[y++][x] = kWorldHouse;
    }
  }
  for (int x = 0; x < kWCols; x++) {
    int foot = 0, kind = 0;
    for (int y = kWRows - 1; y >= 0; y--) {
      int k = g_wkind[y][x];
      if (k != kind) kind = k, foot = y + 1;
      // bushes and such come one by one, two tiles each
      run[y][x] = 0;
      if (k) for (int i = y; i < foot; i++) run[i][x] = foot - y;
      g_wfoot[y][x] = !k ? 0 : k == kWorldSmall ? ((y + g_wy) | 1) + 1 - g_wy : foot;
    }
  }
  // what is round at the bottom still stands on one line
  static int16 foot[kWRows][kWCols];
  memcpy(foot, g_wfoot, sizeof(foot));
  for (int y = 0; y < kWRows; y++) {
    for (int x = 0; x < kWCols; x++) {
      int k = g_wkind[y][x], reach = k == kWorldHouse ? 2 : 0, f = foot[y][x];
      for (int side = -1; side <= 1 && k == kWorldTree; side += 2)
        for (int i = x + side; abs(i - x) <= 4 && i >= 0 && i < kWCols && g_wkind[y][i] == k; i += side)
          g_wfoot[y][x] = IntMax(g_wfoot[y][x], foot[y][i]);
      for (int i = IntMax(x - reach, 0); reach && i <= IntMin(x + reach, kWCols - 1); i++) {
        int j = f - 1;
        if (g_wkind[j][i] == k && foot[j][i] <= f + 4)
          g_wfoot[y][x] = IntMax(g_wfoot[y][x], foot[j][i]);
      }
      g_wcap[y][x] = kCap[k];
      if (k == kWorldTree && g_wx + x < 128 && g_wy + y < 128) g_wcap[y][x] = 40;  // the lost woods, dense and low
      if (k == kWorldBlock) {
        // statues stand up, hedges and walls are low
        int x0 = x, x1 = x;
        while (x0 > 0 && x - x0 < 7 && g_wkind[y][x0 - 1] == k) x0--;
        while (x1 < kWCols - 1 && x1 - x < 7 && g_wkind[y][x1 + 1] == k) x1++;
        if (x1 - x0 < 6) g_wcap[y][x] = run[y][x] <= 8 ? 64 : 16;
      }
    }
  }
}

static void EmitGround(int x, int y) {
  float p[4][3];
  static const uint8 kCorner[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  float u = x * 8, v = (y + kWRows) * 8;
  for (int i = 0; i < 4; i++) {
    int tx = g_wx + x + kCorner[i][0], ty = g_wy + y + kCorner[i][1];
    float h = CornerHeight(tx, ty);
    p[i][0] = tx * 8, p[i][1] = h * kHeightScale, p[i][2] = (ty * 8 + h) * kDepthScale;
  }
  // folded along the flatter diagonal, so that slanted edges come out straight
  int r = fabsf(p[1][1] - p[3][1]) < fabsf(p[0][1] - p[2][1]);
  float q[4][3], t[4][2];
  for (int i = 0; i < 4; i++) {
    int k = (i + r) & 3;
    memcpy(q[i], p[k], sizeof(q[i]));
    t[i][0] = u + kCorner[k][0] * 8, t[i][1] = v + kCorner[k][1] * 8;
  }
  Quad(q, t, (float[4]){ 1, 1, 1, 1 });
}

static void EmitThing(int x, int y) {
  int kind = g_wkind[y][x], foot = g_wfoot[y][x];
  float base = WorldHeight((g_wx + x) * 8 + 4, (g_wy + foot) * 8 + 2);
  float s1 = (foot - y) * 8, s0 = s1 - 8, h1 = RiseOf(kind, g_wcap[y][x], s1), h0 = RiseOf(kind, g_wcap[y][x], s0);
  float x0 = (g_wx + x) * 8, x1 = x0 + 8, line = (g_wy + foot) * 8 + base;
  float z1 = (line - s1 + h1) * kDepthScale, z0 = (line - s0 + h0) * kDepthScale;
  float t1 = (base + h1) * kHeightScale, t0 = (base + h0) * kHeightScale, u = x * 8, v = y * 8;
  Quad((float[4][3]){ {x0, t1, z1}, {x1, t1, z1}, {x1, t0, z0}, {x0, t0, z0} },
       (float[4][2]){ {u + 0.04f, v + 0.04f}, {u + 7.96f, v + 0.04f}, {u + 7.96f, v + 7.96f}, {u + 0.04f, v + 7.96f} }, (float[4]){ 1, 1, 1, 1 });
  // the sides of what is more than a front
  if (kind != kWorldHouse && kind != kWorldBlock && kind != kWorldSlab) return;
  if (z0 - z1 < 0.5f) return;
  if (kind == kWorldBlock && g_wcap[y][x] != 28) return;  // narrow: a statue, a stump
  for (int side = 0; side < 2; side++) {
    int nx = side ? x + 1 : x - 1;
    if (nx < 0 || nx >= kWCols || g_wkind[y][nx]) continue;
    float sx = side ? x1 : x0, su = side ? u + 3.5f : u + 4.5f, low = base * kHeightScale;
    Quad((float[4][3]){ {sx, t1, z1}, {sx, t0, z0}, {sx, low, z0}, {sx, low, z1} },
         (float[4][2]){ {su, v + 0.5f}, {su, v + 7.5f}, {su, v + 7.5f}, {su, v + 0.5f} }, (float[4]){ 0.75f, 0.75f, 0.5f, 0.5f });
  }
}

// What has the color of the ground is cut out of a thing only where it is open to
// the outside. Those pixels come in with alpha 1.
static void CutOutside(void) {
  static int stack[kWTexW * kWRows * 8];
  enum { kW = kWTexW, kH = kWRows * 8 };
  int n = 0;
  for (int y = 0; y < kWRows; y++) {
    for (int x = 0; x < kWCols; x++) {
      if (!g_wkind[y][x]) continue;
      bool open[4] = { y == 0 || !g_wkind[y - 1][x], y == kWRows - 1 || !g_wkind[y + 1][x],
                       x == 0 || !g_wkind[y][x - 1], x == kWCols - 1 || !g_wkind[y][x + 1] };
      for (int i = 0; i < 32; i++) {
        int k = i & 7, side = i >> 3;
        int p = (y * 8 + (side == 0 ? 0 : side == 1 ? 7 : k)) * kW + x * 8 + (side == 2 ? 0 : side == 3 ? 7 : k);
        if (open[side] && g_world_px[p * 4 + 3] == 1) g_world_px[p * 4 + 3] = 0, stack[n++] = p;
      }
    }
  }
  while (n) {
    int p = stack[--n], x = p % kW;
    int next[4] = { x ? p - 1 : -1, x < kW - 1 ? p + 1 : -1, p - kW, p + kW };
    for (int i = 0; i < 4; i++)
      if (next[i] >= 0 && next[i] < kW * kH && g_world_px[next[i] * 4 + 3] == 1)
        g_world_px[next[i] * 4 + 3] = 0, stack[n++] = next[i];
  }
  for (int p = 0; p < kW * kH; p++)
    if (g_world_px[p * 4 + 3] == 1) g_world_px[p * 4 + 3] = 255;
}

static void PaintWorld(const uint8 lut[3][32]) {
  enum { kStride = kWTexW * 4 };
  for (int y = 0; y < kWRows; y++) {
    for (int x = 0; x < kWCols; x++) {
      uint8 *px = g_world_px + y * 8 * kStride + x * 32;
      World_DrawTile(px, kStride, g_wx + x, g_wy + y, g_wmap[y][x], lut);
      uint8 *under = px + kWRows * 8 * kStride;
      if (!g_wkind[y][x]) {
        for (int i = 0; i < 8; i++) memcpy(under + i * kStride, px + i * kStride, 32);
        continue;
      }
      World_DrawTile(under, kStride, g_wx + x, g_wy + y, g_wfill[y][x], lut);
      // the ground around the thing isn't part of it
      uint8 ground[3];
      memcpy(ground, under + 3 * kStride + 12, 3);
      for (int i = 0; i < 64; i++) {
        uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4;
        if (d[3] == 254 || !memcmp(d, ground, 3)) memcpy(d, ground, 3), d[3] = 1;
      }
    }
  }
  CutOutside();
  g_world_dirty = true;
}

static float WorldFootZ(float x, float foot, float air) {
  float z = foot + WorldHeight(x, foot);
  // clear of the cliff he jumps from, or whose face he is at
  for (float y = foot - air; y < foot + 2; y += 4)
    z = fmaxf(z, y + WorldHeight(x, y) + 2);
  // in the door of a house: not behind its front
  int tx = (int)(x / 8) - g_wx, ty = (int)((foot - 4) / 8) - g_wy;
  if (tx >= 0 && ty >= 0 && tx < kWCols && ty < kWRows && g_wkind[ty][tx] == kWorldHouse &&
      GetMap8toTileAttr()[g_wmap[ty][tx] & 0x1ff] == 0) {
    int f = g_wfoot[ty][tx] + g_wy;
    z = fmaxf(z, f * 8 + WorldHeight(x, f * 8 + 2) + 1);
  }
  return z * kDepthScale;
}

// How high Link is above the spot his shadow is on.
static int LinkAir(void) {
  int z = (int16)link_z_coord;
  return z > 0 && z < 0x100 ? z : 0;
}

// Between two areas the game holds Link back, and then moves him on all at once.
// He is shown walking on at an even pace instead.
static void GlideLink(bool restart) {
  static float x, y, glide_x, glide_y;  // where he was shown last
  static int last_sub;
  bool crossing = main_module_index == 9 && ((submodule_index >= 1 && submodule_index <= 8) || (last_sub >= 1 && last_sub <= 8));
  last_sub = main_module_index == 9 ? submodule_index : 0;
  float ex = x - link_x_coord, ey = y - link_y_coord;
  if (crossing) {
    static const int8 kDir[4][2] = { {0, -1}, {0, 1}, {-1, 0}, {1, 0} };
    ex += kDir[byte_7E069C & 3][0] * 2, ey += kDir[byte_7E069C & 3][1] * 2;
  }
  if (restart || fabsf(ex) > 40 || fabsf(ey) > 40) ex = ey = 0;
  if (!crossing) {
    ex = glide_x, ey = glide_y;
    ex -= fmaxf(fminf(ex, 0.75f), -0.75f), ey -= fmaxf(fminf(ey, 0.75f), -0.75f);
  }
  glide_x = ex, glide_y = ey;
  x = link_x_coord + ex, y = link_y_coord + ey;
  g_glide_x = lroundf(ex), g_glide_y = lroundf(ey);
}

static uint32 Scramble(uint32 v) {
  v = (v ^ v >> 15) * 2246822519u, v = (v ^ v >> 13) * 3266489917u;
  return v ^ v >> 16;
}

// The game has the rain and the mist of the lost woods on a layer of their own,
// flat over the screen. Here they are part of the place.
static void UpdateWeather(bool restart) {
  int area = overworld_screen_index;
  bool rain = area == 0x70 ? !(save_ow_event_info[0x70] & 0x20) : sram_progress_indicator < 2;
  bool fog = (savegame_is_darkworld & 0x40) || !(save_ow_event_info[0x80] & 0x40);
  g_rain += fmaxf(fminf(rain - g_rain, 0.02f), -0.02f);
  g_fog += fmaxf(fminf(fog - g_fog, 0.01f), -0.01f);
  if (restart) g_rain = rain, g_fog = fog;
  bool strikes = rain && CGADSUB_copy == 0x32 && main_module_index == 9;  // lightning
  if (strikes && g_flash == 0) {
    uint32 v = Scramble(g_ticks);  // from another side each time
    float a = 0.15f + (v >> 8 & 0xff) / 255.0f * 0.5f;
    g_bolt[0] = (v & 1 ? 0.85f : -0.85f) * cosf(a), g_bolt[1] = -0.53f, g_bolt[2] = -0.85f * sinf(a);
  }
  g_flash = strikes ? fminf(g_flash + 0.4f, 1) : g_flash * 0.92f;
  if (restart || g_flash < 0.02f) g_flash = 0;
  g_sun_back = g_flash > 0 ? 0 : restart ? 1 : fminf(g_sun_back + 0.025f, 1);
}

static void BuildRain(void) {
  enum { kDrops = 950, kFall = 25, kLife = 34 };  // frames in the air, and until the next one
  static const float kTop = 230, kWind = 0.16f;
  int drops = kDrops * g_rain;
  for (int i = 0; i < drops; i++) {
    uint32 t = g_ticks + Scramble(i) % kLife, r = Scramble(t / kLife * 7919 + i * 104729 + 17);
    float age = t % kLife;
    // a spot on the ground somewhere in sight
    float x = g_cam_x + ((r & 0xfff) / 4095.0f - 0.5f) * 620, z = g_cam_z - 330 + (r >> 12 & 0xfff) / 4095.0f * 520;
    float y = z / kDepthScale;
    for (int k = 0; k < 2; k++) y = z / kDepthScale - WorldHeight(x, y);
    float ground = WorldHeight(x, y) * kHeightScale, power = 0.6f + (r >> 24) / 640.0f;
    if (age < kFall) {
      float h = kTop * (1 - (age + 1) / kFall), len = fminf(17, kTop - h), top = ground + h + len;
      float a = x - h * kWind, b = x - (h + len) * kWind;
      float s = -40 - 0.55f * power;
      Quad((float[4][3]){ {b - 0.45f, top, z}, {b + 0.45f, top, z}, {a + 0.45f, ground + h, z}, {a - 0.45f, ground + h, z} },
           (float[4][2]){ {-1, -1}, {1, -1}, {1, 1}, {-1, 1} }, (float[4]){ s, s, s, s });
    } else {
      float p = (age - kFall + 1) / (kLife - kFall), w = 1.2f + 4.5f * p;
      FlatQuad(x - w, x + w, z - w, z + w, ground + 1.5f, -1, 1, -1, 1, -50 - 0.55f * power * (1 - p));
    }
  }
}

static void CaptureWorld(int width, int height, uint32 render_flags, bool was_world) {
  static uint32 last_sum;
  static float ref;
  Ppu *ppu = g_zenv.ppu;
  GlideLink(!was_world);
  float x = link_x_coord + g_glide_x + 8, y = link_y_coord + g_glide_y + 20 - LinkAir();  // where he is seen
  float here = WorldHeight(x, y);
  bool restart = !was_world || fabsf(x - g_cam_x) > 400 || fabsf((y + here) * kDepthScale - g_cam_z) > 500;
  float k = restart ? 1 : 0.12f;
  float tx = fminf(fmaxf(x, 200), kWorldTiles * 8 - 200), tz = (fminf(fmaxf(y - 6, 100), kWorldTiles * 8 - 110) + here) * kDepthScale;
  g_cam_x += (tx - g_cam_x) * k;
  g_cam_z += (tz - g_cam_z) * k;
  g_cam_y += (here * kHeightScale - g_cam_y) * k;
  ref = restart ? here : ref + (here - ref) * k;
  g_focus_z = g_cam_z;

  int wx = ((int)g_cam_x / 8 - kWCols / 2) & ~3, wy = ((int)(g_cam_z / kDepthScale - ref) / 8 - kWAbove) & ~3;
  uint32 sum = wx * 1009 + wy * 9176 + (uint32)(uintptr_t)g_heights;
  bool moved = restart || wx != g_wx || wy != g_wy;
  g_wx = wx, g_wy = wy;
  for (int j = 0; j < kWRows; j++) {
    for (int i = 0; i < kWCols; i++) {
      int head = 0;
      uint16 e = World_Tile(wx + i, wy + j, &head);
      sum = (sum ^ e) * 16777619u;
      g_wmap[j][i] = e;
      g_wkind[j][i] = e == 0xffff ? 0 : World_ObjectKind(e, head);
    }
  }
  bool changed = moved || sum != last_sum;
  last_sum = sum;
  if (changed) {
    FindThings();
    for (int j = 0; j < kWRows; j++)
      for (int i = 0; i < kWCols; i++)
        if (g_wkind[j][i]) g_wfill[j][i] = FindFill(i, j);
    g_nvtx = 0;
    for (int j = 0; j < kWRows; j++)
      for (int i = 0; i < kWCols; i++)
        if (g_wmap[j][i] != 0xffff) EmitGround(i, j);
    for (int j = 0; j < kWRows; j++)
      for (int i = 0; i < kWCols; i++)
        if (g_wkind[j][i]) EmitThing(i, j);
    g_room_end = g_furniture_end = g_nvtx;
  }

  // the picture, if anything about it is different
  uint8 pal[256][3], lut[3][32];
  BuildPalette(pal);
  bool math = (ppu->mathEnabled & 2) && !(ppu->addSubscreen && ppu->screenEnabled[1]);
  int fixed[3] = { ppu->fixedColorR, ppu->fixedColorG, ppu->fixedColorB };
  for (int j = 0; j < 3; j++) {
    for (int i = 0; i < 32; i++) {
      int c = i;
      if (math) {
        c = ppu->subtractColor ? c - fixed[j] : c + fixed[j];
        if (ppu->halfColor) c >>= 1;
      }
      lut[j][i] = IntMax(IntMin(c, 31), 0) * 255 * ppu->brightness / (31 * 15);
    }
  }
  static uint8 last_lut[3][32];
  static uint16 last_colors[128], last_frame;
  if (changed || memcmp(lut, last_lut, sizeof(lut)) || memcmp(last_colors, ppu->cgram, sizeof(last_colors)) ||
      last_frame != animated_tile_data_src || submodule_index) {
    memcpy(last_lut, lut, sizeof(lut));
    memcpy(last_colors, ppu->cgram, sizeof(last_colors));
    last_frame = animated_tile_data_src;
    PaintWorld(lut);
  }

  g_num_spots = 0;
  g_fire_power = g_sun_power = g_lamp_power = g_dark = 0;
  g_fade = 1;
  g_glow_level = ppu->brightness / 15.0f;
  bool night = sram_progress_indicator < 2, dark = savegame_is_darkworld & 0x40;
  static const float kHaze[3][3] = { {0.72f, 0.82f, 0.86f}, {0.10f, 0.14f, 0.20f}, {0.30f, 0.24f, 0.30f} };
  for (int i = 0; i < 3; i++)
    g_clear[i] = kHaze[night ? 1 : dark ? 2 : 0][i] * g_glow_level;

  g_nvtx = g_room_end;
  UpdateWeather(!was_world);
  UpdateCharge(!was_world);
  BuildSprites(pal, -1);
  BuildCharge();
  BuildRain();
  g_ticks++;
  CaptureOverlay(width, height, render_flags);
  g_active = true;
}
