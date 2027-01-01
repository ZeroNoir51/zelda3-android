#ifndef ZELDA3_ROOM3D_H_
#define ZELDA3_ROOM3D_H_

#include "types.h"

// Draws supported rooms as a 3d diorama, built every frame from the room's own
// tilemap, collision map and sprites. Game logic is not involved at all.

// Called after the normal 2d frame was drawn. Snapshots what the 3d view needs;
// from then until the next call Room3D_IsActive says which picture to show.
// Between two areas outdoors, before Link walks on.
bool Room3D_IsScrollWait(void);
void Room3D_Capture(int width, int height, uint32 render_flags);
bool Room3D_IsActive(void);
// Lets the gold of the title screen shine on what is around it. Changes the
// finished 2d frame, |scale| pixels for each of the game's.
void Room3D_TitleGlow(uint8 *pixels, int pitch, int width, int height, int scale);
// The landscape of the title screen is there, and smaller than the picture.
bool Room3D_HasTitleScene(int width, int height);
// Draws the title like ZeldaDrawPpuFrame does, with the landscape grown to fill the picture.
void Room3D_DrawTitle(uint8 *pixels, int pitch, int width, int height, int scale, uint32 render_flags);
// 3d is switched on, whether or not this place is shown that way.
bool Room3D_IsOn(void);
// The same, with light and shadows.
bool Room3D_IsLit(void);
bool Room3D_IsAcross(void);  // Agahnim has sent Link to the other world, and that is there
// Whether this renderer can show rooms in 3d at all.
bool Room3D_IsAvailable(void);
// Outdoors the right stick brings the camera nearer (-1) or takes it away (1).
void Room3D_ZoomStick(float v);
void Room3D_ZoomPress(void);
// The same distance in the flat game, which moves on once per frame. |shown|: the overworld
// is on the screen; |hidden|: nobody can see it change.
float Room3D_FlatZoom(void);
void Room3D_StepFlatZoom(bool shown, bool hidden);
float Room3D_SeenZoom(void);  // 1, or up to 2 when more than usual is on the screen

// GL side, called by the OpenGL renderer with its context current.
void Room3D_InitGL(bool opengl_es);
// Where it draws to, 0 for the screen. Another one has no depth, so the effects must be working.
void Room3D_SetTarget(unsigned int framebuffer);
bool Room3D_HasEffects(void);
void Room3D_Render(int drawable_width, int drawable_height,
                   int vp_x, int vp_y, int vp_w, int vp_h);

#endif  // ZELDA3_ROOM3D_H_
