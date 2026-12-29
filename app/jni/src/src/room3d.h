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
// Whether this renderer can show rooms in 3d at all.
bool Room3D_IsAvailable(void);

// GL side, called by the OpenGL renderer with its context current.
void Room3D_InitGL(bool opengl_es);
void Room3D_Render(int drawable_width, int drawable_height,
                   int vp_x, int vp_y, int vp_w, int vp_h);

#endif  // ZELDA3_ROOM3D_H_
