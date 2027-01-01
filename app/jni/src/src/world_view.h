#ifndef ZELDA3_WORLD_VIEW_H_
#define ZELDA3_WORLD_VIEW_H_

#include "types.h"

// The game only ever has one area of the overworld loaded. This keeps the ones
// around it as well, so that the picture does not end where the area does.
// Game logic is not involved: whatever is loaded here is put back afterwards.

struct Ppu;

// Whoever lives in an area, as drawn the moment the game puts them there. They
// are shown standing still until the game itself brings them to life.
typedef struct WorldPiece {
  int16 x, y;       // in world pixels
  uint8 size, who;  // 8 or 16; index of the figure it belongs to
  bool shadow;      // drawn with the usual shadow of the game
  uint8 px[256];    // sprite colors, 16 per row; 0 is see-through
} WorldPiece;

typedef struct WorldFigure {
  uint16 blk;       // its place in the list of the game
  int16 x, y;       // where it is drawn
  bool active;      // the game has it right now
  bool apart;       // and yet it is drawn from here: it is over the edge of the screen of the game
  bool gone;        // beaten or taken
  bool saved;       // the game had it before; as it was then is in |slot|
  bool kept;        // the pieces are of what is in |slot|
  uint8 slot[42];
} WorldFigure;

typedef struct WorldArea {
  bool ready, touched;
  uint8 area, tiles;       // of the first screen, with the bit of the dark world; 64 or 128 tiles
  uint8 event, progress;   // what it was built for
  uint16 org_x, org_y;     // in world pixels
  uint16 map[128][128];
  uint16 gfx[0x2000];
  uint16 moving[3][0x200];  // animated tiles
  uint16 pal[128], sprite_pal[128];
  bool lived;               // its figures are no longer as they start
  int num_figures, num_pieces;
  WorldFigure figures[48];
  WorldPiece *pieces;
  int tree_pal;       // colors of its big trees, or -1
  uint16 tree_mask;   // those that the treetops use
} WorldArea;

// Called before the lines of a frame are drawn. Returns whether the picture
// can be as wide as it likes.
bool World_BeginFrame(struct Ppu *ppu);
// Called after them, for what comes next.
void World_EndFrame(struct Ppu *ppu, uint32 render_flags);

// The flat game from another distance. What is seen goes from x0,y0 to x1,y1 of a picture
// that is a bit larger; the hud goes over its middle as large as ever, where its alpha is set.
typedef struct WorldZoomView {
  const uint32 *px, *hud;
  int width, height, stride, max_height;
  float x0, y0, x1, y1;
  int hud_height, screen_width, screen_height;  // the hud is 256 wide
} WorldZoomView;
// NULL when the picture of the game is to be shown as it is.
const WorldZoomView *World_ZoomView(void);
// Area at a place in the world, or NULL outside of it.
const WorldArea *World_AreaAt(int wx, int wy);

enum {
  kWorldTiles = 512,  // tiles per side
  // things that stand on the ground
  kWorldTree = 1, kWorldHouse, kWorldBlock, kWorldSmall, kWorldRock, kWorldPost, kWorldSlab,
  kWorldStump, kWorldRibs,
};
// For the 3d view, once the outdoors is on the screen and all is worked out:
// height at every tile, in pixels. NULL until then.
const float *World_Heights(void);

// The colors of the moment were changed after the frame began.
void World_NewColors(void);

// Where a river or a cliff is drawn two tiles further along in the next area.
typedef struct WorldSeam {
  uint8 across;          // 0: the line between the areas goes down, 1: it goes to the right
  int8 shift;            // tiles from where it is before the line to where it is after it, 2 or -2
  int16 line, from, to;  // in tiles; what is shifted goes from |from| to |to|
  bool held;             // what comes before |from| is the same on both sides and stays
} WorldSeam;
const WorldSeam *World_Seams(int *count);
uint16 World_Tile(int tx, int ty, int *head);
bool World_MendedFrom(int dark, int tx, int ty, int *from_x, int *from_y);
bool World_IsCastle(int tx, int ty);
int World_ObjectKind(uint16 e, int head);
void World_DrawTile(uint8 *px, int stride, int tx, int ty, uint16 e, const uint8 lut[3][32]);

// After every step of the game: who is alive in it, and where. Figures go on from
// where they were last seen, instead of from where the game would start them.
void World_FollowFigures(void);
// The |i|th area there is, whose figures may be shown; NULL after the last one.
const WorldArea *World_FiguresAt(int i);
// Whether the sprite in slot |k| is drawn as a figure instead of the pieces the
// game puts on its screen: past the edges it leaves some out.
bool World_IsApart(int k);
// Indoors: whole figures of the sprites that are at or past the edges of the screen of
// the game, which leaves pieces of them out. Sets the bits of their slots in |mask|.
typedef struct EdgePiece {
  int16 x, y;    // from the corner of that screen
  uint16 chr;    // as in the memory of the ppu
  uint8 size, slot;
} EdgePiece;
int World_EdgePieces(EdgePiece *out, int max, uint16 *mask);
// The 128 sprite colors an area has at the moment.
const uint16 *World_SpriteColors(const WorldArea *a);

#endif  // ZELDA3_WORLD_VIEW_H_
