#include "third_party/gl_core/gl_core_3_1.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <SDL.h>
#include "room3d.h"
#include "world_view.h"
#include "overworld.h"
#include "variables.h"
#include "zelda_rtl.h"
#include "config.h"
#include "dungeon.h"
#include "snes/ppu.h"
#include "player.h"
#include "oam_owner.h"

// World space: x and z are room pixels inside the part of the room that can be
// walked without a transition: one quadrant of 256x256, or two or four of them
// (z grows to the south, like the snes y). y is the height in pixels.

#define CODE(...) #__VA_ARGS__

enum {
  kTiles = 64,          // tiles per side of a whole room
  kWallBand = 24,       // every indoor wall is drawn three tiles thick
  kAtlasW = 256, kAtlasH = 320,  // cells of 16x16: 128 for the oam, the others for who stands still
  kMaxVerts = 144 * 1024,
  kMaxSpots = 16,  // as in the shader
  kBarRows = 4,         // tile rows below the room in its texture, for things in front of it
  kPotRows = 2,         // and more below those, for the drawing of a pot
  kOverlayMaxW = 256 + kPpuExtraLeftRight * 2, kOverlayMaxH = 240,
};

static const float kWallHeight = 50.0f;
static const float kWallLean = 0.22f;   // how much of the drawn slant is kept
static const float kCapWidth = 7.0f;    // thickness of the walls seen from above
static const float kTrimWidth = 8.0f;   // the same in dungeons, where it is a molding
static const float kBehind = 43.0f;     // how far back the top of a block starts, to hide nothing of the floor behind it
static const float kLedge = 20.0f;      // from a sunken floor to the one around it
static const float kSlab = 14.0f;       // height of the cut below the floor
static float kPitch = 0.86f;            // camera angle below the horizon, radians
static const float kFov = 0.50f;        // vertical, radians
static const float kCamDist = 415.0f;
static const float kEndAhead = 97;       // how far beyond Link it looks after his fall
static const float kDepthScale = 1.15f, kHeightScale = 1.35f;  // of the overworld

enum {
  kShadowRes = 1024,
  // what the fragment shader does with a surface
  kModeRoom = 0, kModeSprite = 1, kModeBlob = 2, kModeGlow = 3, kModeFlat = 4,
};
// Camera depth over which the picture goes from sharp to blurred.
// A room that fits on the screen stays sharp nearly to its back wall.
static const float kFocusSmall[2] = { 105, 420 }, kFocusLarge[2] = { 85, 300 };
// Direction in which the light from the window travels.
static const float kSunDir[3] = { 0.76f, -0.56f, 0.33f };

typedef struct Rect { int x0, z0, x1, z1; } Rect;
typedef struct Vtx { float x, y, z, u, v, shade; } Vtx;

static bool g_active, g_gl_ready;
static bool g_world;                           // what is shown is the overworld, see room3d_world.inc
static uint8 g_room_px[kTiles * (kTiles + kBarRows + kPotRows) * 64 * 4];
static uint8 g_atlas_px[kAtlasW * kAtlasH * 4];
static uint32 g_ppu_px[kOverlayMaxW * kOverlayMaxH];
static uint8 g_overlay_px[kOverlayMaxW * kOverlayMaxH * 4];
static int g_overlay_w, g_overlay_h;
static float g_clear[3];
static float g_cam_x = 128, g_cam_y, g_cam_z = 150;

static Vtx g_vtx[kMaxVerts];
// Order in the buffer: furniture, walls and floor, blob shadows, sprites, the
// flame of the lamp, unseen copies that only cast shadows, glows.
static int g_nvtx, g_furniture_end, g_room_end, g_shadow_end, g_flame_start, g_sprite_end, g_caster_end;

static float g_fire_pos[3], g_fire_power;       // hearth, power 0: there is none
static float g_window[4], g_window_x, g_sun_power;  // y0, y1, z0, z1 on the west wall
static float g_lamp_pos[3], g_lamp_power;       // dies away after the flame is gone
static float g_spot[kMaxSpots][4], g_spot_color[kMaxSpots][3];  // torches: position and power
static int g_num_spots;
// Those that Link lights: which spot each is, and its tile in the room. How much
// it burns is kept by its number in the game.
static struct { int spot; uint8 x, z; } g_torch[kMaxSpots];
static int g_num_torches;
static float g_torch_level[16];
static int g_tw = 32, g_th = 32;                // size of the walkable part, in tiles
static int g_org_x, g_org_z;                    // where it starts in the room, in tiles
static float g_dark;                            // 1: nothing to see without the lamp
static float g_fade = 1;                        // for going from one room to the next
static float g_glow_level;                      // follows fades and dark scenes
static float g_focus_z = 150;
static uint32 g_ticks;
static float g_charge, g_charge_full;           // of the sword; full: ready to spin
static float g_sword[7];                        // where it is: x, h, z, half its length and thickness, direction
static struct { float x, h, z, size; int cell; } g_blade[8];  // its pieces
static int g_num_blade;
static float g_sword_way;                       // how much nearer to the eye it is drawn
static int g_spin = -1;                         // frames since the spin began
static float g_link_at[3];                      // middle of Link
static float g_veil;                            // how far the rest is hidden while it is ready
static float g_rain, g_fog, g_flash;            // weather outdoors
static float g_end, g_end_red;                  // Link has fallen: how dark it is, and how red
static struct { int x, y, size, cell; } g_end_text[32];  // letters of the game over, on the screen of the game
static int g_num_end_text;
static bool g_effects;  // shadow maps and offscreen targets are usable
static float g_bolt[3] = { 0.80f, -0.52f, -0.22f };  // where the last lightning shines to
static float g_sun_back = 1;                    // the usual light returns slowly after one

static uint16 g_map[kTiles][kTiles];
static uint8 g_attr[kTiles][kTiles];
static uint8 g_lower[kTiles][kTiles];    // tile comes from bg1, the layer below
static uint16 g_alias[kTiles][kTiles];   // 1 + index of the tile to draw in place of this one
static uint8 g_cell[kTiles][kTiles];     // kCell*
static uint8 g_level[kTiles][kTiles];    // for floors: 1 below a ledge, 2 above
static float g_ground[kTiles + 1][kTiles + 1];  // height of the floor at the tile corners
static uint8 g_used[kTiles][kTiles];     // tile already belongs to an object
static float g_surface[kTiles][kTiles];  // height of the object on this tile
static uint8 g_box_top[kTiles][kTiles], g_box_len[kTiles][kTiles];  // its first row and depth, in tiles

bool Room3D_IsActive(void) { return g_active; }
bool Room3D_IsOn(void) { return g_config.room3d && g_gl_ready; }
bool Room3D_IsLit(void) { return Room3D_IsOn() && g_effects; }
bool Room3D_IsAvailable(void) { return g_gl_ready; }

// Prison bars are a layer in front of everything.
static bool HasBars(void) {
  return (g_zenv.ppu->screenEnabled[0] & 1) && dung_hdr_bg2_properties == 3;
}

// Link celebrates that a boss is beaten, still in the same room, although the game already
// has the number of the one that the way out belongs to.
static bool IsVictory(void) { return main_module_index == 19 || main_module_index == 22; }

// Link has lost his last heart. The game paints the room red, then black, to leave
// him alone on the screen with the letters; here it stays and the light goes instead.
static bool IsDying(void) { return main_module_index == 18; }
static bool HasFallen(void) { return IsDying() && submodule_index >= 3; }

static void UpdateEnd(bool restart) {
  float want = HasFallen() && submodule_index < 13, red = IsDying() && (submodule_index == 4 || (submodule_index == 5 && some_menu_ctr));
  g_end += fminf(fmaxf(want - g_end, -0.03f), 0.025f);
  g_end_red += fminf(fmaxf(red - g_end_red, -0.025f), 0.08f);
  if (restart) g_end = g_end_red = 0;
}

// Pieces that are not in the room: the letters, and the fairy that points at the choices.
static bool IsEndText(int i, int tile, int y, int size) {
  if (!HasFallen() || submodule_index < 7 || submodule_index > 9) return false;
  if (submodule_index == 9 && i == 0x14) return true;
  return size == 8 && (tile & 0xef) >= 0x40 && (tile & 0xef) <= 0x46 && (y == 0x57 || y == 0x5f);
}

// The game stops drawing him when it offers the choices. Leave him where he lies:
// puts his last pieces back while the figures are built, and takes them out again.
static void KeepFallen(bool begin) {
  static uint16 last[128][2], saved[0x110];
  static uint8 high[128];
  static bool his[128], put;
  uint16 *oam = g_zenv.ppu->oam;
  if (!begin) {
    if (put) memcpy(oam, saved, sizeof(saved));
    put = false;
    return;
  }
  if (!HasFallen() || submodule_index > 9) return;
  if (submodule_index < 9) {
    for (int i = 0; i < 128; i++) {
      his[i] = g_oam_owners.who[i] == kOwner_Link;
      last[i][0] = oam[i * 2], last[i][1] = oam[i * 2 + 1];
      high[i] = oam[0x100 + (i >> 3)] >> ((i & 7) * 2) & 3;
    }
    return;
  }
  memcpy(saved, oam, sizeof(saved));
  put = true;
  for (int i = 0; i < 128; i++) {
    if (!his[i] || (oam[i * 2] >> 8) != 0xf0) continue;
    int s = (i & 7) * 2;
    oam[i * 2] = last[i][0], oam[i * 2 + 1] = last[i][1];
    oam[0x100 + (i >> 3)] = (oam[0x100 + (i >> 3)] & ~(3 << s)) | high[i] << s;
    g_oam_owners.who[i] = kOwner_Link;
  }
}

static bool ShouldDraw(void) {
  const Ppu *ppu = g_zenv.ppu;
  int mod = main_module_index == 14 ? saved_module_for_menu : main_module_index;
  // the map of the dungeon takes the place of the room, once that has faded out and until it returns
  if (main_module_index == 14 && submodule_index == 3 && overworld_map_state != 0 && overworld_map_state != 8)
    return false;
  // the last fight rebuilds its room while it lasts
  if (dungeon_room_index == 0)
    return false;
  // of the dungeons only the castle with its sewers and its tower, the Eastern and the Desert Palace,
  // the Tower of Hera and the Palace of Darkness for now; the rest is flat,
  // and so does anything with a layer on top. Module 15 is the way out
  // and 17 the way in by falling.
  uint8 palace = cur_palace_index_x2;
  return Room3D_IsOn() && (mod == 7 || mod == 15 || mod == 17 || IsVictory() || (IsDying() && g_effects)) && player_is_indoors &&
         (palace == 0xff || palace <= 8 || palace == 12 || palace == 20) && !ppu->forcedBlank && ppu->mode == 1 &&
         (!(ppu->screenEnabled[0] & 1) || HasBars());
}

// ---------------------------------------------------------------- objects

// The game builds a room from a list of numbered objects and forgets about it.
// To know what a tile is part of, build the room once more in secret, watching.

enum { kRoomTiles = kTiles, kMaxObjs = 400, kNotDrawn = 0xffff };
typedef struct RoomObj { uint16 kind; uint8 x0, z0, x1, z1; bool bg1; } RoomObj;
static RoomObj g_objs[kMaxObjs];
static int g_num_objs;
static uint16 g_owner[2][kRoomTiles][kRoomTiles];  // bg2, bg1: 1 + index of the last object drawn
static uint8 g_ram_backup[0x20000];
static uint16 g_trace_maps[2][kRoomTiles * kRoomTiles];

static void TraceHook(int kind, bool done) {
  uint16 *maps[2] = { dung_bg2, dung_bg1 };
  for (int m = 0; m < 2; m++) {
    if (!done) {
      memcpy(g_trace_maps[m], maps[m], sizeof(g_trace_maps[m]));
      memset(maps[m], 0xff, sizeof(g_trace_maps[m]));
      continue;
    }
    RoomObj o = { kind, 255, 255, 0, 0, m == 1 };
    for (int i = 0; i < kRoomTiles * kRoomTiles; i++) {
      if (maps[m][i] == kNotDrawn) {
        maps[m][i] = g_trace_maps[m][i];
        continue;
      }
      int x = i % kRoomTiles, z = i / kRoomTiles;
      o.x0 = IntMin(o.x0, x), o.x1 = IntMax(o.x1, x + 1);
      o.z0 = IntMin(o.z0, z), o.z1 = IntMax(o.z1, z + 1);
      if (g_num_objs < kMaxObjs)
        g_owner[m][z][x] = g_num_objs + 1;
    }
    if (o.x1 && g_num_objs < kMaxObjs)
      g_objs[g_num_objs++] = o;
  }
}

static uint8 g_early_attr[0x2000];  // of both layers, as they are when the game is done with the room

static void TraceRoom(int room) {
  g_num_objs = 0;
  memset(g_owner, 0, sizeof(g_owner));
  memcpy(g_ram_backup, g_ram, sizeof(g_ram_backup));
  dungeon_room_index = room;
  g_room_draw_hook = &TraceHook;
  Dungeon_LoadRoom();
  g_room_draw_hook = NULL;
  Dungeon_LoadAttributeTable();
  memcpy(g_early_attr, dung_bg2_attr_table, sizeof(g_early_attr));
  memcpy(g_ram, g_ram_backup, sizeof(g_ram_backup));
}

// ---------------------------------------------------------------- textures

// Final color of every palette entry, with color math and brightness applied.
static void BuildColor(int i, uint16 color, uint8 out[3]) {
  Ppu *ppu = g_zenv.ppu;
  int fixed[3] = { ppu->fixedColorR, ppu->fixedColorG, ppu->fixedColorB };
  // sprites only take part in color math with their upper four palettes
  // the darkness of a cave is left to the lights
  bool math = dung_want_lights_out ? false : i < 128 ? (ppu->mathEnabled & 2) : ((ppu->mathEnabled & 0x10) && i >= 192);
  for (int j = 0; j < 3; j++) {
    int c = color >> (j * 5) & 0x1f;
    if (math && !(ppu->addSubscreen && ppu->screenEnabled[1])) {
      c = ppu->subtractColor ? c - fixed[j] : c + fixed[j];
      if (ppu->halfColor) c >>= 1;
      c = c < 0 ? 0 : c > 31 ? 31 : c;
    }
    out[j] = c * 255 * ppu->brightness / (31 * 15);
  }
}

static void BuildPalette(uint8 out[256][3]) {
  for (int i = 0; i < 256; i++) BuildColor(i, g_zenv.ppu->cgram[i], out[i]);
}

static bool g_over_pit;  // the room hangs in the dark, with nothing around it

static bool IsBlankTile(uint16 e) {
  const Ppu *ppu = g_zenv.ppu;
  int adr = ppu->bgLayer[1].tileAdr + (e & 0x3ff) * 16;
  for (int i = 0; i < 16; i++)
    if (ppu->vram[(adr + i) & 0x7fff])
      return false;
  return true;
}

static void DrawTile4bpp(uint8 *px, int stride, const uint16 *src, bool hflip, bool vflip,
                         const uint8 (*pal)[3]) {
  for (int y = 0; y < 8; y++) {
    int row = vflip ? 7 - y : y;
    uint32 plane = src[row] | (uint32)src[row + 8] << 16;
    uint8 *d = px + y * stride;
    for (int x = 0; x < 8; x++, d += 4) {
      uint32 bits = plane >> (hflip ? x : 7 - x);
      int p = (bits & 1) | (bits >> 7 & 2) | (bits >> 14 & 4) | (bits >> 21 & 8);
      if (p) {
        d[0] = pal[p][0], d[1] = pal[p][1], d[2] = pal[p][2], d[3] = 255;
      } else {
        d[0] = d[1] = d[2] = d[3] = 0;
      }
    }
  }
}

static bool HoleNearby(int x, int z) {
  if (g_attr[z][x] == 0x20) return true;
  if (g_attr[z][x] == 0) return false;
  for (int j = IntMax(z - 2, 0); j <= IntMin(z + 2, g_th - 1); j++)
    for (int i = IntMax(x - 2, 0); i <= IntMin(x + 2, g_tw - 1); i++)
      if (g_attr[j][i] == 0x20) return true;
  return false;
}

static void BuildRoomTexture(const uint8 (*pal)[3]) {
  const Ppu *ppu = g_zenv.ppu;
  int adr = ppu->bgLayer[1].tileAdr;
  int stride = g_tw * 8 * 4;
  for (int y = 0; y < g_th; y++) {
    for (int x = 0; x < g_tw; x++) {
      int alias = g_alias[y][x] - 1;
      uint16 e = alias >= 0 ? g_map[alias / kTiles][alias % kTiles] : g_map[y][x];
      DrawTile4bpp(g_room_px + y * 8 * stride + x * 8 * 4, stride,
                   &ppu->vram[(adr + (e & 0x3ff) * 16) & 0x7fff], e & 0x4000, e & 0x8000,
                   pal + (e >> 10 & 7) * 16);
      // nothing is drawn at the bottom of a hole: that is darkness, not the outside
      if (HoleNearby(x, y))
        for (int i = 0; i < 64; i++) {
          uint8 *d = g_room_px + (y * 8 + i / 8) * stride + (x * 8 + i % 8) * 4;
          if (!d[3]) d[0] = d[1] = d[2] = 0, d[3] = 255;
        }
    }
  }
}

typedef struct Bar { uint8 x, z; uint16 tile; } Bar;
static Bar g_bars[kTiles * kBarRows];
static int g_num_bars;

// Some rooms have a wall that slides away when their torches are lit. The game
// draws it on the layer above and scrolls that. In tiles, without the scrolling:
// the face is three tiles wide, |side| is 1 if it looks to the east, -1 to the west.
static struct { int side, edge, z0, z1, shift; } g_slide;  // side 0: none

static void FindSlide(void) {
  g_slide.side = 0;
  bool moves = (dung_hdr_tag[0] >= 0x1c && dung_hdr_tag[0] < 0x20) || (dung_hdr_tag[1] >= 0x1c && dung_hdr_tag[1] < 0x20);
  for (int i = 0; i < g_num_objs && moves; i++) {
    const RoomObj *o = &g_objs[i];
    int z0 = o->z0 + 3 - g_org_z, z1 = o->z1 - 3 - g_org_z;
    int edge = (o->kind == 0xcd ? o->x1 : o->x0) - g_org_x;
    if (!o->bg1 || (o->kind != 0xcd && o->kind != 0xce) || z0 < 0 || z1 > g_th || edge < 3 || edge > g_tw - 3)
      continue;
    g_slide.side = o->kind == 0xcd ? 1 : -1;
    g_slide.edge = edge, g_slide.z0 = z0, g_slide.z1 = z1;
    g_slide.shift = (int16)(bg1_x_offset - dung_floor_x_offs);
  }
}

static void BuildBarTexture(const uint8 (*pal)[3]) {
  const Ppu *ppu = g_zenv.ppu;
  int stride = g_tw * 8 * 4;
  for (int i = 0; i < g_num_bars; i++) {
    uint16 e = g_bars[i].tile;
    DrawTile4bpp(g_room_px + (g_th + i / g_tw) * 8 * stride + i % g_tw * 8 * 4, stride,
                 &ppu->vram[(ppu->bgLayer[1].tileAdr + (e & 0x3ff) * 16) & 0x7fff], e & 0x4000, e & 0x8000,
                 pal + (e >> 10 & 7) * 16);
  }
}

// A pot is drawn standing on a slab. Apart: the pot, its edge drawn on all
// around, and the slab with nothing on it.
static int g_pot_x, g_pot_z;  // one of them, in tiles; x < 0: none
static const uint8 kPotEdge[16] = { 8, 5, 4, 3, 2, 2, 2, 2, 2, 2, 3, 4, 5, 8, 8, 8 };  // first pixel of each row

static void BuildPotTexture(void) {
  if (g_pot_x < 0) return;
  int stride = g_tw * 8 * 4;
  const uint8 *from = g_room_px + g_pot_z * 8 * stride + g_pot_x * 8 * 4;
  uint8 *to = g_room_px + (g_th + kBarRows) * 8 * stride;
  for (int y = 0; y < 16; y++) {
    int row = IntMin(IntMax(y, 1), 12), e = kPotEdge[row];
    for (int x = 0; x < 16; x++) {
      bool pot = x >= kPotEdge[y] && x < 16 - kPotEdge[y];
      memcpy(to + y * stride + x * 4, from + row * stride + IntMin(IntMax(x, e), 15 - e) * 4, 4);
      memcpy(to + y * stride + (16 + x) * 4, pot ? from + 13 * stride + 8 * 4 : from + y * stride + x * 4, 4);
    }
  }
}

// ---------------------------------------------------------------- geometry

static void Put(float x, float y, float z, float u, float v, float shade) {
  if (g_nvtx < kMaxVerts)
    g_vtx[g_nvtx++] = (Vtx){ x, y, z, u, v, shade };
}

// Quad a-b-c-d in order around the edge, split along a-c.
static void Quad(const float p[4][3], const float uv[4][2], const float shade[4]) {
  static const uint8 kIdx[6] = { 0, 1, 2, 0, 2, 3 };
  for (int i = 0; i < 6; i++) {
    int k = kIdx[i];
    Put(p[k][0], p[k][1], p[k][2], uv[k][0], uv[k][1], shade[k]);
  }
}

static void FlatQuad(float x0, float x1, float z0, float z1, float h,
                     float u0, float u1, float v0, float v1, float s) {
  Quad((float[4][3]){ {x0, h, z0}, {x1, h, z0}, {x1, h, z1}, {x0, h, z1} },
       (float[4][2]){ {u0, v0}, {u1, v0}, {u1, v1}, {u0, v1} }, (float[4]){ s, s, s, s });
}

// Vertical, facing south.
static void FrontQuad(float x0, float x1, float z, float h0, float h1,
                      float u0, float u1, float v0, float v1, float s_top, float s_bottom) {
  Quad((float[4][3]){ {x0, h1, z}, {x1, h1, z}, {x1, h0, z}, {x0, h0, z} },
       (float[4][2]){ {u0, v0}, {u1, v0}, {u1, v1}, {u0, v1} },
       (float[4]){ s_top, s_top, s_bottom, s_bottom });
}

// Vertical, facing east or west.
static void SideQuad(float x, float z0, float z1, float h0, float h1,
                     float u, float v0, float v1, float s) {
  Quad((float[4][3]){ {x, h1, z0}, {x, h1, z1}, {x, h0, z1}, {x, h0, z0} },
       (float[4][2]){ {u, v0}, {u, v1}, {u, v1}, {u, v0} },
       (float[4]){ s, s, s * 0.7f, s * 0.7f });
}


// ---------------------------------------------------------------- shape of the room

enum { kCellVoid, kCellWall, kCellFloor, kCellLedge };

static int TileAt(int tx, int tz) {
  return (tx < 0 || tz < 0 || tx >= g_tw || tz >= g_th) ? -1 : g_map[tz][tx] & 0x3ff;
}

static int CellAt(int tx, int tz) {
  return (tx < 0 || tz < 0 || tx >= g_tw || tz >= g_th) ? kCellVoid : g_cell[tz][tx];
}

static bool IsOpen(int tx, int tz) {
  int c = CellAt(tx, tz);
  return c == kCellFloor || c == kCellLedge;
}

static const RoomObj *OwnerOf(int tx, int tz) {
  int i = g_owner[g_lower[tz][tx]][g_org_z + tz][g_org_x + tx];
  return i ? &g_objs[i - 1] : NULL;
}

static bool IsSolidAttr(uint8 a) {
  return a == 1 || a == 2 || a == 0x27 || (a >= 0x58 && a <= 0x5d) || a == 0x63 || (a >= 0x70 && a <= 0x7f) || (a & 0xf0) == 0xc0;
}

// Things that can be walked on or fallen into, wherever they are.
static bool IsFloorAttr(uint8 a) {
  return a == 0 || (a >= 8 && a <= 0xe) || (a >= 0x1c && a <= 0x20) || a == 0x22;
}

// Palette entry of a pixel of the drawing, 0: transparent. Doesn't depend on
// fades, unlike the colors.
static int RoomPixel(int x, int z) {
  const Ppu *ppu = g_zenv.ppu;
  int alias = g_alias[z >> 3][x >> 3] - 1;
  uint16 e = alias >= 0 ? g_map[alias / kTiles][alias % kTiles] : g_map[z >> 3][x >> 3];
  int px = e & 0x4000 ? x & 7 : 7 - (x & 7), py = e & 0x8000 ? 7 - (z & 7) : z & 7;
  int adr = ppu->bgLayer[1].tileAdr + (e & 0x3ff) * 16 + py;
  int a = ppu->vram[adr & 0x7fff] >> px, b = ppu->vram[(adr + 8) & 0x7fff] >> px;
  int p = (a & 1) | (a >> 7 & 2) | (b & 1) << 2 | (b >> 5 & 8);
  return p ? (e >> 10 & 7) << 4 | p : 0;
}

// Whether two of them look the same: some colors are in more than one palette.
static bool IsSameColor(int a, int b) {
  return a == b || (a && b && aux_palette_buffer[a] == aux_palette_buffer[b]);
}

// The black of a pit, and not just a dark line of the drawing.
static bool IsPit(int tx, int tz) {
  int x = tx * 8, z = tz * 8;
  return !RoomPixel(x + 4, z + 4) && !RoomPixel(x + 1, z + 4) && !RoomPixel(x + 6, z + 4) && !RoomPixel(x + 4, z + 6);
}

static bool IsSlopeAttr(uint8 a) { return (a & 0xf4) == 0x10; }

static bool IsStairs(int tx, int tz) {
  const RoomObj *o = OwnerOf(tx, tz);
  return o && ((o->kind >= 0x12d && o->kind <= 0x133) || (o->kind >= 0x21b && o->kind <= 0x21e) || o->kind == 0x229);
}

typedef struct ObjShape ObjShape;
static const ObjShape *ShapeOf(int kind);

// Whether the wall around the room covers this tile: it is three tiles thick. Next
// to a wall that runs diagonally the bank inside of it is about as close to the
// // void as a corner of the wall would be, but beyond the inner edge of the wall.
// Without a bank that inner edge comes right after the outer one.
static bool IsNearVoid(int x, int z) {
  for (int j = z - 3; j <= z + 3; j++) {
    for (int i = x - 3; i <= x + 3; i++) {
      if (CellAt(i, j) != kCellVoid)
        continue;
      if (abs(i - x) + abs(j - z) <= 3 || i < 0 || j < 0 || i >= g_tw || j >= g_th)
        return true;
      if (IsSlopeAttr(g_attr[z][x]) && ((i != x && IsSlopeAttr(g_attr[z][x + (i > x ? 1 : -1)])) ||
                                        (j != z && IsSlopeAttr(g_attr[z + (j > z ? 1 : -1)][x]))))
        return true;
      bool behind = false;
      for (int v = IntMin(j, z); v <= IntMax(j, z) && !behind; v++)
        for (int u = IntMin(i, x); u <= IntMax(i, x) && !behind; u++)
          behind = (u != x || v != z) && CellAt(u, v) != kCellVoid && IsSlopeAttr(g_attr[v][u]);
      if (!behind)
        return true;
    }
  }
  return false;
}

// The leaf of a door in a side wall has tiles that count as floor. They are only
// floor if the way through is open, that is, if they touch the rest of it.
static void CloseDoors(void) {
  static uint16 stack[kTiles * kTiles];
  static uint8 seen[kTiles][kTiles];
  memset(seen, 0, sizeof(seen));
  for (int s = 0; s < g_tw * g_th; s++) {
    if (seen[s / g_tw][s % g_tw] || g_cell[s / g_tw][s % g_tw] != kCellFloor)
      continue;
    int n = 0;
    bool leaf = true;
    stack[n++] = s;
    seen[s / g_tw][s % g_tw] = 1;
    for (int i = 0; i < n; i++) {
      static const int8 kDirs[4][2] = { {1, 0}, {-1, 0}, {0, 1}, {0, -1} };
      const RoomObj *o = OwnerOf(stack[i] % g_tw, stack[i] / g_tw);
      leaf &= o && (o->kind & 0xf00) == kRoomObjDoor;
      for (int k = 0; k < 4; k++) {
        int x = stack[i] % g_tw + kDirs[k][0], z = stack[i] / g_tw + kDirs[k][1];
        if (IsOpen(x, z) && !seen[z][x]) {
          seen[z][x] = 1;
          stack[n++] = z * g_tw + x;
        }
      }
    }
    for (int i = 0; i < n && leaf; i++)
      g_cell[stack[i] / g_tw][stack[i] % g_tw] = kCellWall;
  }
}

// The top of the castle, where Agahnim fights: outside of its walls there is the sky,
// also between their pillars.
static bool g_open_sky;

static bool IsOpenSky(void) { return dungeon_room_index == 0x20; }

static void FindSky(const uint16 fill[4]) {
  for (bool more = true; more;) {
    more = false;
    for (int z = 0; z < g_th; z++) {
      for (int x = 0; x < g_tw; x++) {
        int t = TileAt(x, z);
        if (g_cell[z][x] == kCellVoid || (t != fill[0] && t != fill[1] && t != fill[2] && t != fill[3]))
          continue;
        if (!x || !z || x == g_tw - 1 || z == g_th - 1 || CellAt(x - 1, z) == kCellVoid || CellAt(x + 1, z) == kCellVoid ||
            CellAt(x, z - 1) == kCellVoid || CellAt(x, z + 1) == kCellVoid)
          g_cell[z][x] = kCellVoid, more = true;
      }
    }
  }
}

// Sorts the tiles into void, wall and floor. Every indoor wall is drawn three
// tiles thick, and beyond it there is only the filler that is also in the corner.
static bool SortCells(void) {
  g_open_sky = IsOpenSky();
  // a room that hangs over a pit has the filler further down, if anywhere
  g_over_pit = g_attr[0][0] == 0x20;
  int fz = g_over_pit ? g_th - 2 : 0;
  uint16 fill[4] = { TileAt(0, fz), TileAt(1, fz), TileAt(0, fz + 1), TileAt(1, fz + 1) };
  for (int z = 0; z < g_th; z++) {
    for (int x = 0; x < g_tw; x++) {
      int t = TileAt(x, z);
      bool v = g_attr[z][x] && g_attr[z][x] != 0x20 && (t == fill[0] || t == fill[1] || t == fill[2] || t == fill[3]);
      g_cell[z][x] = v ? kCellVoid : kCellFloor;
    }
  }
  if (g_open_sky) FindSky(fill);
  // the tip of an outward corner is left blank in the drawings: borrow the tile
  // that comes next along the wall
  memset(g_alias, 0, sizeof(g_alias));
  for (int z = 1; z < g_th - 1; z++) {
    for (int x = 1; x < g_tw - 1; x++) {
      if (CellAt(x, z) != kCellVoid || CellAt(x - 1, z) == kCellVoid || CellAt(x + 1, z) == kCellVoid ||
          CellAt(x, z - 1) == kCellVoid || CellAt(x, z + 1) == kCellVoid)
        continue;
      int from = CellAt(x + 1, z - 1) == kCellVoid || CellAt(x + 1, z + 1) == kCellVoid ? x + 1 : x - 1;
      g_alias[z][x] = 1 + z * kTiles + from;
      g_cell[z][x] = kCellFloor;  // becomes wall below
    }
  }
  int walls = 0, floors = 0;
  for (int z = 0; z < g_th; z++) {
    for (int x = 0; x < g_tw; x++) {
      if (g_cell[z][x] == kCellVoid)
        continue;
      bool near = IsNearVoid(x, z);
      uint8 a = g_attr[z][x];
      if (near && (!IsFloorAttr(a) || g_open_sky)) {
        g_cell[z][x] = kCellWall;
        walls++;
      } else {
        const RoomObj *o = OwnerOf(x, z);
        // doors and steps that lead through a ledge are drawn on its slope
        bool opening = o && (o->kind & 0xf00) == kRoomObjDoor && a != 0 && (a & 0xfe) != 0x8e;
        if (IsStairs(x, z) || opening || (a & 0xf0) == 0x30 || (a & 0xfe) == 0x5e || ((a == 1 || a == 4 || IsSlopeAttr(a) || (a & 0xf8) == 0x28) &&
                               !(o && ShapeOf(o->kind))))
          g_cell[z][x] = kCellLedge;
        else
          floors++;
      }
    }
  }
  // a way out that cuts through a ledge
  for (int z = 0; z < g_th; z++)
    for (int x = 1; x < g_tw - 1; x++)
      if (g_cell[z][x] == kCellFloor && (g_attr[z][x] & 0xfe) == 0x8e)
        for (int i = x - 1; i <= x + 1; i++)
          if (g_cell[z][i] == kCellLedge) g_cell[z][i] = kCellFloor;
  CloseDoors();
  return walls > 20 && floors > 8;
}

static bool IsHollow(int tx, int tz);
static uint8 g_bridge[kTiles][kTiles];  // upper floor that only passes over a bank, without resting on it

static bool IsRailing(int tx, int tz) {
  if (tx < 0 || tz < 0 || tx >= g_tw || tz >= g_th) return false;
  const RoomObj *o = OwnerOf(tx, tz);
  return o && (o->kind == 0x22 || o->kind == 0x5f || o->kind == 0x69 || o->kind == 0x8a) && g_attr[tz][tx] == 2;
}

// Floors separated by a ledge are at different heights. The foot of the ledge
// is attribute 4, its upper edge 28 to 2f. A railing stands on the upper one, and
// where it has no ledge below, the lower floor goes on underneath.
static void FindLevels(void) {
  static const int8 kDirs[4][2] = { {1, 0}, {-1, 0}, {0, 1}, {0, -1} };
  static uint16 stack[kTiles * kTiles];
  static uint8 seen[kTiles][kTiles];
  uint16 unsure[64];
  int num_unsure = 0;
  bool any_lower = false;
  memset(seen, 0, sizeof(seen));
  memset(g_level, 0, sizeof(g_level));
  for (int pass = 0; pass < 2; pass++) {  // floors, railings
    for (int s = 0; s < g_tw * g_th; s++) {
      int sx = s % g_tw, sz = s / g_tw;
      if (seen[sz][sx] || g_cell[sz][sx] != kCellFloor || IsRailing(sx, sz) != (pass == 1))
        continue;
      int n = 0, foot = 0, edge = 0, lower = 0, rests = 0, hollow = 0, bridge = 0;
      stack[n++] = s;
      seen[sz][sx] = 1;
      for (int i = 0; i < n; i++) {
        lower += g_lower[stack[i] / g_tw][stack[i] % g_tw];
        hollow += IsHollow(stack[i] % g_tw, stack[i] / g_tw);
        for (int k = 0; k < 4; k++) {
          int x = stack[i] % g_tw + kDirs[k][0], z = stack[i] / g_tw + kDirs[k][1];
          int c = CellAt(x, z);
          if (c == kCellLedge && !IsStairs(x, z)) {
            foot += g_attr[z][x] == 4 || IsSlopeAttr(g_attr[z][x]);
            edge += (g_attr[z][x] & 0xf8) == 0x28;
            rests += pass == 0 && (g_attr[z][x] & 0xf8) == 0x28;
          } else if (c == kCellFloor && IsRailing(x, z) != (pass == 1)) {
            if (pass == 1) {
              edge += g_level[z][x] == 2;
              bridge += g_bridge[z][x], rests += g_level[z][x] == 2 && !g_bridge[z][x];
            } else {
              while (IsRailing(x, z)) x += kDirs[k][0], z += kDirs[k][1];
              edge += CellAt(x, z) == kCellLedge && !IsStairs(x, z);
              // across a bank it meets the upper edge once and the rest of it below that
              if (CellAt(x, z) == kCellLedge)
                rests += IsStairs(x, z) ? 100 : (g_attr[z][x] & 0xf8) == 0x28 ? 1 : -1;
            }
          } else if (c == kCellFloor && !seen[z][x]) {
            seen[z][x] = 1;
            stack[n++] = z * g_tw + x;
          }
        }
      }
      int level = pass == 1 ? 1 + (edge > 0) : edge > foot ? 2 : 1;
      any_lower |= level == 1 && lower * 2 > n;
      if (pass == 0 && !foot && !edge && lower * 2 <= n && num_unsure < countof(unsure))
        unsure[num_unsure++] = s;
      for (int i = 0; i < n; i++)
        g_level[stack[i] / g_tw][stack[i] % g_tw] = level,
        g_bridge[stack[i] / g_tw][stack[i] % g_tw] = level == 2 && rests <= 0 && (pass == 1 ? bridge > 0 : hollow > 0);
    }
    // no ledge anywhere near: above the floor of the other layer, if there is one
    for (int u = 0; u < num_unsure && pass == 0 && any_lower; u++) {
      int n = 0;
      stack[n++] = unsure[u];
      g_level[unsure[u] / g_tw][unsure[u] % g_tw] = 2;
      for (int i = 0; i < n; i++) {
        for (int k = 0; k < 4; k++) {
          int x = stack[i] % g_tw + kDirs[k][0], z = stack[i] / g_tw + kDirs[k][1];
          if (CellAt(x, z) == kCellFloor && !IsRailing(x, z) && g_level[z][x] != 2) {
            g_level[z][x] = 2;
            stack[n++] = z * g_tw + x;
          }
        }
      }
    }
  }
}

// An upper floor is level to its very edge.
static bool IsUpper(int tx, int tz) {
  return CellAt(tx, tz) == kCellFloor && g_level[tz][tx] == 2;
}

static float ToCell(float px, float pz, int tx, int tz, float *cx, float *cz) {
  *cx = fminf(fmaxf(px, tx * 8), tx * 8 + 8);
  *cz = fminf(fmaxf(pz, tz * 8), tz * 8 + 8);
  return fmaxf(fabsf(px - *cx), fabsf(pz - *cz));
}

static void FindGround(void) {
  for (int z = 0; z <= g_th; z++) {
    for (int x = 0; x <= g_tw; x++) {
      float lo = 1000, hi = 1000, cx, cz;
      bool ledge = CellAt(x, z) == kCellLedge || CellAt(x - 1, z) == kCellLedge ||
                   CellAt(x, z - 1) == kCellLedge || CellAt(x - 1, z - 1) == kCellLedge;
      // a hatch with steps in the floor next to a wall leads to no higher floor of this room
      bool hatch = ledge, upper = false;
      for (int i = 0; i < 4 && hatch; i++)
        if (CellAt(x - (i & 1), z - (i >> 1)) == kCellLedge) hatch = IsStairs(x - (i & 1), z - (i >> 1));
      for (int j = z - 6; j < z + 6 && hatch; j++)
        for (int i = x - 6; i < x + 6 && hatch; i++)
          hatch = CellAt(i, j) != kCellLedge || IsStairs(i, j);
      // along a diagonal the steps of the tiles count both ways
      bool diagonal = false;
      for (int j = z - 3; j < z + 3 && !diagonal; j++)
        for (int i = x - 3; i < x + 3 && !diagonal; i++)
          diagonal = CellAt(i, j) == kCellLedge && IsSlopeAttr(g_attr[j][i]);
      for (int j = IntMax(z - 6, 0); j < IntMin(z + 6, g_th); j++) {
        for (int i = IntMax(x - 6, 0); i < IntMin(x + 6, g_tw); i++) {
          float d = ToCell(x * 8, z * 8, i, j, &cx, &cz);
          if (diagonal) d = fabsf(x * 8 - cx) + fabsf(z * 8 - cz);
          if (g_cell[j][i] == kCellFloor) {
            upper |= g_level[j][i] == 2;
            if (g_level[j][i] == 2) hi = ledge && g_bridge[j][i] ? hi : fminf(hi, d);
            else lo = fminf(lo, d);
          } else if (g_cell[j][i] == kCellWall) {
            // a ledge may also run into the wall, with no floor above it
            if (d > 0 || CellAt(x, z) == kCellLedge || CellAt(x - 1, z) == kCellLedge ||
                CellAt(x, z - 1) == kCellLedge || CellAt(x - 1, z - 1) == kCellLedge)
              hi = fminf(hi, d + 0.01f);
          }
        }
      }
      if (lo == 0 || lo == 1000) g_ground[z][x] = lo == 0 || !ledge ? (lo == 1000 && hi == 0 ? kLedge : 0) : kLedge;
      else if (hatch && !upper) g_ground[z][x] = 0;
      else if (ledge) g_ground[z][x] = kLedge * lo / (lo + hi);
      else g_ground[z][x] = hi == 0 ? kLedge : 0;
    }
  }
}

static float GroundAt(float x, float z) {
  x = fminf(fmaxf(x / 8, 0), g_tw - 0.01f), z = fminf(fmaxf(z / 8, 0), g_th - 0.01f);
  int i = (int)x, j = (int)z;
  if (IsUpper(i, j)) return kLedge;
  x -= i, z -= j;
  return (g_ground[j][i] * (1 - x) + g_ground[j][i + 1] * x) * (1 - z) +
         (g_ground[j + 1][i] * (1 - x) + g_ground[j + 1][i + 1] * x) * z;
}

static uint8 g_scrap[kTiles][kTiles];       // a few loose tiles of floor beyond the walls

// The point of the floor closest to one on a wall. On the outside of a corner
// two are equally close; then the answer is the corner itself, and it returns 2.
// 3: the closest floor ends in a diagonal.
static int NearestFloor(float x, float z, float c[2]) {
  float best = 1e9f;
  int found = 0;
  int tx = (int)(x / 8), tz = (int)(z / 8);
  for (int j = tz - 6; j <= tz + 6; j++) {
    for (int i = tx - 6; i <= tx + 6; i++) {
      float cx, cz;
      int kind = 1;
      int cell = CellAt(i, j);
      if (IsOpen(i, j)) {
        if (g_scrap[j][i]) continue;
        ToCell(x, z, i, j, &cx, &cz);
      } else if (cell == kCellWall && IsSlopeAttr(g_attr[j][i])) {
        // half of the tile is floor
        bool w = IsOpen(i - 1, j), e = IsOpen(i + 1, j), n = IsOpen(i, j - 1), s = IsOpen(i, j + 1);
        if (w == e || n == s) continue;
        float ax = i * 8, az = (w == n) ? j * 8 + 8 : j * 8, dz = (w == n) ? -1 : 1;
        float t = fminf(fmaxf(((x - ax) + (z - az) * dz) * 0.5f, 0), 8);
        cx = ax + t, cz = az + t * dz;
        kind = 3;
      } else {
        continue;
      }
      float d = (x - cx) * (x - cx) + (z - cz) * (z - cz);
      if (d < best - 0.01f) {
        best = d, c[0] = cx, c[1] = cz, found = kind;
      } else if (d < best + 0.01f && d > 0) {
        if (c[0] == x && cz == z) c[0] = cx, found = 2;
        else if (c[1] == z && cx == x) c[1] = cz, found = 2;
      }
    }
  }
  return found;
}

// The passage below the castle counts as no dungeon for the game.
static bool HasBlocks(void) { return (cur_palace_index_x2 != 0xff || dungeon_room_index == 0x55) && !g_open_sky; }

// Along a wall that runs diagonally half of the outer tiles is blank. Tells
// which corner of the tile that is, clockwise from the top left one, or -1.
static int BlankCorner(int tx, int tz) {
  if (CellAt(tx, tz) != kCellWall)
    return -1;
  bool w = CellAt(tx - 1, tz) == kCellVoid, e = CellAt(tx + 1, tz) == kCellVoid;
  bool n = CellAt(tx, tz - 1) == kCellVoid, s = CellAt(tx, tz + 1) == kCellVoid;
  if (w == e || n == s || tx < 1 || tz < 1 || tx >= g_tw - 1 || tz >= g_th - 1)
    return -1;
  int x = tx * 8 + (w ? 1 : 6), z = tz * 8 + (n ? 1 : 6);
  bool same = false;  // the filler may have a pattern
  for (int i = 0; i < 8 && !same; i++)
    same = IsSameColor(RoomPixel(x, z), RoomPixel((w ? tx * 8 - 8 : tx * 8 + 8) + i, z));
  if (!same)
    return -1;
  return n ? (w ? 0 : 1) : (w ? 3 : 2);
}

// A wall that reaches the end of the map goes on beyond it, it does not turn there.
static bool IsBeyond(int tx, int tz) {
  int x = IntMin(IntMax(tx, 0), g_tw - 1), z = IntMin(IntMax(tz, 0), g_th - 1);
  if ((x == tx) == (z == tz) || !HasBlocks()) return false;
  if (CellAt(x, z) != kCellWall) return CellAt(x, z) != kCellVoid;
  for (int i = -3; i <= 3; i++)
    if (IsOpen(x + (x == tx ? i : 0), z + (x == tx ? 0 : i))) return true;
  return false;
}

static float VoidDistance(float x, float z) {
  float best = 24, cx, cz;
  int tx = (int)(x / 8), tz = (int)(z / 8);
  for (int j = tz - 4; j <= tz + 4; j++)
    for (int i = tx - 4; i <= tx + 4; i++)
      if (CellAt(i, j) == kCellVoid && !IsBeyond(i, j)) {
        best = fminf(best, ToCell(x, z, i, j, &cx, &cz));
      } else {
        int k = BlankCorner(i, j);
        if (k < 0) continue;
        float az = k & 1 ? j * 8 : j * 8 + 8, dz = k & 1 ? 1 : -1;
        float t = fminf(fmaxf(((x - i * 8) + (z - az) * dz) * 0.5f, 0), 8);
        best = fminf(best, fmaxf(fabsf(x - i * 8 - t), fabsf(z - az - t * dz)));
      }
  return best;
}

typedef struct Fold {
  float p[3], out[2], rise;
  bool ok, side;  // side: straight east or west of the floor
} Fold;
static Fold g_fold[kTiles + 1][kTiles + 1];

// In dungeons what is between two floors, or beyond one, is a solid block: it has a wall all around,
// a molding along its upper edge, and a flat dark top.
typedef struct Block { float height, behind; bool closed; } Block;
static Block g_blocks[64];
static uint8 g_block[kTiles][kTiles];       // which one this tile belongs to, or 0
static uint8 g_block_z[kTiles][kTiles];     // the row where it starts in this column
static int g_num_blocks;

static bool IsMass(int tx, int tz) {
  int c = CellAt(tx, tz);
  return c == kCellVoid || c == kCellWall || g_scrap[tz][tx];
}
static int BlockAt(int tx, int tz) { return tx < 0 || tz < 0 || tx >= g_tw || tz >= g_th ? 0 : g_block[tz][tx]; }

static uint8 g_outer[kTiles][kTiles];       // filler around the room, covered as well so that nobody is seen out there
static uint8 g_way[kTiles][kTiles];         // a way out through a wall that faces away from the camera

// Whether the wall here is on the side of the floor that is nearest to the camera.
static bool FacesAway(int tx, int tz) {
  float x = tx * 8 + 4, z = tz * 8 + 4, c[2];
  // also the last tile of a side wall, where it turns towards the camera
  return CellAt(tx, tz) == kCellWall && ((NearestFloor(x, z, c) && z > c[1]) || BlankCorner(tx, tz) >= 2);
}

static void FindWaysOut(void) {
  memset(g_way, 0, sizeof(g_way));
  for (int z = 0; z < g_th; z++) {
    for (int x = 1; x < g_tw - 1; x++) {
      const RoomObj *o = OwnerOf(x, z);
      if ((g_attr[z][x] & 0xf0) != 0x80 || !(g_lower[z][x] || (o && (o->kind & 0xf00) == kRoomObjDoor)) || !FacesAway(x, z))
        continue;
      // shut: the leaf is further in and only the outermost part still counts as a way through
      int j = z;
      while (CellAt(x, j) == kCellWall && (g_attr[j][x] & 0xf0) != 0xf0) j--;
      // or a face carved into the wall is in between
      const RoomObj *above = z ? OwnerOf(x, z - 1) : NULL;
      if (CellAt(x, j) == kCellWall || (above && above->kind == 0x3b && g_attr[z][x] != 0x8e))
        continue;
      for (int i = x - 1; i <= x + 1; i++)
        if (g_cell[z][i] == kCellWall) g_way[z][i] = 1;
    }
  }
}

static void FindBlocks(void) {
  static uint16 stack[kTiles * kTiles];
  static uint8 end[kTiles][kTiles];
  memset(g_block, 0, sizeof(g_block));
  g_num_blocks = 0;
  memset(g_scrap, 0, sizeof(g_scrap));
  memset(g_outer, 0, sizeof(g_outer));
  if (!HasBlocks()) return;
  static const int8 kDirs[4][2] = { {1, 0}, {-1, 0}, {0, 1}, {0, -1} };
  enum { kNew = 255, kSide = 254, kScrap = 12 };
  memset(end, 0, sizeof(end));
  for (int s = 0; s < g_tw * g_th; s++) {
    if (IsMass(s % g_tw, s / g_tw) || end[s / g_tw][s % g_tw]) continue;
    int n = 0;
    stack[n++] = s, end[s / g_tw][s % g_tw] = 1;
    for (int i = 0; i < n; i++) {
      for (int k = 0; k < 4; k++) {
        int u = stack[i] % g_tw + kDirs[k][0], v = stack[i] / g_tw + kDirs[k][1];
        if (!IsMass(u, v) && !end[v][u]) end[v][u] = 1, stack[n++] = v * g_tw + u;
      }
    }
    for (int i = 0; i < n && n < kScrap; i++) g_scrap[stack[i] / g_tw][stack[i] % g_tw] = 1;
  }
  // leftovers of the drawing in the middle of the filler, no part of any wall
  memset(end, 0, sizeof(end));
  for (int s = 0; s < g_tw * g_th; s++) {
    if (CellAt(s % g_tw, s / g_tw) != kCellWall || end[s / g_tw][s % g_tw]) continue;
    int n = 0;
    bool loose = true;
    stack[n++] = s, end[s / g_tw][s % g_tw] = 1;
    for (int i = 0; i < n; i++) {
      for (int k = 0; k < 4; k++) {
        int u = stack[i] % g_tw + kDirs[k][0], v = stack[i] / g_tw + kDirs[k][1];
        loose &= IsMass(u, v);
        if (CellAt(u, v) == kCellWall && !end[v][u]) end[v][u] = 1, stack[n++] = v * g_tw + u;
      }
    }
    for (int i = 0; i < n && loose; i++) g_cell[stack[i] / g_tw][stack[i] % g_tw] = kCellVoid;
  }
  for (int x = 0; x < g_tw; x++) {
    for (int z = 1; z < g_th; z++) {
      if (!IsMass(x, z) || IsMass(x, z - 1)) continue;
      int e = z, empty = 0, way = 0;
      for (; e < g_th && IsMass(x, e); e++) empty += g_cell[e][x] == kCellVoid, way += g_way[e][x];
      if (e == g_th) empty = 1;
      // open from the floor to the outside
      for (int j = z; j < e && way; j++)
        if (g_cell[j][x] == kCellWall ? FacesAway(x, j) : g_cell[j][x] == kCellVoid && g_way[j - 1][x]) g_way[j][x] = 1;
      if (!way)
        for (int j = z; j < e; j++) g_block[j][x] = empty ? kNew : kSide, g_block_z[j][x] = z, end[j][x] = e;
      z = e;
    }
  }
  // columns with nothing but wall are its sides, or else two walls back to back
  for (bool more = true; more;) {
    more = false;
    for (int z = 0; z < g_th; z++)
      for (int x = 0; x < g_tw; x++)
        if (g_block[z][x] == kSide && (BlockAt(x - 1, z) == kNew || BlockAt(x + 1, z) == kNew))
          for (int j = g_block_z[z][x]; j < end[z][x]; j++) g_block[j][x] = kNew, more = true;
  }
  for (int i = 0; i < g_tw * g_th; i++)
    if (g_block[i / g_tw][i % g_tw] == kSide) g_block[i / g_tw][i % g_tw] = 0;
  // around the corners of the floors
  for (int k = 0; k < 6; k++) {
    int step = k & 1 ? 1 : -1;
    for (int z = 0; z < g_th; z++) {
      for (int i = 0; i < g_tw; i++) {
        int x = step > 0 ? i : g_tw - 1 - i;  // one tile at a time
        if (g_block[z][x] || g_way[z][x] || !IsMass(x, z) || BlockAt(x + step, z) != kNew) continue;
        g_block[z][x] = kNew, g_block_z[z][x] = g_block_z[z][x + step], end[z][x] = end[z][x + step];
      }
    }
  }
  for (int s = 0; s < g_tw * g_th; s++) {
    if (g_block[s / g_tw][s % g_tw] != kNew) continue;
    int n = 0, id = IntMin(g_num_blocks + 1, countof(g_blocks) - 1);
    g_num_blocks = id;
    Block *b = &g_blocks[id];
    int deep = kTiles;
    b->height = 0, b->closed = true;
    stack[n++] = s, g_block[s / g_tw][s % g_tw] = id;
    for (int i = 0; i < n; i++) {
      int x = stack[i] % g_tw, z = stack[i] / g_tw;
      if (g_cell[z][x] == kCellVoid && end[z][x] < g_th) deep = IntMin(deep, end[z][x] - g_block_z[z][x]);
      for (int k = 0; k < 4; k++) {
        int u = x + kDirs[k][0], v = z + kDirs[k][1];
        if (u < 0 || v < 0 || u >= g_tw || v >= g_th) { b->closed = false; continue; }
        if (g_block[v][u] == kNew) g_block[v][u] = id, stack[n++] = v * g_tw + u;
        else if (!g_block[v][u] && IsMass(u, v)) b->closed = false;
      }
    }
    b->behind = fminf(kBehind, fmaxf(deep * 8 - kWallBand * kWallLean - kTrimWidth * 2 - 4, 6));
  }
  for (int z = 0; z < g_th; z++)
    for (int x = 0; x < g_tw; x++)
      g_outer[z][x] = CellAt(x, z) == kCellVoid && !g_block[z][x] && !g_scrap[z][x] && !g_way[z][x];  // not in front of a way out
}

// Bends the walls around the blocks and lays out their tops.
static void FoldBlocks(void) {
  if (!HasBlocks()) return;
  for (int pass = 0; pass < 2; pass++) {
    for (int z = 0; z <= g_th; z++) {
      for (int x = 0; x <= g_tw; x++) {
        Fold *f = &g_fold[z][x];
        float px = x * 8, pz = z * 8, c[2] = { px, pz }, limit = 0;
        int id = 0;
        bool wall = false;
        for (int i = 0; i < 4; i++) {
          int u = x - (i & 1), v = z - (i >> 1), b = BlockAt(u, v);
          wall |= CellAt(u, v) != kCellVoid;
          if (!b) continue;
          id = b;
          if (z > g_block_z[v][u]) limit = fmaxf(limit, g_block_z[v][u] * 8 + g_blocks[b].behind * (f->ok && wall ? f->rise : 1));
        }
        if (!id) continue;
        Block *b = &g_blocks[id];
        if (wall && f->ok) {
          if (pass == 0) {
            if (f->rise > 0.99f) b->height = fmaxf(b->height, f->p[1]);
            continue;
          }
          NearestFloor(px, pz, c);
          if (c[1] == pz && c[0] != px) {  // on a side: where that side starts
            int u = (int)c[0] / 8 - (c[0] > px), v = IntMin(z, g_th - 1);
            if (BlockAt(u, v)) {
              int from = g_block_z[v][u];
              limit = z > from ? from * 8 + b->behind * f->rise : 0;
              // or where the diagonal before it ends
              if (limit > 0 && IsSlopeAttr(g_attr[from][u])) limit += kWallBand * kWallLean * f->rise;
            }
          }
          float base = f->p[1] - f->rise * kWallHeight, dx = px - c[0], dz = pz - c[1];
          // around a corner the ground is that of the floor, not that of its very edge
          if (dz > 0 && dx != 0 && !b->closed) {
            float g = GroundAt(c[0] - (dx > 0 ? 8 : -8), c[1] - 8);
            if (g > base && g < base + 12) f->p[1] += f->rise * (g - base), base = g;
          }
          // a few steps in front of a way out do not lower the wall next to it
          for (int i = -7; i <= 7 && dz > 0 && dx == 0 && !b->closed; i++) {
            float n[2] = { px + i * 8, pz };
            if (x + i < 0 || x + i > g_tw || !NearestFloor(px + i * 8, pz, n) || n[1] != c[1] || n[0] != px + i * 8) continue;
            float g = GroundAt(n[0], n[1]);
            if (g > base) f->p[1] += f->rise * (g - base), base = g;
          }
          if (b->closed) f->p[1] = base + f->rise * (b->height - base);
          if (dz > 0) {
            f->p[2] = c[1] + b->behind * (dx != 0 && fabsf(dx) > dz ? dz / fabsf(dx) : 1) * f->rise;
          } else if (f->p[2] < limit) {
            f->p[2] = limit;
            f->out[1] = fmaxf(f->out[1], kTrimWidth);
          }
        } else if (pass == 1) {
          f->p[0] = px, f->p[2] = fmaxf(pz, limit + 6), f->p[1] = b->height;
        }
      }
    }
  }
  // the top of one that is open to the outside joins edges at different heights
  for (int z = 0; z <= g_th; z++) {
    for (int x = 0; x <= g_tw; x++) {
      int id = 0;
      bool empty = true, outer = false;
      for (int i = 0; i < 4; i++) {
        int u = x - (i & 1), v = z - (i >> 1);
        if (BlockAt(u, v)) id = BlockAt(u, v);
        else if (u >= 0 && v >= 0 && u < g_tw && v < g_th && g_outer[v][u]) outer = true;
        empty &= CellAt(u, v) == kCellVoid;
      }
      if (!empty || (id ? g_blocks[id].closed : !outer)) continue;
      if (!id) {
        Fold *f = &g_fold[z][x];
        f->p[0] = x * 8, f->p[1] = kWallHeight, f->p[2] = z * 8;
      }
      float sum = 0, total = 0;
      for (int j = IntMax(z - 9, 0); j <= IntMin(z + 9, g_th); j++) {
        for (int i = IntMax(x - 9, 0); i <= IntMin(x + 9, g_tw); i++) {
          const Fold *f = &g_fold[j][i];
          if (!f->ok || f->rise < 0.99f || (CellAt(i, j) != kCellWall && CellAt(i - 1, j) != kCellWall && CellAt(i, j - 1) != kCellWall && CellAt(i - 1, j - 1) != kCellWall)) continue;
          float w = 1.0f / ((i - x) * (i - x) + (j - z) * (j - z) + 0.1f);
          w *= w, sum += f->p[1] * w, total += w;
        }
      }
      if (total > 0) g_fold[z][x].p[1] = sum / total;
    }
  }
}

// Folds the flat drawing into place: floor stays where it is, and the slanted
// band around it is raised into a wall.
static void FoldWalls(void) {
  for (int z = 0; z <= g_th; z++) {
    for (int x = 0; x <= g_tw; x++) {
      Fold *f = &g_fold[z][x];
      float px = x * 8, pz = z * 8, c[2] = { px, pz };
      f->ok = NearestFloor(px, pz, c) != 0;
      f->side = c[1] == pz && c[0] != px;
      float dx = px - c[0], dz = pz - c[1], d = fmaxf(fabsf(dx), fabsf(dz));
      f->rise = d > 0 ? d / (d + VoidDistance(px, pz)) : 0;
      f->p[0] = c[0] + dx * kWallLean;
      f->p[1] = GroundAt(c[0], c[1]) + f->rise * kWallHeight;
      f->p[2] = c[1] + dz * kWallLean;
      float cap = HasBlocks() ? kTrimWidth : kCapWidth;
      f->out[0] = d > 0 ? dx / d * cap : 0;
      f->out[1] = d > 0 ? dz / d * cap : 0;
    }
  }
  FoldBlocks();
}

// The walls nearest to the camera are left out so that it can look inside.
static bool IsNearWall(int tx, int tz) {
  float c[2];
  return !BlockAt(tx, tz) && FacesAway(tx, tz) && (!HasBlocks() || (NearestFloor(tx * 8 + 4, tz * 8 + 4, c) && tz * 8 + 4 > c[1]));
}

static float g_edge_u, g_edge_v;  // a spot with the color of the outer edge of the walls
static bool g_plain_edge;          // that edge is the same all around
static bool g_plain_trim;         // or else the molding has the brightest of its colors
static bool g_carved;              // it is, but for the joints between its stones

// Straight walls drawn diagonally come out as zigzags when they are raised. If
// the room has a piece of plain wall, that is used instead.
static int g_plain_x, g_plain_z, g_plain_w;  // in tiles, one or two wide; x < 0: none

static int g_brick_x, g_brick_z;            // a bank that faces the camera, three tiles high; x < 0: none

static void FindBricks(void) {
  g_brick_x = -1;
  for (int z = 1; z + 3 < g_th && g_brick_x < 0; z++)
    for (int x = 1; x + 1 < g_tw && g_brick_x < 0; x++)
      if (IsOpen(x, z - 1) && CellAt(x, z) == kCellLedge && (g_attr[z][x] & 0xf8) == 0x28 && CellAt(x, z + 1) == kCellLedge &&
          CellAt(x, z + 2) == kCellLedge && g_attr[z + 2][x] == 4 && IsUpper(x, z - 1) && !IsStairs(x, z + 1))
        g_brick_x = x, g_brick_z = z;
}

// The outer edge of walls made of carved stones: one color, crossed by dark joints.
static bool FindCarvedEdge(void) {
  static const int8 kTo[4][2] = { {-1, 0}, {0, -1}, {1, 0}, {0, 1} };
  // each side on its own: some rooms have a wall of another kind on one of them
  for (int k = 0; k < 4; k++) {
    int count[16] = { 0 }, total = 0, best = 0;
    for (int pass = 0; pass < 2; pass++) {
      for (int z = 0; z < g_th; z++) {
        for (int x = 0; x < g_tw; x++) {
          if (g_cell[z][x] != kCellWall || CellAt(x + kTo[k][0], z + kTo[k][1]) != kCellVoid) continue;
          for (int i = 0; i < 8; i++) {
            int u = x * 8 + (kTo[k][0] ? (kTo[k][0] > 0) * 7 : i), v = z * 8 + (kTo[k][1] ? (kTo[k][1] > 0) * 7 : i);
            int c = RoomPixel(u, v) & 15;
            if (pass == 0) {
              count[c]++, total++;
            } else if (c == best && i && i < 7) {
              g_edge_u = u + 0.5f, g_edge_v = v + 0.5f;
              return true;
            }
          }
        }
      }
      for (int c = 1; c < 16; c++)
        if (count[c] > count[best]) best = c;
      if (total < 32 || count[best] * 4 < total * 3) break;
    }
  }
  return false;
}

static void FindPlainWall(void) {
  g_plain_x = -1;
  for (int k = 0; k < 4 && g_plain_edge; k++) {
    // two wide if there is one, and above the floor rather than above a bank
    g_plain_w = 2 - (k & 1);
    for (int z = 1; z + 3 < g_th; z++) {
      for (int x = 1; x + 2 < g_tw; x++) {
        bool ok = k < 2 ? CellAt(x, z + 3) == kCellFloor : IsOpen(x, z + 3);
        for (int i = x; i < x + g_plain_w && ok; i++) {
          ok = CellAt(i, z - 1) == kCellVoid && (!g_open_sky || RoomPixel(i * 8 + 4, z * 8 + 12) == RoomPixel(0, 0));  // open between the pillars
          for (int j = z; j < z + 3 && ok; j++) {
            const RoomObj *o = OwnerOf(i, j);
            ok = CellAt(i, j) == kCellWall && o && (g_open_sky ? TileAt(x, j) == TileAt(x + 1, j) : o->kind == 1);
          }
        }
        if (ok) {
          g_plain_x = x, g_plain_z = z;
          return;
        }
      }
    }
  }
}

static float WallShade(const float p[3], float rise, float side) {
  float d = rise;
  if (rise <= 0) {
    // floor next to a wall that is in sight
    d = 24;
    int tx = (int)(p[0] / 8), tz = (int)(p[2] / 8);
    for (int j = tz - 3; j <= tz + 2; j++) {
      for (int i = tx - 3; i <= tx + 3; i++) {
        float cx, cz;
        if (CellAt(i, j) == kCellWall && !(g_used[j][i] & 2))
          d = fminf(d, ToCell(p[0], p[2], i, j, &cx, &cz));
      }
    }
    d /= 24;
  }
  return side * (0.74f + 0.26f * fminf(d * 1.6f, 1.0f));
}

// A piece of wall that got wider than its drawing, as around the outward corners, where
// the stones would come out slanted: it is laid with the ones of a plain wall instead.
static void PlainTri(const float p[3][3], const float rise[3], const float shade[3]) {
  int axis = fmaxf(fabsf(p[0][0] - p[1][0]), fmaxf(fabsf(p[1][0] - p[2][0]), fabsf(p[2][0] - p[0][0]))) >=
             fmaxf(fabsf(p[0][2] - p[1][2]), fmaxf(fabsf(p[1][2] - p[2][2]), fabsf(p[2][2] - p[0][2]))) ? 0 : 2;
  float w = g_plain_w * 8, lo = fminf(p[0][axis], fminf(p[1][axis], p[2][axis])), hi = fmaxf(p[0][axis], fmaxf(p[1][axis], p[2][axis]));
  for (float from = floorf(lo / w) * w; from < hi; from += w) {
    float a[8][5], b[8][5];
    int n = 3;
    for (int i = 0; i < 3; i++) memcpy(a[i], p[i], sizeof(p[i])), a[i][3] = rise[i], a[i][4] = shade[i];
    for (int side = 0; side < 2; side++) {
      float at = side ? from + w : from, k = side ? -1 : 1;
      int m = 0;
      for (int i = 0; i < n; i++) {
        const float *q = a[i], *t = a[(i + 1) % n];
        float d0 = (q[axis] - at) * k, d1 = (t[axis] - at) * k;
        if (d0 >= 0) memcpy(b[m++], q, sizeof(b[0]));
        if ((d0 >= 0) != (d1 >= 0)) {
          for (int j = 0; j < 5; j++) b[m][j] = q[j] + (t[j] - q[j]) * d0 / (d0 - d1);
          m++;
        }
      }
      memcpy(a, b, sizeof(a)), n = m;
    }
    for (int i = 1; i + 1 < n; i++) {
      const int at[3] = { 0, i, i + 1 };
      for (int j = 0; j < 3; j++) {
        const float *q = a[at[j]];
        Put(q[0], q[1], q[2], g_plain_x * 8 + fminf(fmaxf(q[axis] - from, 0.05f), w - 0.05f),
            g_plain_z * 8 + fminf((1 - q[3]) * 24, 23.95f), q[4]);
      }
    }
  }
}

static bool IsStretched(const float a[3], const float b[3], const float c[3]) {
  float x = fmaxf(fabsf(a[0] - b[0]), fmaxf(fabsf(b[0] - c[0]), fabsf(c[0] - a[0])));
  float z = fmaxf(fabsf(a[2] - b[2]), fmaxf(fabsf(b[2] - c[2]), fabsf(c[2] - a[2])));
  return fmaxf(x, z) > 11;
}

static void EmitCell(int tx, int tz) {
  static const uint8 kAt[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  const Fold *f[4];
  float uv[4][2], p[4][3], shade[4], side = 1.0f, c[2];
  int base = 0;
  bool wall = g_cell[tz][tx] == kCellWall;
  int near = wall ? NearestFloor(tx * 8 + 4, tz * 8 + 4, c) : 0;
  if (near)
    side = c[1] < tz * 8 + 3.99f ? 0.5f : c[0] > tx * 8 + 4.01f ? 0.80f : c[0] < tx * 8 + 3.99f ? 0.88f : 0.98f;
  for (int i = 0; i < 4; i++) {
    int x = tx + kAt[i][0], z = tz + kAt[i][1];
    f[i] = &g_fold[z][x];
    uv[i][0] = x * 8, uv[i][1] = z * 8;
    if (wall) {
      if (!f[i]->ok) return;
      memcpy(p[i], f[i]->p, sizeof(p[i]));
    } else {
      p[i][0] = x * 8, p[i][1] = IsUpper(tx, tz) ? kLedge : g_ground[z][x], p[i][2] = z * 8;
    }
    base += !wall || f[i]->rise <= 0;
    shade[i] = WallShade(p[i], wall ? f[i]->rise : 0, side);
  }
  if (near == 3 && g_plain_x >= 0) {
    for (int i = 0; i < 4; i++) {
      uv[i][0] = (g_plain_x + tx % g_plain_w + kAt[i][0]) * 8;
      uv[i][1] = g_plain_z * 8 + (1 - f[i]->rise) * 24;
    }
  }
  // back to back walls without anything between them
  if (wall && (fabsf(p[0][0] - p[2][0]) + fabsf(p[0][2] - p[2][2]) > 56 ||
               fabsf(p[1][0] - p[3][0]) + fabsf(p[1][2] - p[3][2]) > 56))
    return;
  int blank = wall ? BlankCorner(tx, tz) : -1;
  if (blank >= 0) {
    for (int k = 1; k <= 3; k++) {
      int i = (blank + k) & 3;
      Put(p[i][0], p[i][1], p[i][2], uv[i][0], uv[i][1], shade[i]);
    }
    return;
  }
  // the crease of a corner runs through its lowest and highest point
  float a = fabsf(p[0][1] - p[2][1]), b = fabsf(p[1][1] - p[3][1]);
  int low = 0;
  for (int i = 0; i < 4; i++) low += p[i][1] < fminf(fminf(p[0][1], p[1][1]), fminf(p[2][1], p[3][1])) + 0.5f;
  bool along = wall ? base == 3 : g_cell[tz][tx] == kCellLedge && (low == 3 || low == 1);
  bool turn = (along && IsSlopeAttr(g_attr[tz][tx])) ? b < a : b > a + 0.01f;
  if (wall && g_carved && g_plain_x >= 0 && near != 3 &&
      (turn ? IsStretched(p[1], p[2], p[3]) || IsStretched(p[1], p[3], p[0]) : IsStretched(p[0], p[1], p[2]) || IsStretched(p[0], p[2], p[3]))) {
    for (int k = 0; k < 2; k++) {
      int at[3] = { turn, (turn + 1 + k) & 3, (turn + 2 + k) & 3 };
      float q[3][3], rise[3], s[3];
      for (int i = 0; i < 3; i++) memcpy(q[i], p[at[i]], sizeof(q[i])), rise[i] = f[at[i]]->rise, s[i] = shade[at[i]];
      if (IsStretched(q[0], q[1], q[2])) PlainTri(q, rise, s);
      else for (int i = 0; i < 3; i++) Put(q[i][0], q[i][1], q[i][2], uv[at[i]][0], uv[at[i]][1], s[i]);
    }
    return;
  }
  if (turn) {
    float p2[4][3], uv2[4][2], s2[4];
    for (int i = 0; i < 4; i++) {
      memcpy(p2[i], p[(i + 1) & 3], sizeof(p2[i]));
      memcpy(uv2[i], uv[(i + 1) & 3], sizeof(uv2[i]));
      s2[i] = shade[(i + 1) & 3];
    }
    Quad(p2, uv2, s2);
  } else {
    Quad(p, uv, shade);
  }
}

// Where a side wall ends at an outward corner, half a tile of it is on the same
// tile as the near wall that is left out.
static void EmitHalfCell(int tx, int tz) {
  static const uint8 kAt[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  float c[2], x = tx * 8 + 4;
  if (NearestFloor(x, tz * 8 + 4, c) != 2)
    return;
  for (int i = 0; i < 4; i++) {
    if (!g_fold[tz + kAt[i][1]][tx + kAt[i][0]].side)
      continue;
    for (int k = 3; k <= 5; k++) {
      int vx = tx + kAt[(i + k) & 3][0], vz = tz + kAt[(i + k) & 3][1];
      const Fold *f = &g_fold[vz][vx];
      Put(f->p[0], f->p[1], f->p[2], vx * 8, vz * 8, WallShade(f->p, f->rise, c[0] > x ? 0.80f : 0.88f));
    }
    return;
  }
}

// A vertical face towards the camera where something was cut off, between two
// points of its upper rim, down to height |low|.
static void CutFace(const float a[3], const float b[3], float low, float k) {
  float s0 = k * (0.5f + 0.12f * (a[1] - low) / kWallHeight), s1 = k * (0.5f + 0.12f * (b[1] - low) / kWallHeight);
  float u = g_edge_u, v = g_edge_v;
  Quad((float[4][3]){ {a[0], a[1], a[2]}, {b[0], b[1], b[2]}, {b[0], low, b[2]}, {a[0], low, a[2]} },
       (float[4][2]){ {u, v}, {u, v}, {u, v}, {u, v} }, (float[4]){ s0, s1, 0.5f * k, 0.5f * k });
}

static void SlabFace(float x0, float x1, float z, float h) {
  FrontQuad(x0, x1, z, h - kSlab, h, g_edge_u, g_edge_u, g_edge_v, g_edge_v, 0.50f, 0.22f);
}

// The piece of it between two points of the wall. In a dungeon it is a molding: a line
// of shadow, a lit edge, the flat part, and the dark where it meets the top of the block.
// It goes down a little towards the inside, so that where two pieces of it cross the one
// whose edge is closer is seen, and they meet in a clean corner.
static void CapQuad(const Fold *a, const Fold *b, const float uv[4][2]) {
  static const float kAt[5] = { 0, 0.10f, 0.28f, 0.80f, 1 }, kShade[4] = { 0.60f, 1.18f, 0.92f, 0.46f };
  if (!HasBlocks()) {
    Quad((float[4][3]){ {a->p[0] + a->out[0], a->p[1], a->p[2] + a->out[1]}, {b->p[0] + b->out[0], b->p[1], b->p[2] + b->out[1]},
                        {b->p[0], b->p[1], b->p[2]}, {a->p[0], a->p[1], a->p[2]} }, uv, (float[4]){ 1.10f, 1.10f, 1.10f, 1.10f });
    return;
  }
  float dx = b->p[0] - a->p[0], dz = b->p[2] - a->p[2], len = sqrtf(dx * dx + dz * dz);
  if (len < 0.05f) return;
  float nx = -dz / len, nz = dx / len;
  if (nx * (a->out[0] + b->out[0]) + nz * (a->out[1] + b->out[1]) < 0) nx = -nx, nz = -nz;
  for (int i = 0; i < 4; i++) {
    float q[4][3], w[4][2], s = kShade[i];
    for (int k = 0; k < 4; k++) {
      bool first = k == 0 || k == 3;
      const Fold *f = first ? a : b;
      float t = k < 2 ? kAt[i + 1] : kAt[i];
      // as far along the wall as the corner with the next piece
      float along = (f->out[0] * dx + f->out[1] * dz) / len;
      along = first ? fminf(along, 0) : fmaxf(along, 0);
      q[k][0] = f->p[0] + (nx * kTrimWidth + dx / len * along) * t, q[k][1] = f->p[1] - t;
      q[k][2] = f->p[2] + (nz * kTrimWidth + dz / len * along) * t;
      for (int j = 0; j < 2; j++) w[k][j] = uv[3 - k][j] + (uv[k][j] - uv[3 - k][j]) * t;
    }
    Quad(q, w, (float[4]){ s, s, s, s });
  }
}

// The flat top of a block, in the color of the surroundings, and its side where it ends
// next to something that was left out.
static void EmitBlockTop(int tx, int tz) {
  static const uint8 kAt[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  static const int8 kTo[4][2] = { {0, -1}, {1, 0}, {0, 1}, {-1, 0} };
  float p[4][3], uv[4][2];
  for (int i = 0; i < 4; i++) {
    memcpy(p[i], g_fold[tz + kAt[i][1]][tx + kAt[i][0]].p, sizeof(p[i]));
    p[i][1] -= 1.5f, uv[i][0] = g_edge_u, uv[i][1] = g_edge_v;
  }
  bool top = CellAt(tx, tz) == kCellVoid;
  float s = !g_outer[tz][tx] && g_blocks[g_block[tz][tx]].closed ? -1 : -2;
  if (top) Quad(p, uv, (float[4]){ s, s, s, s });
  for (int k = 0; k < 4 && !g_outer[tz][tx]; k++) {
    int u = tx + kTo[k][0], v = tz + kTo[k][1], j = (k + 1) & 3;
    if (u >= 0 && v >= 0 && u < g_tw && v < g_th && g_outer[v][u]) continue;
    if (BlockAt(u, v) || !(CellAt(u, v) == kCellVoid || IsNearWall(u, v)) || (CellAt(u, v) == kCellWall && g_way[v][u])) continue;
    Quad((float[4][3]){ {p[k][0], p[k][1], p[k][2]}, {p[j][0], p[j][1], p[j][2]}, {p[j][0], -kSlab, p[j][2]}, {p[k][0], -kSlab, p[k][2]} },
         uv, (float[4]){ s, s, s, s });
  }
}

// A way out through a block: the walls on both sides of it, and the ground as far as
// the block goes, darker towards the outside.
static void EmitPassage(int tx, int tz) {
  float h = g_fold[tz][tx].ok ? g_fold[tz][tx].p[1] - g_fold[tz][tx].rise * kWallHeight : 0;
  for (int k = 0; k < 2; k++) {
    int u = k ? tx + 1 : tx - 1, x = tx + k;
    if (!BlockAt(u, tz)) continue;
    const Fold *a = &g_fold[tz][x], *b = &g_fold[tz + 1][x];
    float s0 = 0.34f - 0.20f * a->rise, s1 = 0.34f - 0.20f * b->rise;
    if (a->ok && b->ok)
      Quad((float[4][3]){ {a->p[0], a->p[1], a->p[2]}, {b->p[0], b->p[1], b->p[2]}, {b->p[0], h, b->p[2]}, {a->p[0], h, a->p[2]} },
           (float[4][2]){ {g_edge_u, g_edge_v}, {g_edge_u, g_edge_v}, {g_edge_u, g_edge_v}, {g_edge_u, g_edge_v} }, (float[4]){ s0, s1, s1, s0 });
  }
  if (tz + 1 < g_th && g_way[tz + 1][tx] && g_cell[tz + 1][tx] == kCellWall) return;
  float z0 = tz * 8 + 8, z1 = z0;
  for (int i = 0; i < 2; i++)
    if (g_fold[tz + 1][tx + i].ok) z1 = fmaxf(z1, g_fold[tz + 1][tx + i].p[2] + kTrimWidth);
  float u0 = tx * 8, v = z0 - 0.5f;
  Quad((float[4][3]){ {u0, h, z0}, {u0 + 8, h, z0}, {u0 + 8, h, z1}, {u0, h, z1} },
       (float[4][2]){ {u0, v}, {u0 + 8, v}, {u0 + 8, v}, {u0, v} }, (float[4]){ 0.16f, 0.16f, 0.02f, 0.02f });
}

// Top of the walls, along the sides of this tile that face the void.
static void EmitCap(int tx, int tz, bool cut) {
  static const uint8 kSide[4][4] = { {0, 0, 1, 0}, {1, 0, 1, 1}, {1, 1, 0, 1}, {0, 1, 0, 0} };
  static const int8 kTo[4][2] = { {0, -1}, {1, 0}, {0, 1}, {-1, 0} };
  static const uint8 kAt[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  int blank = BlankCorner(tx, tz);
  if (blank >= 0) {
    const uint8 *ka = kAt[(blank + 3) & 3], *kb = kAt[(blank + 1) & 3];
    const Fold *a = &g_fold[tz + ka[1]][tx + ka[0]], *b = &g_fold[tz + kb[1]][tx + kb[0]];
    if (!a->ok || !b->ok) return;
    float ix = kAt[(blank + 2) & 3][0] * 2 - 1, iz = kAt[(blank + 2) & 3][1] * 2 - 1;
    float ax = (tx + ka[0]) * 8, az = (tz + ka[1]) * 8, bx = (tx + kb[0]) * 8, bz = (tz + kb[1]) * 8;
    float uv[4][2] = { {ax + ix, az + iz}, {bx + ix, bz + iz}, {bx + ix * 4, bz + iz * 4}, {ax + ix * 4, az + iz * 4} };
    if (g_plain_edge || g_plain_trim)
      for (int i = 0; i < 4; i++) uv[i][0] = g_edge_u, uv[i][1] = g_edge_v;
    CapQuad(a, b, uv);
    return;
  }
  for (int k = 0; k < 4; k++) {
    if (CellAt(tx + kTo[k][0], tz + kTo[k][1]) != kCellVoid)
      continue;
    const Fold *a = &g_fold[tz + kSide[k][1]][tx + kSide[k][0]], *b = &g_fold[tz + kSide[k][3]][tx + kSide[k][2]];
    if (!a->ok || !b->ok || a->rise < 0.99f || b->rise < 0.99f ||
        fabsf(a->p[0] - b->p[0]) + fabsf(a->p[2] - b->p[2]) > (HasBlocks() ? 72 : 40))
      continue;
    int ix = -kTo[k][0], iz = -kTo[k][1];
    int ex = tx * 8 + (ix < 0 ? 7 : 0), ez = tz * 8 + (iz < 0 ? 7 : 0);
    float uv[4][2];
    for (int i = 0; i < 4; i++) {
      bool second = i == 1 || i == 2;
      float n = i >= 2 ? 7 : 2;
      uv[i][0] = g_plain_edge || g_plain_trim ? g_edge_u : iz ? (tx + kSide[k][second ? 2 : 0]) * 8 : ex + 0.5f + ix * n;
      uv[i][1] = g_plain_edge || g_plain_trim ? g_edge_v : ix ? (tz + kSide[k][second ? 3 : 1]) * 8 : ez + 0.5f + iz * n;
    }
    CapQuad(a, b, uv);
    if (cut && (k == 1 || k == 3)) {
      const Fold *f = k == 3 ? a : b;
      float o[3] = { f->p[0] + f->out[0], f->p[1], f->p[2] };
      float low = f->p[1] - kWallHeight;
      if (k == 3) CutFace(o, f->p, low, 1);
      else CutFace(f->p, o, low, 1);
      SlabFace(fminf(o[0], f->p[0]), fmaxf(o[0], f->p[0]), o[2], low);
    }
  }
}

// ---------------------------------------------------------------- furniture

// How each numbered object of the game stands up. The drawing of an object
// shows its top above its front: |front| is how many pixels are front.
struct ObjShape {
  uint16 kind;
  uint8 w, h;      // size of one piece in tiles where the object repeats, or 0
  uint8 front;
  uint8 height;
  uint8 depth;     // for upright things, how deep they are; 0: all of the drawing
  uint8 flags;
};
enum { kObjLight = 1, kObjWall = 2, kObjFire = 4, kObjOnTop = 8, kObjPot = 16 };

static const ObjShape kShapes[] = {
  { 0x022, 0, 0,  6,  9 },               // fence
  { 0x038, 2, 3, 14, 20, 12 },           // gargoyle
  { 0x039, 2, 4, 20, 26, 14 },           // statue
  { 0x03c, 2, 2,  8, 10 },               // stools
  { 0x03d, 2, 4, 16, 20, 14, kObjLight },  // standing torch
  { 0x04c, 0, 0,  8, 14 },               // counter
  { 0x04f, 0, 0,  0, 46, 0, kObjWall },  // shelf
  { 0x05d, 0, 0, 10, 14 },               // fallen column
  { 0x05e, 2, 2,  6, 11 },               // block
  { 0x05f, 0, 0,  6,  9 },               // fence
  { 0x069, 0, 0,  6,  9 },               // fence
  { 0x087, 2, 4, 16, 20, 14, kObjLight },
  { 0x088, 0, 0,  8, 10 },               // fallen column
  { 0x089, 2, 2,  6, 11 },
  { 0x08a, 0, 0,  6,  9 },
  { 0x08f, 0, 0,  8, 14 },
  { 0x0dd, 0, 0,  8, 15 },               // table
  { 0x11c, 4, 4, 13, 14, 22 },           // big urn
  { 0x120, 2, 2,  8, 12, 0, kObjLight },
  { 0x121, 2, 3, 14, 17 },               // barrel
  { 0x123, 0, 0,  8, 15 },               // table
  { 0x124, 4, 4, 24, 28, 18 },           // fairy statue
  { 0x127, 2, 2,  8, 10 },               // stool
  { 0x128, 4, 5,  8, 11 },               // bed
  { 0x129, 0, 0,  0, 54, 0, kObjWall | kObjFire },  // fireplace
  { 0x216, 2, 2,  8, 12 },
  { 0x219, 2, 2,  8, 12 },               // chest
  { 0x22c, 4, 4,  8, 14 },               // heavy block
  { 0x22f, 2, 2,  8, 12, 0, kObjPot },   // pot
  { 0x231, 4, 3, 12, 18 },               // big chest
  { 0x24b, 0, 0,  0, 46, 0, kObjWall },  // weapons
  { 0x24c, 0, 0, 12, 20, 0, kObjLight }, // forge
  { 0x24d, 0, 0,  6, 10 },               // water trough
  { 0x24e, 0, 0,  8, 13 },               // anvil
  { 0x258, 0, 0,  8, 14, 0, kObjOnTop },
  { 0x259, 0, 0,  8, 14, 0, kObjOnTop },
  { 0x25a, 0, 0,  8, 15, 0, kObjOnTop }, // dishes
  { 0x25b, 0, 0,  8, 11 },               // sink
  { 0x25c, 0, 0,  0, 46, 0, kObjWall },  // bookshelf
  { 0x25d, 0, 0, 10, 14 },               // stove
  { 0x25e, 2, 2,  9, 13 },
  { 0x25f, 0, 0,  8, 14, 0, kObjOnTop }, // bottles
  { 0x26b, 4, 4, 22, 28, 18 },           // eye on a pedestal
  { 0x400, 2, 2,  6, 12 },               // block that can be pushed
  { 0x401, 2, 2,  8, 12 },               // torch to be lit
};

static const ObjShape *ShapeOf(int kind) {
  for (int i = 0; i < countof(kShapes); i++)
    if (kShapes[i].kind == kind)
      return &kShapes[i];
  return NULL;
}

static void AddSpot(float x, float y, float z, float power, float r, float g, float b) {
  if (g_num_spots < kMaxSpots) {
    float *p = g_spot[g_num_spots], *c = g_spot_color[g_num_spots++];
    p[0] = x, p[1] = y, p[2] = z, p[3] = power;
    c[0] = r, c[1] = g, c[2] = b;
  }
}

// Floor like the one nearby, for below things that don't fill their drawing.
static void EmitPatch(int tx, int tz) {
  static const int8 kTry[] = { 4, -4, 8, -8, 2, -2, 6, -6 };
  for (int k = 0; k < countof(kTry) * 2; k++) {
    int x = tx + (k & 1 ? 0 : kTry[k >> 1]), z = tz + (k & 1 ? kTry[k >> 1] : 0);
    if (CellAt(x, z) != kCellFloor || g_attr[z][x] != 0)
      continue;
    const RoomObj *o = OwnerOf(x, z);
    if (o && ShapeOf(o->kind))
      continue;
    FlatQuad(tx * 8, tx * 8 + 8, tz * 8, tz * 8 + 8, GroundAt(tx * 8 + 4, tz * 8 + 4),
             x * 8, x * 8 + 8, z * 8, z * 8 + 8, 0.95f);
    return;
  }
}

// A piece of furniture: the lower part of its drawing becomes the front and the
// rest is laid over the whole footprint, so it still matches the collision.
static void EmitBox(int tx, int tz, int tw, int th, const ObjShape *s) {
  float x0 = tx * 8, x1 = x0 + tw * 8, z0 = tz * 8, z1 = z0 + th * 8;
  float base = GroundAt((x0 + x1) / 2, z1 - 4), h = base + s->height;
  float vf = z1 - IntMin(s->front, th * 8 - 2);  // where the front starts in the drawing
  float zb = s->depth ? z1 - s->depth : z0;
  FlatQuad(x0, x1, zb, z1, h, x0, x1, z0, vf, 1.06f);
  FrontQuad(x0, x1, z1, base, h, x0, x1, vf, z1, 0.90f, 0.72f);
  SideQuad(x0, zb, z1, base, h, x0 + 1.5f, z0, vf, 0.62f);
  SideQuad(x1, zb, z1, base, h, x1 - 1.5f, z0, vf, 0.62f);
  for (int z = tz; z < tz + th; z++) {
    for (int x = tx; x < tx + tw; x++) {
      g_used[z][x] |= 1;
      if (z * 8 + 8 <= zb) continue;
      g_surface[z][x] = h;
      g_box_top[z][x] = tz;
      g_box_len[z][x] = s->depth ? 1 : th;
    }
  }
  if (s->flags & kObjLight)
    AddSpot((x0 + x1) / 2, h + 7, (zb + z1) / 2, 1, 1.0f, 0.62f, 0.28f);
  if (s->kind == 0x401 && g_num_spots < kMaxSpots) {
    g_torch[g_num_torches].spot = g_num_spots;
    g_torch[g_num_torches].x = g_org_x + tx, g_torch[g_num_torches++].z = g_org_z + tz;
    AddSpot((x0 + x1) / 2, h + 7, (zb + z1) / 2, 0, 1.0f, 0.62f, 0.28f);
  }
}

// Round, with the drawing laid over it from where the camera looks.
static void EmitPot(int tx, int tz) {
  enum { kSides = 12, kRings = 9 };
  static const float kPot[kRings][2] = {  // radius, height
    {3.6f, 0}, {5.1f, 1.8f}, {6, 4.2f}, {6, 6.4f}, {5, 8.6f}, {3.5f, 9.8f}, {3.5f, 11.2f}, {2.4f, 11.2f}, {0, 9.6f},
  };
  float x = tx * 8 + 8, z = tz * 8 + 8, base = GroundAt(x, z + 4), v0 = (g_th + kBarRows) * 8;
  float up = cosf(kPitch), away = sinf(kPitch);
  FlatQuad(x - 8, x + 8, z - 8, z + 8, base, 16, 32, v0, v0 + 16, 0.95f);
  for (int i = 0; i + 1 < kRings; i++) {
    for (int k = 0; k < kSides; k++) {
      float p[4][3], uv[4][2], shade[4];
      for (int n = 0; n < 4; n++) {
        const float *ring = kPot[i + (n < 2)];
        float a = (k + (n == 1 || n == 2)) * 6.2831853f / kSides, dx = cosf(a) * ring[0], dz = sinf(a) * ring[0];
        p[n][0] = x + dx, p[n][1] = base + ring[1], p[n][2] = z + dz;
        uv[n][0] = 8 + dx, uv[n][1] = v0 + fmaxf(7 - (ring[1] - 5.6f) * up + dz * away, 0.5f);
        shade[n] = 0.84f + 0.02f * ring[1];
      }
      Quad(p, uv, shade);
    }
  }
  for (int j = tz; j < tz + 2; j++)
    for (int i = tx; i < tx + 2; i++)
      g_used[j][i] |= 1, g_surface[j][i] = base + 11;
  g_pot_x = tx, g_pot_z = tz;
}

// An open chest: the drawing shows the rim, the back of the inside, its bottom
// and, in the last five rows, the front.
static void EmitOpenChest(int tx, int tz) {
  float x0 = tx * 8, x1 = x0 + 16, z0 = tz * 8, z1 = z0 + 16, base = GroundAt(x0 + 8, z1 - 4), h = base + 8, low = base + 1.5f;
  FlatQuad(x0, x1, z0, z0 + 2, h, x0, x1, z0, z0 + 2, 1.06f);
  FlatQuad(x0, x1, z1 - 2, z1, h, x0, x1, z0 + 10, z0 + 11, 1.06f);
  FlatQuad(x0, x0 + 2, z0 + 2, z1 - 2, h, x0, x0 + 2, z0 + 2, z0 + 10, 1.06f);
  FlatQuad(x1 - 2, x1, z0 + 2, z1 - 2, h, x1 - 2, x1, z0 + 2, z0 + 10, 1.06f);
  FrontQuad(x0 + 2, x1 - 2, z0 + 2, low, h, x0 + 2, x1 - 2, z0 + 2, z0 + 6, 0.90f, 0.72f);
  SideQuad(x0 + 2, z0 + 2, z1 - 2, low, h, x0 + 3.5f, z0 + 3, z0 + 5, 0.80f);
  SideQuad(x1 - 2, z0 + 2, z1 - 2, low, h, x1 - 3.5f, z0 + 3, z0 + 5, 0.80f);
  FlatQuad(x0 + 2, x1 - 2, z0 + 2, z1 - 2, low, x0 + 2, x1 - 2, z0 + 6, z0 + 10, 0.90f);
  FrontQuad(x0, x1, z1, base, h, x0, x1, z0 + 11, z1, 0.90f, 0.72f);
  SideQuad(x0, z0, z1, base, h, x0 + 0.5f, z0 + 3, z0 + 5, 0.62f);
  SideQuad(x1, z0, z1, base, h, x1 - 0.5f, z0 + 3, z0 + 5, 0.62f);
  for (int j = tz; j < tz + 2; j++)
    for (int i = tx; i < tx + 2; i++)
      g_used[j][i] |= 1, g_surface[j][i] = h;
}

// The game marks the ones that burn in its list of things in the room, and takes
// the mark away when they go out.
static void FollowTorches(bool at_once) {
  for (int n = 0; n < g_num_torches; n++) {
    float *power = &g_spot[g_torch[n].spot][3];
    *power = 0;
    for (int i = dung_index_of_torches_start >> 1; i < 16; i++) {
      int pos = (dung_object_tilemap_pos[i] & 0x1fff) >> 1;
      if ((pos & 63) != g_torch[n].x || pos >> 6 != g_torch[n].z) continue;
      float to = dung_object_tilemap_pos[i] & 0x8000 ? 1 : 0, *level = &g_torch_level[i];
      *level = at_once ? to : *level < to ? fminf(*level + 0.07f, to) : fmaxf(*level - 0.035f, to);
      *power = *level;
      break;
    }
  }
}

// Blocks of two colors that sink into the floor and come out of it by turns.
// The second half of their drawings is for the ones that are orange.
enum { kPegHeight = 9 };
static float g_peg[2];

static bool IsPeg(int tx, int tz) {
  return tx >= 0 && tz >= 0 && tx < g_tw && tz < g_th && (g_attr[tz][tx] & 0xfe) == 0x66 && !BlockAt(tx, tz);
}

static bool FollowPegs(bool at_once) {
  float to[2] = { g_peg[0], g_peg[1] };
  bool changed = false;
  // the game says so only when they have arrived
  bool turned = main_module_index == 7 && submodule_index == 22 && subsubmodule_index >= 4;
  for (int z = 0; z < g_th; z++)
    for (int x = 0; x < g_tw; x++)
      if (IsPeg(x, z)) to[g_map[z][x] >> 2 & 1] = ((g_attr[z][x] & 1) != turned);
  for (int i = 0; i < 2; i++) {
    float was = g_peg[i];
    g_peg[i] = at_once ? to[i] : was < to[i] ? fminf(was + 0.12f, to[i]) : fmaxf(was - 0.12f, to[i]);
    changed |= g_peg[i] != was;
  }
  return changed;
}

static float PegAt(float x, float z) {
  int tx = (int)x >> 3, tz = (int)z >> 3;
  return IsPeg(tx, tz) ? g_peg[g_map[tz][tx] >> 2 & 1] * kPegHeight : 0;
}

// The drawing of one that is out shows its top above its front, within the rim of the hole.
static void EmitPegs(void) {
  for (int z = 0; z + 1 < g_th; z++) {
    for (int x = 0; x + 1 < g_tw; x++) {
      if (!IsPeg(x, z) || (g_map[z][x] & 3) != 0 || !IsPeg(x + 1, z + 1)) continue;
      float base = GroundAt(x * 8 + 8, z * 8 + 8), h = base + PegAt(x * 8, z * 8);
      if (h < base + 0.1f) continue;
      float x0 = x * 8 + 3, x1 = x0 + 10, z0 = z * 8 + 3, z1 = z0 + 10, v = z * 8, side = 0.6f;
      FlatQuad(x0, x1, z0, z1, h, x0, x1, v, v + 9, 1.08f);
      FrontQuad(x0, x1, z1, base, h, x0, x1, v + 8.5f, v + 13, 0.95f, 0.72f);
      SideQuad(x0, z0, z1, base, h, x0 + 1.5f, v + 9, v + 12, side);
      SideQuad(x1, z0, z1, base, h, x1 - 1.5f, v + 9, v + 12, side);
    }
  }
}

// How many lights burn: with many each one gives less.
static float SpotsLit(void) {
  float n = 0;
  for (int i = 0; i < g_num_spots; i++) n += fminf(g_spot[i][3], 1);
  return n;
}

// Dishes and the like belong to the table they were drawn on.
static int FurnitureAt(int tx, int tz) {
  int i = g_owner[g_lower[tz][tx]][g_org_z + tz][g_org_x + tx];
  if (!i) return 0;
  const ObjShape *s = ShapeOf(g_objs[i - 1].kind);
  if (s && !(s->flags & kObjOnTop)) return i;
  const RoomObj *o = &g_objs[i - 1];
  // a tile that speaks, at the foot of a statue
  for (int j = i - 1; o->kind == 0x213 && j > 0; j--) {
    const RoomObj *t = &g_objs[j - 1];
    if (t->kind == 0x26b && t->x0 <= o->x0 && t->x1 >= o->x1 && t->z0 <= o->z0 && t->z1 >= o->z1) return j;
  }
  for (int j = i - 1; j > 0; j--) {
    const RoomObj *t = &g_objs[j - 1];
    const ObjShape *b = ShapeOf(t->kind);
    if (b && t->bg1 == o->bg1 && !(b->flags & (kObjOnTop | kObjWall)) && !b->w && t->x0 <= o->x0 && t->x1 >= o->x1 && t->z0 <= o->z0 && t->z1 >= o->z1)
      return j;
  }
  return i;
}

static void EmitFurniture(int tx, int tz) {
  static const ObjShape kOther = { 0, 0, 0, 2, 8 };
  int id = FurnitureAt(tx, tz);
  const ObjShape *s = id ? ShapeOf(g_objs[id - 1].kind) : NULL;
  if (!s || (s->flags & kObjWall)) {
    EmitBox(tx, tz, 1, 1, &kOther);
    return;
  }
  // the first tile is the top left one of what is left of the object
  int w = 1, h = 1;
#define FREE(i, j) (CellAt(i, j) == kCellFloor && !g_used[j][i] && FurnitureAt(i, j) == id)
  while ((!s->w || w < s->w) && FREE(tx + w, tz)) w++;
  for (; !s->h || h < s->h; h++) {
    bool full = true;
    for (int i = 0; i < w && full; i++)
      full = FREE(tx + i, tz + h);
    if (!full) break;
  }
#undef FREE
  if ((s->flags & kObjPot) && w == 2 && h == 2) {
    EmitPot(tx, tz);
    return;
  }
  // open, its drawing is dark below the rim
  if (s->kind == 0x219 && w == 2 && h == 2 && RoomPixel(tx * 8 + 8, tz * 8 + 3) == RoomPixel(tx * 8 + 8, tz * 8)) {
    EmitOpenChest(tx, tz);
    return;
  }
  EmitBox(tx, tz, w, h, s);
  if (s->depth)
    for (int z = tz; z < tz + h; z++)
      for (int x = tx; x < tx + w; x++)
        EmitPatch(x, z);
}

// Things built against a north wall (shelf, fireplace) stick out onto the first
// floor row; their whole drawing is the front, about as tall as the wall.
// Pairs of candles on the wall, one every twelve tiles.
static void AddWallCandles(void) {
  for (int n = 0; n < g_num_objs; n++) {
    const RoomObj *o = &g_objs[n];
    int z = o->z1 - g_org_z;
    if (o->kind != 0x55 || z < 1 || z >= g_th)
      continue;
    for (int x = o->x0 - g_org_x; x + 4 <= o->x1 - g_org_x; x += 12) {
      if (x < 0 || x + 4 > g_tw || CellAt(x + 2, z - 1) != kCellWall || !g_fold[z][x + 2].ok)
        continue;
      const float *p = g_fold[z][x + 2].p;
      AddSpot(p[0], p[1] + 6, p[2] + 14, 2.2f, 1.0f, 0.62f, 0.28f);
    }
  }
}

// Where a wall in front runs diagonally only the half of the tile that is floor
// stays, with the edge of the floor along the diagonal.
static bool EmitFrontDiagonal(int x, int z) {
  if (CellAt(x, z) != kCellWall || BlockAt(x, z) || !IsSlopeAttr(g_attr[z][x]) || !IsOpen(x, z - 1) || IsOpen(x, z + 1))
    return false;
  bool w = IsOpen(x - 1, z), e = IsOpen(x + 1, z);
  if (w == e)
    return false;
  int at[3][2] = { {x, z}, {x + 1, z}, {w ? x : x + 1, z + 1} };
  float p[3][3];
  for (int i = 0; i < 3; i++) {
    p[i][0] = at[i][0] * 8, p[i][1] = g_ground[at[i][1]][at[i][0]], p[i][2] = at[i][1] * 8;
    Put(p[i][0], p[i][1], p[i][2], p[i][0], p[i][2], WallShade(p[i], 0, 1.0f));
  }
  const float *a = w ? p[2] : p[0], *b = w ? p[1] : p[2];
  float u = g_edge_u, v = g_edge_v;
  Quad((float[4][3]){ {a[0], a[1], a[2]}, {b[0], b[1], b[2]}, {b[0], b[1] - kSlab, b[2]}, {a[0], a[1] - kSlab, a[2]} },
       (float[4][2]){ {u, v}, {u, v}, {u, v}, {u, v} }, (float[4]){ 0.50f, 0.50f, 0.22f, 0.22f });
  return true;
}

static void EmitWallProps(void) {
  for (int n = 0; n < g_num_objs; n++) {
    const RoomObj *o = &g_objs[n];
    const ObjShape *s = ShapeOf(o->kind);
    int tx = o->x0 - g_org_x, tz = o->z0 - g_org_z, w = o->x1 - o->x0, end = o->z1 - g_org_z;
    if (o->bg1 || !s || !(s->flags & kObjWall) || tx < 0 || tz < 0 || tx + w > g_tw || end > g_th)
      continue;
    int row = tz;
    while (row < end && CellAt(tx + 1, row) == kCellWall) row++;
    if (row == tz || (row < end && !IsOpen(tx + 1, row)))
      continue;
    float foot = row * 8, x0 = tx * 8, x1 = x0 + w * 8, top = tz * 8;
    float z = row < end ? end * 8 : foot + 5, v = end * 8;
    float base = GroundAt(x0 + 8, z), h = base + s->height;
    FrontQuad(x0, x1, z, base, h, x0, x1, top, v, 1.02f, 0.86f);
    FlatQuad(x0, x1, foot - kWallBand * kWallLean, z, h, x0, x1, top + 0.5f, top + 2, 0.9f);
    SideQuad(x0, foot - 6, z, base, h, x0 + 1.5f, top + 4, v - 2, 0.6f);
    SideQuad(x1, foot - 6, z, base, h, x1 - 1.5f, top + 4, v - 2, 0.6f);
    for (int j = row; j < end; j++)
      for (int i = tx; i < tx + w; i++)
        g_used[j][i] |= 1;
    if (s->flags & kObjFire) {
      g_fire_pos[0] = (x0 + x1) * 0.5f, g_fire_pos[1] = base + 34, g_fire_pos[2] = z + 9;
      g_fire_power = 1;
    }
  }
}

// Each column of the bars stands on the spot where its drawing ends.
static void EmitSlide(void);

static void EmitBars(void) {
  if (g_slide.side) {
    EmitSlide();
    return;
  }
  for (int i = 0; i < g_num_bars; i++) {
    int x = g_bars[i].x, z = g_bars[i].z, end = z + 1;
    for (int j = i + 1; j < g_num_bars; j++)
      if (g_bars[j].x == x && g_bars[j].z == end) end++;
    float k = kWallHeight / 32, u = i % g_tw * 8, v = (g_th + i / g_tw) * 8, front = end * 8;
    float base = GroundAt(x * 8 + 4, front - 1), h = base + (end - z) * 8 * k;
    FrontQuad(x * 8, x * 8 + 8, front, h - 8 * k, h, u, u + 8, v, v + 8, 1.0f, 1.0f);
  }
}

static void EmitSlide(void) {
  int side = g_slide.side, zc = (g_slide.z0 + g_slide.z1) / 2;
  float x0 = g_slide.edge * 8 + g_slide.shift, z0 = g_slide.z0 * 8, z1 = g_slide.z1 * 8;
  // the wall of the room behind it, where this one ends up
  int back = side > 0 ? 0 : g_tw - 1;
  while (back >= 0 && back < g_tw && !IsOpen(back, zc)) back += side;
  float far = (side > 0 ? back : back + 1) * 8 - side * kWallBand * kWallLean;
  float top = x0 - side * kWallBand * kWallLean, rim = top - side * kCapWidth;
  if ((top - far) * side <= 12)  // open, but for the thickness of the drawing
    return;
  if ((rim - far) * side < 0) rim = far;
  // the wall goes on after it; that part starts with a corner
  bool goes_on = HasBlocks() && !g_slide.shift && IsOpen(g_slide.edge - (side < 0), g_slide.z1);
  // or it meets the wall nearest to the camera
  bool meets = !g_slide.shift && (BlockAt(g_slide.edge, g_slide.z1) || BlockAt(g_slide.edge - 1, g_slide.z1));
  for (int i = 0; i < g_num_bars; i++) {
    float p[4][3], uv[4][2], shade[4], u = i % g_tw * 8, v = (g_th + i / g_tw) * 8;
    static const uint8 kAt[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
    for (int k = 0; k < 4; k++) {
      float d = (g_slide.edge - g_bars[i].x - kAt[k][0]) * side * 8, z = (g_bars[i].z + kAt[k][1]) * 8;
      p[k][0] = x0 - side * d * kWallLean, p[k][1] = d / kWallBand * kWallHeight;
      p[k][2] = z == z0 ? z0 - d * kWallLean : z == z1 && meets ? z1 + d / kWallBand * kBehind : z == z1 && goes_on ? z1 + d * kWallLean : z;
      uv[k][0] = u + kAt[k][0] * 8, uv[k][1] = v + kAt[k][1] * 8;
      shade[k] = (side > 0 ? 0.88f : 0.80f) * (0.74f + 0.26f * fminf(d / kWallBand * 1.6f, 1));
    }
    Quad(p, uv, shade);
  }
  float zn = z0 - kWallBand * kWallLean, a = fminf(top, rim), b = fmaxf(top, rim), u = g_edge_u, v = g_edge_v;
  if (HasBlocks()) {
    // what is behind it is not to be seen before it opens: all of it looks like the surroundings
    Fold q[2] = { { .p = { top, kWallHeight + 1, zn }, .out = { -side * kTrimWidth, -kTrimWidth } }, { .p = { top, kWallHeight + 1, z1 + (meets ? kBehind : goes_on ? kWallBand * kWallLean : 0) }, .out = { -side * kTrimWidth, goes_on || meets ? kTrimWidth : 0 } } };
    float s[4] = { -2, -2, -2, -2 }, h = kWallHeight + (meets ? 1.5f : 0), hide = fminf((top - far) * side, kWallBand + kTrimWidth) + (meets ? kTrimWidth + 4 : 0);
    float x1 = far - side * hide, z2 = z1 + (meets ? kBehind + kTrimWidth + 4 : kWallBand), zb = zn - kTrimWidth - 4;
    CapQuad(&q[0], &q[1], (float[4][2]){ {u, v}, {u, v}, {u, v}, {u, v} });
    // where it ends
    if (!goes_on && !meets) {
      Quad((float[4][3]){ {rim, h, z1}, {top, h, z1}, {x0, 0, z1}, {rim, 0, z1} }, (float[4][2]){ {u, v}, {u, v}, {u, v}, {u, v} },
           (float[4]){ 0.62f, 0.62f, 0.5f, 0.5f });
      FrontQuad(fminf(rim, x0), fmaxf(rim, x0), z1, -kSlab, 0, u, u, v, v, 0.5f, 0.22f);
    }
    Quad((float[4][3]){ {rim, h, zb}, {x1, h, zb}, {x1, h, z2}, {rim, h, z2} }, (float[4][2]){ {u, v}, {u, v}, {u, v}, {u, v} }, s);
    Quad((float[4][3]){ {rim, h, z2}, {x1, h, z2}, {x1, -kSlab, z2}, {rim, -kSlab, z2} }, (float[4][2]){ {u, v}, {u, v}, {u, v}, {u, v} }, s);
    return;
  }
  FlatQuad(a, b, zn, z1, kWallHeight, u, u, v, v, 1.10f);
  FlatQuad(fminf(far, rim), fmaxf(far, rim), zn, z1, kWallHeight, 0.5f, 0.5f, 0.5f, 0.5f, 0.6f);
  FrontQuad(fminf(far, top), fmaxf(far, top), z1, 0, kWallHeight, u, u, v, v, 0.62f, 0.5f);
  Quad((float[4][3]){ {top, kWallHeight, z1}, {x0, 0, z1}, {x0, 0, z1}, {top, 0, z1} },
       (float[4][2]){ {u, v}, {u, v}, {u, v}, {u, v} }, (float[4]){ 0.62f, 0.5f, 0.5f, 0.5f });
}

static void FindWindow(void) {
  g_sun_power = 0;
  if (cur_palace_index_x2 != 0xff && cur_palace_index_x2 > 2) return;  // ornaments there
  for (int n = 0; n < g_num_objs && !g_sun_power; n++) {
    const RoomObj *o = &g_objs[n];
    int tx = o->x0 - g_org_x, z0 = o->z0 - g_org_z, z1 = o->z1 - g_org_z, col = tx;
    if (o->kind != 0x76 || o->bg1 || tx < 0 || tx >= g_tw || z0 < 0 || z1 > g_th)
      continue;
    int tile = TileAt(tx + 1, z0 + 1);
    if (tile < 0x144 || tile > 0x165)
      continue;  // means something else in the other tilesets
    while (CellAt(col, z0) == kCellWall) col++;
    g_sun_power = 1;
    g_window_x = col * 8 - kWallBand * kWallLean * 0.5f;
    g_window[0] = 13, g_window[1] = 41, g_window[2] = z0 * 8 + 2, g_window[3] = z1 * 8 - 2;
  }
}

// Whether the floor of the layer below goes on under an upper one.
static bool IsHollow(int tx, int tz) {
  int i = (g_org_z + tz) * kRoomTiles + g_org_x + tx;
  return !g_lower[tz][tx] && IsFloorAttr(dung_bg1_attr_table[i]) && !IsBlankTile(dung_bg1[i]);
}

// What is seen below the edge of the upper floor at (tx, tz): darkness, or the
// bricks of the bank if there is no way through.
static void UnderFace(float x0, float z0, float x1, float z1, int tx, int tz) {
  float h0 = g_ground[(int)z0 / 8][(int)x0 / 8], h1 = g_ground[(int)z1 / 8][(int)x1 / 8];  // of the ground there
  if (!g_bridge[tz][tx]) h0 = h1 = 0;
  float u = g_edge_u, v = g_edge_v, w = 0, h = 0, top = 0.16f, low = 0.02f;
  if (!IsHollow(tx, tz) && g_brick_x >= 0)
    u = g_brick_x * 8, v = g_brick_z * 8, w = 8, h = 24, top = 0.85f, low = 0.6f;
  Quad((float[4][3]){ {x0, kLedge, z0}, {x1, kLedge, z1}, {x1, h1, z1}, {x0, h0, z0} },
       (float[4][2]){ {u, v}, {u + w, v}, {u + w, v + h}, {u, v + h} }, (float[4]){ top, top, low, low });
}

// The brightest color with some presence along the outer edge of the walls.
static bool FindTrimColor(void) {
  static uint16 count[256], at_x[256], at_z[256];
  int total = 0, best = -1, light = -1;
  memset(count, 0, sizeof(count));
  for (int z = 0; z < g_th; z++) {
    for (int x = 0; x < g_tw; x++) {
      if (g_cell[z][x] != kCellWall || (CellAt(x - 1, z) != kCellVoid && CellAt(x + 1, z) != kCellVoid)) continue;
      for (int i = 0; i < 64; i++) {
        int c = RoomPixel(x * 8 + i % 8, z * 8 + i / 8) & 255;
        if (!c) continue;
        total++;
        if (!count[c]++) at_x[c] = x * 8 + i % 8, at_z[c] = z * 8 + i / 8;
      }
    }
  }
  for (int c = 1; c < 256; c++) {
    int p = aux_palette_buffer[c], l = (p & 31) * 3 + (p >> 5 & 31) * 6 + (p >> 10 & 31);
    if (count[c] * 12 >= total && l > light) light = l, best = c;
  }
  if (best < 0 || !count[best]) return false;
  g_edge_u = at_x[best] + 0.5f, g_edge_v = at_z[best] + 0.5f;
  return true;
}

static void BuildRoom(void) {
  memset(g_used, 0, sizeof(g_used));
  memset(g_surface, 0, sizeof(g_surface));
  memset(g_box_len, 0, sizeof(g_box_len));
  g_fire_power = 0;
  g_num_spots = g_num_torches = 0;
  g_pot_x = -1;
  FindLevels();
  FindGround();
  FindWaysOut();
  FindBlocks();
  FoldWalls();
  FindWindow();

  // which walls are left out; a door there stays, as a path on the floor
  int edges = 0;
  for (int z = 0; z < g_th; z++) {
    for (int x = 0; x < g_tw; x++) {
      if (IsNearWall(x, z)) g_used[z][x] |= 2;
      edges += g_cell[z][x] == kCellWall && CellAt(x - 1, z) == kCellVoid;
    }
  }
  // the color of their outer edge; beams and windows interrupt it here and there
  g_plain_edge = false;
  for (int z = 0, n = 0; z < g_th && !g_plain_edge; z++) {
    for (int x = 0; x < g_tw && !g_plain_edge; x++) {
      if (g_cell[z][x] != kCellWall || CellAt(x - 1, z) != kCellVoid)
        continue;
      int same = 1;
      while (same < 24 && CellAt(x, z + same / 8) == kCellWall &&
             RoomPixel(x * 8 + 1, z * 8 + same) == RoomPixel(x * 8 + 1, z * 8)) same++;
      g_plain_edge = same == 24;
      if (g_plain_edge || n++ == edges / 2)
        g_edge_u = x * 8 + 1.5f, g_edge_v = z * 8 + 4;
    }
  }
  g_carved = !g_plain_edge && HasBlocks() && FindCarvedEdge();
  g_plain_edge |= g_carved;
  g_plain_trim = !g_plain_edge && HasBlocks() && FindTrimColor();
  FindPlainWall();
  FindBricks();
  for (int z = 0; z < g_th; z++)
    for (int x = 0; x < g_tw; x++)
      if (g_way[z][x] && g_cell[z][x] == kCellWall) g_used[z][x] |= 4;

  AddWallCandles();
  EmitWallProps();
  for (int z = 0; z < g_th; z++)
    for (int x = 0; x < g_tw; x++)
      if (g_cell[z][x] == kCellFloor && !g_used[z][x]) {
        const RoomObj *o = OwnerOf(x, z);
        const ObjShape *s = o ? ShapeOf(o->kind) : NULL;
        // upright things may start above what can be bumped into; the corners of the slope
        // around a pit only look like something solid
        if (!(o && o->kind >= 0x225 && o->kind <= 0x228) &&
            (IsSolidAttr(g_attr[z][x]) || (s && s->depth && z + 1 < g_th && IsSolidAttr(g_attr[z + 1][x]) && OwnerOf(x, z + 1) == o)))
          EmitFurniture(x, z);
      }
  EmitPegs();
  g_furniture_end = g_nvtx;
  EmitBars();

  for (int z = 0; z < g_th; z++) {
    for (int x = 0; x < g_tw; x++) {
      int c = g_cell[z][x], used = g_used[z][x];
      if (g_block[z][x] || g_outer[z][x]) EmitBlockTop(x, z);
      if (c == kCellVoid || g_scrap[z][x] || (g_over_pit && g_attr[z][x] == 0x20 && TileAt(x, z) == TileAt(0, 0)))
        continue;
      bool below_cut = z + 1 >= g_th || (g_used[z + 1][x] & 2);
      if (used & 4) {
        float h = g_fold[z][x].ok ? g_fold[z][x].p[1] - g_fold[z][x].rise * kWallHeight : 0;
        FlatQuad(x * 8, x * 8 + 8, z * 8, z * 8 + 8, h, x * 8, x * 8 + 8, z * 8, z * 8 + 8, 0.95f);
        if (HasBlocks())
          EmitPassage(x, z);
        else if (!(z + 1 < g_th && (g_used[z + 1][x] & 4)))
          SlabFace(x * 8, x * 8 + 8, z * 8 + 8, h);
      } else if (EmitFrontDiagonal(x, z)) {
        continue;
      } else if (used & 2) {
        EmitHalfCell(x, z);
      } else {
        if (!(used & 1))
          EmitCell(x, z);
        if (c == kCellWall) {
          EmitCap(x, z, below_cut);
          const Fold *a = &g_fold[z + 1][x], *b = &g_fold[z + 1][x + 1];
          if (below_cut && a->ok && b->ok && fabsf(a->p[0] - b->p[0]) + fabsf(a->p[2] - b->p[2]) < 40) {
            float low = fminf(a->p[1] - a->rise * kWallHeight, b->p[1] - b->rise * kWallHeight);
            CutFace(a->p, b->p, low, 1);
            SlabFace(a->p[0], b->p[0], fmaxf(a->p[2], b->p[2]), low);
          }
        } else {
          if (below_cut && !(z + 1 < g_th && (g_used[z + 1][x] & 4)))
            SlabFace(x * 8, x * 8 + 8, z * 8 + 8, IsUpper(x, z) ? kLedge : g_ground[z + 1][x]);
          // where the floor goes on below another one it is dark
          if (!IsUpper(x, z)) {
            float u = x * 8, v = z * 8;
            bool f = c == kCellFloor;
            if (IsUpper(x, z - 1) && (f || g_bridge[z - 1][x])) UnderFace(u, v, u + 8, v, x, z - 1);
            if (IsUpper(x - 1, z) && (f || g_bridge[z][x - 1])) UnderFace(u, v + 8, u, v, x - 1, z);
            if (IsUpper(x + 1, z) && (f || g_bridge[z][x + 1])) UnderFace(u + 8, v, u + 8, v + 8, x + 1, z);
          }
          // the far side of a pit
          if (z > 0 && IsPit(x, z) && RoomPixel(x * 8 + 4, z * 8 - 4)) {
            float h = g_ground[z][x];
            FrontQuad(x * 8, x * 8 + 8, z * 8, h - 22, h, x * 8, x * 8 + 8, z * 8 - 8, z * 8 - 1, 0.45f, 0.05f);
          }
        }
      }
    }
  }
}

// ---------------------------------------------------------------- sprites

typedef struct Piece {
  int x, y, size, group;  // in world pixels
  bool shadow, flame;
  int ground;             // for a shadow, the line it is centered on
  int who;                // who drew it, see oam_owner.h
} Piece;

static int FindGroup(int *parent, int i) {
  while (parent[i] != i)
    i = parent[i] = parent[parent[i]];
  return i;
}

static float WorldHeight(float x, float y);
static float WorldFootZ(float x, float foot, float air);
static int LinkAir(void);
static void CameraEye(float eye[3]);
static int LinkX(void) { return g_world ? link_x_coord : (link_x_coord & 0x1ff) - g_org_x * 8; }
static int LinkZ(void) { return g_world ? link_y_coord : (link_y_coord & 0x1ff) - g_org_z * 8; }
static int AncX(int k) { return ((ancilla_x_lo[k] | ancilla_x_hi[k] << 8) & 0x1ff) - g_org_x * 8; }
static int AncY(int k) { return ((ancilla_y_lo[k] | ancilla_y_hi[k] << 8) & 0x1ff) - g_org_z * 8; }

// The lamp makes a flame that burns for a moment in front of Link. Its light
// stays a little longer. Returns the slot of the flame, or -1.
static int UpdateLamp(bool restart) {
  int slot = -1;
  for (int k = 0; k < 10; k++)
    if (ancilla_type[k] == 0x2f && ancilla_timer[k])
      slot = k;
  if (restart)
    g_lamp_power = 0;
  bool held = slot < 0 && dung_want_lights_out && hdr_dungeon_dark_with_lantern;
  if (slot < 0 && !held) {
    g_lamp_power = g_lamp_power < 0.01f ? 0 : g_lamp_power * 0.96f;
    return -1;
  }
  g_lamp_power += ((held ? 0.75f : 1) - g_lamp_power) * (restart ? 1 : held ? 0.08f : 0.35f);
  // kept clear of the walls and above whatever it is held over
  float x, z;
  if (held) {
    static const int8 kFront[4][2] = { {0, -13}, {0, 11}, {-15, 0}, {15, 0} };
    const int8 *front = kFront[link_direction_facing >> 1 & 3];
    static float dx, dz;
    float k = restart ? 1 : 0.2f;
    dx += (front[0] - dx) * k, dz += (front[1] - dz) * k;
    x = LinkX() + 8 + dx, z = LinkZ() + 20 + dz;
  } else {
    x = AncX(slot) + 8, z = AncY(slot) + 18;
  }
  for (int i = 0; i < 3 && !IsOpen((int)(x - 5) >> 3, (int)z >> 3); i++) x = (((int)(x - 5) >> 3) + 1) * 8 + 5;
  for (int i = 0; i < 3 && !IsOpen((int)(x + 5) >> 3, (int)z >> 3); i++) x = ((int)(x + 5) >> 3) * 8 - 5.01f;
  for (int i = 0; i < 3 && !IsOpen((int)x >> 3, (int)(z - 14) >> 3); i++) z = (((int)(z - 14) >> 3) + 1) * 8 + 14;
  for (int i = 0; i < 3 && !IsOpen((int)x >> 3, (int)(z + 4) >> 3); i++) z = ((int)(z + 4) >> 3) * 8 - 4.01f;
  x = fminf(fmaxf(x, 1), g_tw * 8 - 1), z = fminf(fmaxf(z, 1), g_th * 8 - 1);
  g_lamp_pos[0] = x;
  g_lamp_pos[2] = z;
  g_lamp_pos[1] = 15 + fmaxf(g_surface[(int)z >> 3][(int)x >> 3], GroundAt(x, z));
  return slot;
}

static bool IsFlamePiece(int slot, int tile, int x, int y) {
  static const uint8 kTiles2f[] = { 0x9c, 0xa4, 0xa5, 0xb2, 0xb3, 0xe3, 0xf3 };
  int dx = x - AncX(slot), dy = y - AncY(slot);
  if (dx < 0 || dx > 10 || dy < -4 || dy > 8)
    return false;
  for (int i = 0; i < countof(kTiles2f); i++)
    if (kTiles2f[i] == tile)
      return true;
  return false;
}

// Something Link just got, like from a chest. It belongs to him: at the place
// where the game puts it, it would be behind the front of the chest.
static bool IsReceivedItem(int tile, int x, int y) {
  if (tile != 0x24 && tile != 0x34) return false;
  for (int k = 0; k < 10; k++) {
    if (ancilla_type[k] != 0x22) continue;
    int ax = g_world ? ancilla_x_lo[k] | ancilla_x_hi[k] << 8 : AncX(k);
    int ay = g_world ? ancilla_y_lo[k] | ancilla_y_hi[k] << 8 : AncY(k);
    if (abs(x - ax) <= 12 && abs(y - ay) <= 20) return true;
  }
  return false;
}

// The game draws shadows as sprites of their own: low, and all one dark color.
static bool IsShadowPiece(const uint8 *cell, int size, int *center) {
  const uint8 *first = NULL;
  int y0 = size, y1 = 0;
  for (int y = 0; y < size; y++) {
    for (int x = 0; x < size; x++) {
      const uint8 *p = cell + (y * kAtlasW + x) * 4;
      if (!p[3]) continue;
      if (!first) first = p;
      if (memcmp(first, p, 3)) return false;
      y0 = IntMin(y0, y), y1 = IntMax(y1, y + 1);
    }
  }
  *center = (y0 + y1) / 2;
  return first && first[0] + first[1] + first[2] < 150 && y1 - y0 <= 8;
}

// Figures of the areas around, and those too far for the game to care: still
// until it brings them to life.
enum { kStillCells = kAtlasW / 16 * (kAtlasH / 16) - 128 };
typedef struct Still { int first, num; float cx, w, foot, base, line; } Still;
static Still g_still[96];
static struct { float x, y; int size; } g_still_pc[kStillCells];
static int g_num_still;

static void PlaceStill(void) {
  int cells = 0;
  const WorldArea *a;
  g_num_still = 0;
  for (int n = 0; (a = World_FiguresAt(n)) != NULL; n++) {
    if (a->org_x > g_cam_x + 340 || a->org_x + a->tiles * 8 < g_cam_x - 340) continue;
    const uint16 *raw = World_SpriteColors(a);
    uint8 colors[128][3];
    for (int i = 0; i < 128; i++) BuildColor(128 + i, raw[i], colors[i]);
    for (int k = 0, i = 0; k < a->num_figures; k++) {
      const WorldFigure *f = &a->figures[k];
      int i0 = i;
      while (i < a->num_pieces && a->pieces[i].who == k) i++;
      float x = f->x, y = f->y, z = (y + WorldHeight(x + 8, y + 8)) * kDepthScale;
      if ((f->active && !f->apart) || f->gone || fabsf(x - g_cam_x) > 340 || z < g_cam_z - 460 || z > g_cam_z + 330) continue;
      if (cells + i - i0 > kStillCells || g_num_still == countof(g_still)) return;
      Still *s = &g_still[g_num_still++];
      float left = 10000, right = 0;
      int ground = -1;
      bool usual = false;  // see BuildSprites
      for (int j = i0; j < i; j++) usual |= a->pieces[j].shadow;
      s->first = cells, s->foot = 0;
      for (int j = i0; j < i; j++) {
        const WorldPiece *q = &a->pieces[j];
        int at = 128 + cells, center;
        uint8 *cell = g_atlas_px + ((at >> 4) * 16 * kAtlasW + (at & 15) * 16) * 4;
        for (int t = 0; t < 256; t++) {
          uint8 *d = cell + ((t >> 4) * kAtlasW + (t & 15)) * 4;
          const uint8 *c = colors[q->px[t]];
          bool any = q->px[t] != 0;
          d[0] = any ? c[0] : 0, d[1] = any ? c[1] : 0, d[2] = any ? c[2] : 0, d[3] = any ? 255 : 0;
        }
        if ((q->shadow || !usual) && IsShadowPiece(cell, q->size, &center)) {
          ground = q->y + center + 3;
          memset(cell, 0, 16 * 4);
          for (int t = 1; t < 16; t++) memset(cell + t * kAtlasW * 4, 0, 16 * 4);
          continue;
        }
        g_still_pc[cells].x = q->x, g_still_pc[cells].y = q->y, g_still_pc[cells].size = q->size;
        left = fminf(left, q->x), right = fmaxf(right, q->x + q->size);
        s->foot = fmaxf(s->foot, q->y + q->size);
        cells++;
      }
      s->num = cells - s->first;
      if (!s->num) { g_num_still--; continue; }
      if (ground >= 0) s->foot = ground;
      s->cx = (left + right) * 0.5f, s->w = (right - left) * 0.5f + 1;
      s->base = WorldHeight(s->cx, s->foot - 3) * kHeightScale;
      s->line = WorldFootZ(s->cx, s->foot - 3, 0) + 3;
      float d = s->w * 0.55f;
      FlatQuad(s->cx - s->w, s->cx + s->w, s->line - 3 - d, s->line - 3 + d, s->base + 1, -1, 1, -1, 1, 0.4f);
    }
  }
}

// |across|: the unseen ones that only cast shadows, see BuildSprites.
static void DrawStill(bool across) {
  float stretch = 1.0f / cosf(kPitch);
  for (int n = 0; n < g_num_still; n++) {
    const Still *f = &g_still[n];
    for (int i = f->first; i < f->first + f->num; i++) {
      int at = 128 + i;
      float u = (at & 15) * 16, v = (at >> 4) * 16, s = g_still_pc[i].size, x = g_still_pc[i].x;
      float h1 = f->base + (f->foot - g_still_pc[i].y) * stretch, h0 = h1 - s * stretch;
      float z = f->line - 2 + (across ? (x - f->cx) * 0.7f : (f->first + f->num - i) * 0.02f);
      if (!across)
        FrontQuad(x, x + s, z, h0, h1, u, u + s, v, v + s, 1, 1);
      else
        Quad((float[4][3]){ {f->cx, h1, z}, {f->cx, h1, z + s * 0.7f}, {f->cx, h0, z + s * 0.7f}, {f->cx, h0, z} },
             (float[4][2]){ {u, v}, {u + s, v}, {u + s, v + s}, {u, v + s} }, (float[4]){ 1, 1, 1, 1 });
    }
  }
}

// The game only knows flat 16x16 pieces. Pieces that touch are taken as one
// character, and stood up on the line where the lowest of them ends.
static int g_glide_x, g_glide_y;  // from where Link is to where he is shown

// What Link's own sword and moves leave around him: it goes where he goes.
static bool IsLinksEffect(int who) {
  static const uint8 kTypes[] = { 0x0d, 0x22, 0x26, 0x2a, 0x2b, 0x30, 0x31, 0x35, 0x3b, 0x3c };
  if (who < kOwner_Ancilla) return false;
  for (int i = 0; i < countof(kTypes); i++)
    if (g_oam_owners.at[who].type == kTypes[i]) return true;
  return false;
}

// The line a figure stands on. Its outline changes with every pose and its
// shadow with the height, so the distance from its position is kept until it is
// clearly another.
static int SteadyFoot(int who, int bottom) {
  static struct { uint8 type, state, wait; int off, seen; bool used; } mem[kOwner_Count];
  int z = g_oam_owners.at[who].z, y = (uint16)(g_oam_owners.at[who].y - link_y_coord), off;
  if (z >= 0xf0) z -= 256;
  y = (int16)y + LinkZ();
  off = bottom + z - y;
  if (!mem[who].used || mem[who].type != g_oam_owners.at[who].type || mem[who].state < 9) {
    mem[who].used = true, mem[who].wait = 0, mem[who].off = off;
    mem[who].type = g_oam_owners.at[who].type;
  } else if (abs(off - mem[who].off) <= 3) {
    mem[who].wait = 0;
  } else if (abs(off - mem[who].seen) > 3) {
    mem[who].wait = 0;
  } else if (++mem[who].wait > 20) {
    mem[who].off += off > mem[who].off ? 1 : -1;
  }
  mem[who].seen = off, mem[who].state = g_oam_owners.at[who].state;
  return y + mem[who].off;
}

// Where a spot of the drawing of a wall or ledge north of the floor ended up.
static void OnWall(float x, float y, float *h, float *z) {
  int tx = IntMax(IntMin((int)x >> 3, g_tw - 1), 0), tz = IntMax(IntMin((int)y >> 3, g_th - 1), 0);
  const Fold *a = &g_fold[tz][tx], *b = &g_fold[tz + 1][tx];
  *h = GroundAt(x, y), *z = y;
  if (CellAt(tx, tz) == kCellWall && a->ok && b->ok) {
    float t = y / 8 - tz;
    *h = a->p[1] + (b->p[1] - a->p[1]) * t, *z = a->p[2] + (b->p[2] - a->p[2]) * t;
  }
}

// A way through a wall in the north is only painted on it. In the flat game
// whoever goes in disappears below its upper edge, whose tiles are drawn over
// the figures. Finds that edge for someone within; also the line of the floor.
static bool FindDoorway(int x, int y, float *edge, float *floor) {
  int tx = x >> 3, tz = y >> 3, row = tz;
  if (tx < 0 || tx >= g_tw || tz < 1 || tz >= g_th || g_cell[tz][tx] == kCellFloor) return false;
  while (row < g_th && row < tz + 7 && g_cell[row][tx] != kCellFloor) row++;
  if (CellAt(tx, row) != kCellFloor) return false;
  int top = row - 1;
  for (; top >= 0 && top > row - 7; top--) {
    int m = (top + g_org_z) * kTiles + tx + g_org_x, a = g_attr[top][tx];
    if (g_cell[top][tx] == kCellFloor) return false;  // stairs from one floor to another
    if (g_cell[top][tx] == kCellVoid || a == 1 || a == 2 || a == 4 || ((dung_bg1[m] | dung_bg2[m]) & 0x2000)) break;
  }
  if (row - 1 - top < 2 || top < 0) return false;
  // the dark of the opening goes on into the tile with the edge
  int v = top * 8 + 8, dark = RoomPixel(tx * 8 + 4, v);
  while (v > top * 8 && g_cell[top][tx] != kCellVoid && RoomPixel(tx * 8 + 4, v - 1) == dark) v--;
  *edge = v, *floor = row * 8;
  return true;
}

// The floor below someone, also within a wall: a way through a side wall is as high as
// the floor that it leads to.
static float FloorBelow(float x, float z) {
  float c[2];
  if (CellAt((int)x >> 3, (int)z >> 3) == kCellWall && NearestFloor(x, z, c) && c[1] == z) x = c[0];
  return GroundAt(x, z);
}

// The railings around the sunken floors are drawn from above, and nobody is ever
// over them.
// Takes from a piece of a figure what a railing next to him or before him hides.
// (x, h, z) is the upper left corner of the piece, |foot| the line he stands on.
static void HideByRailing(uint8 *cell, int size, float x, float h, float z, float stretch, float foot) {
  int tx = (int)x >> 3, tz = (int)foot >> 3, near = -1;
  for (int i = 0; i < 9 * 7 && near < 0; i++)
    if (IsRailing(tx + i % 9 - 3, tz + i / 9 - 5)) near = i;
  if (near < 0) return;
  int nx = tx + near % 9 - 3, nz = tz + near / 9 - 5;
  float top = fmaxf(fmaxf(g_ground[nz][nx], g_ground[nz][nx + 1]), fmaxf(g_ground[nz + 1][nx], g_ground[nz + 1][nx + 1])), eye[3];
  if (IsUpper(nx, nz)) top = kLedge;
  CameraEye(eye);
  for (int i = 0; i < size * size; i++) {
    uint8 *px = &cell[(i / size * kAtlasW + i % size) * 4];
    if (!px[3]) continue;
    // the spot of the floor behind this pixel
    float t = (eye[1] - top) / (eye[1] - h + (i / size + 0.5f) * stretch);
    int rx = (int)floorf(eye[0] + (x + i % size + 0.5f - eye[0]) * t) >> 3, rz = (int)floorf(eye[2] + (z - eye[2]) * t) >> 3;
    if (!IsRailing(rx, rz)) continue;
    while (IsRailing(rx, rz + 1)) rz++;
    if (rz * 8 + 8 > foot) px[3] = 0;  // one that ends before that is behind him
  }
}

// Whether someone who is at this place walks below the floor that is seen there.
static bool IsBelow(int who, int x, int z) {
  int k = who - kOwner_Sprite, a = who - kOwner_Ancilla, tx = x >> 3, tz = z >> 3;
  bool lower = who == kOwner_Link || who == kOwner_Follower ? link_is_on_lower_level == 1 :
               k >= 0 && k < 16 ? sprite_floor[k] == 1 : a >= 0 && a < 10 ? ancilla_floor[a] == 1 : false;
  return lower && IsUpper(tx, tz) && IsHollow(tx, tz);
}

static bool IsWallAt(float x, float h, float z);  // see room3d_world.inc

// How far something can be brought towards the eye without getting before a wall.
static float FreeWay(float x, float h, float z) {
  enum { kFar = 30 };  // passes over a pot or a rock
  float eye[3], d[3], len;
  CameraEye(eye);
  d[0] = eye[0] - x, d[1] = eye[1] - h, d[2] = eye[2] - z, len = sqrtf(d[0] * d[0] + d[1] * d[1] + d[2] * d[2]);
  for (int t = 3; t <= kFar; t += 3)
    if (IsWallAt(x + d[0] / len * t, h + d[1] / len * t, z + d[2] / len * t)) return t - 3;
  return kFar;
}

// Moves a corner that much nearer to the eye. It is seen at the same place.
static void BringNearer(Vtx *v, float way) {
  float eye[3], dx, dy, dz;
  CameraEye(eye);
  dx = eye[0] - v->x, dy = eye[1] - v->y, dz = eye[2] - v->z;
  float k = way / sqrtf(dx * dx + dy * dy + dz * dz);
  v->x += dx * k, v->y += dy * k, v->z += dz * k;
}

// Worms that crawl on the floor: every segment stands on its own spot, or a long one
// that goes north would rise into the air.
static bool IsWorm(int who) {
  int k = who - kOwner_Sprite;
  return !g_world && k >= 0 && k < 16 && (sprite_type[k] == 0x09 || sprite_type[k] == 0x18);
}

// The king with the mask is as deep as he is tall: he stands on his claws, whatever his head
// and his tail do. The bits of the mask fly before him.
static bool IsKing(int who, bool mask) {
  int k = who - kOwner_Sprite;
  return !g_world && k >= 0 && k < 16 && sprite_type[k] == 0x92 && (sprite_C[k] == 128) == mask;
}

// Their pieces come in order: two eyes, the head, and the rest of them, each either one
// piece or four that form a square.
static void JoinSegments(const Piece *pc, int *parent) {
  for (int who = kOwner_Sprite; who < kOwner_Sprite + 16; who++) {
    int at[128], n = 0;
    if (!IsWorm(who)) continue;
    for (int i = 0; i < 128; i++)
      if (pc[i].size && pc[i].who == who && FindGroup(parent, i) == i) at[n++] = i;
    for (int i = n > 2 ? 2 : 0, eyes = i; i < n;) {
      const Piece *p = &pc[at[i]];
      int len = 1;
      while (len < 4 && i + len < n && pc[at[i + len]].x == p->x + (len & 1) * 16 && pc[at[i + len]].y == p->y + (len >> 1) * 16) len++;
      if (len < 4) len = 1;
      for (int k = 1; k < len; k++) parent[at[i + k]] = at[i];
      for (; eyes > 0; eyes--) parent[at[eyes - 1]] = at[i];
      i += len;
    }
  }
}

static void BuildSprites(const uint8 (*pal)[3], int flame_slot) {
  static const uint8 kSizes[8][2] = { {8,16},{8,32},{8,64},{16,32},{16,64},{32,64},{16,32},{16,32} };
  Ppu *ppu = g_zenv.ppu;
  Piece pc[128];
  int parent[128];
  int foot[128], left[128], right[128], top[128];
  int lx = LinkX(), ly = LinkZ();
  int ox = (int)BG2HOFS_copy2 - link_x_coord + lx, oy = (int)BG2VOFS_copy2 - link_y_coord + ly;
  int link_group = -1, flame_group = -1;
  bool links[128] = { false }, sword[128] = { false }, got[128] = { false };
  int link_bottom = -1000;
  const OamOwners *own = &g_oam_owners;
  bool known = false;  // not right after loading a game
  for (int i = 0; i < 128; i++) known |= own->who[i] == kOwner_Link;

  g_num_end_text = 0;
  memset(g_atlas_px, 0, sizeof(g_atlas_px));
  for (int i = 0; i < 128; i++) {
    uint16 a = ppu->oam[i * 2], b = ppu->oam[i * 2 + 1];
    int high = ppu->oam[0x100 + (i >> 3)] >> ((i & 7) * 2);
    int sx = (a & 0xff) + (high & 1) * 256, sy = a >> 8;
    int size = kSizes[ppu->objSize][high >> 1 & 1];
    parent[i] = i;
    pc[i].size = 0;
    int slot = own->who[i] - kOwner_Sprite;
    if (g_world && slot >= 0 && slot < 16 && World_IsApart(slot)) continue;  // see PlaceStill
    // Unused ones are put on line 0xf0, but Link also passes it when he leaves an area.
    // His are told by the other half of him, right above or below.
    bool his = g_world && (b & 0x1ff) < 0x20 && size == 16, real = sy != 0xf0;
    for (int j = 0; j < 128 && his && !real; j++) {
      int d = abs((int8)((ppu->oam[j * 2] >> 8) - sy));
      real = (ppu->oam[j * 2 + 1] & 0x1ff) < 0x20 && abs((ppu->oam[j * 2] & 0xff) - (a & 0xff)) <= 3 && d >= 5 && d <= 11;
    }
    if (!real || size > 16)
      continue;
    // the spark of a blow on the mask is sent to a place that makes no sense, often off the screen
    if (!g_world && known && own->who[i] == kOwner_None && sy >= 0xe0 && sy < 0xf0)
      continue;
    int link_line = link_y_coord - BG2VOFS_copy2;
    if (sx >= 256 + ppu->extraLeftRight) sx -= 512;
    if (his && link_line >= 0xc0) {}
    else if (sy >= (his && link_line < 0x20 ? 0xe0 : 0xf0)) sy -= 256;
    int adr = (b & 0x100) ? ppu->objTileAdr2 : ppu->objTileAdr1;
    uint8 *cell = g_atlas_px + ((i >> 4) * 16 * kAtlasW + (i & 15) * 16) * 4;
    for (int t = 0; t < (size == 16 ? 4 : 1); t++) {
      int cx = t & 1, cy = t >> 1;
      int scx = (b & 0x4000) && size == 16 ? 1 - cx : cx, scy = (b & 0x8000) && size == 16 ? 1 - cy : cy;
      int tile = ((((b & 0xff) >> 4) + scy) << 4 & 0xf0) | (((b & 0xf) + scx) & 0xf);
      DrawTile4bpp(cell + (cy * 8 * kAtlasW + cx * 8) * 4, kAtlasW * 4,
                   &ppu->vram[(adr + tile * 16) & 0x7fff], b & 0x4000, b & 0x8000,
                   pal + 128 + (b >> 9 & 7) * 16);
    }
    bool any = false;
    for (int y = 0; y < size && !any; y++)
      for (int x = 0; x < size && !any; x++)
        any = cell[(y * kAtlasW + x) * 4 + 3] != 0;
    if (!any)
      continue;
    if (IsEndText(i, b & 0x1ff, a >> 8, size)) {
      if (g_num_end_text < countof(g_end_text)) {
        g_end_text[g_num_end_text].x = sx, g_end_text[g_num_end_text].y = sy;
        g_end_text[g_num_end_text].size = size, g_end_text[g_num_end_text++].cell = i;
      }
      continue;
    }
    // someone in the room next door
    if (!g_world && (sx + ox + size <= 0 || sx + ox >= g_tw * 8 || sy + oy + size <= -16 || sy + oy >= g_th * 8 + 16))
      continue;
    pc[i] = (Piece){ sx + ox, sy + oy, size, 0 };
    pc[i].flame = flame_slot >= 0 && IsFlamePiece(flame_slot, b & 0xff, pc[i].x, pc[i].y);
    // while he looks for a place to land his position is ahead of him
    links[i] = g_world && !(b & 0x100) && (b & 0xff) < 0x20 && abs(pc[i].x + size / 2 - lx - 8) < 20 &&
               pc[i].y > ly - 120 && pc[i].y < ly + 40;
    int who = pc[i].who = own->who[i];
    bool other = known && who >= kOwner_Follower && who < kOwner_Ancilla;
    if (known) links[i] = who == kOwner_Link || (links[i] && !other);
    int tile = b & 0x1ff;
    got[i] = IsReceivedItem(tile, pc[i].x, pc[i].y);
    if (g_charge > 0.03f && !other && (tile == 5 || tile == 6 || tile == 0x15 || tile == 0x16) &&
        abs(pc[i].x + size / 2 - lx - 8) < 34 && abs(pc[i].y + size / 2 - ly - 12) < 40) {
      sword[i] = true;
    }
    int center = 0;
    pc[i].shadow = !pc[i].flame && IsShadowPiece(cell, size, &center);
    pc[i].ground = pc[i].y + center;
    if (pc[i].flame) {
      if (flame_group < 0) flame_group = i;
      parent[i] = flame_group;
    }
  }
  // Who has the usual shadow has no other: a dark bit of a weapon is not one.
  bool usual[kOwner_Count] = { false };
  for (int i = 0; i < 128; i++) {
    int t = ppu->oam[i * 2 + 1] & 0x1ff;
    if (pc[i].size && pc[i].shadow && (t == 0x6c || t == 0x38)) usual[pc[i].who] = true;
  }
  for (int i = 0; i < 128; i++) {
    int t = ppu->oam[i * 2 + 1] & 0x1ff;
    if (pc[i].size && pc[i].who >= kOwner_Sprite && pc[i].who < kOwner_Ancilla && usual[pc[i].who] && t != 0x6c && t != 0x38)
      pc[i].shadow = false;
  }

  for (int i = 0; i < 128; i++) {
    if (!pc[i].size || pc[i].flame) continue;
    int mx = pc[i].x + pc[i].size / 2, my = pc[i].y + pc[i].size / 2;
    if (links[i] && !pc[i].shadow) link_bottom = IntMax(link_bottom, pc[i].y + pc[i].size);
    bool near = mx >= lx - 4 && mx <= lx + 20 && my >= ly - 4 && my <= ly + 34;
    if (known && pc[i].who >= kOwner_Follower && pc[i].who < kOwner_Ancilla)
      near = own->at[pc[i].who].state == 10;  // in his hands
    if (near || HasFallen() || links[i] || sword[i] || got[i] || (known && IsLinksEffect(pc[i].who))) {
      if (link_group < 0) link_group = i;
      else parent[FindGroup(parent, i)] = FindGroup(parent, link_group);
    }
  }
  if (g_world && link_group >= 0) {
    for (int i = 0; i < 128; i++)
      if (pc[i].size && FindGroup(parent, i) == FindGroup(parent, link_group))
        pc[i].x += g_glide_x, pc[i].y += g_glide_y;
    lx += g_glide_x, ly += g_glide_y, link_bottom += g_glide_y;
  }
  if (!g_world) JoinSegments(pc, parent);
  for (int i = 0; i < 128; i++) {
    for (int j = i + 1; j < 128 && pc[i].size; j++) {
      if (IsWorm(pc[i].who)) break;
      if (!pc[j].size || pc[i].flame || pc[j].flame || FindGroup(parent, i) == FindGroup(parent, j)) continue;
      // Link never merges with whoever stands next to him
      if (link_group >= 0 && (FindGroup(parent, i) == FindGroup(parent, link_group) ||
                              FindGroup(parent, j) == FindGroup(parent, link_group))) continue;
      if (pc[i].who != pc[j].who) continue;
      int gap = IsKing(pc[i].who, false) ? 256 : pc[i].who ? 8 : 0;  // the hand is not always drawn between arm and sword
      if (pc[i].x < pc[j].x + pc[j].size + gap && pc[j].x < pc[i].x + pc[i].size + gap &&
          pc[i].y <= pc[j].y + pc[j].size + gap && pc[j].y <= pc[i].y + pc[i].size + gap)
        parent[FindGroup(parent, j)] = FindGroup(parent, i);
    }
  }
  // Something high in the air is apart from its shadow: look straight up for it.
  for (int i = 0; i < 128; i++) {
    int best = -1;
    if (!pc[i].size || !pc[i].shadow) continue;
    for (int j = 0; j < 128; j++) {
      if (!pc[j].size || pc[j].shadow || pc[j].flame || pc[j].who != pc[i].who) continue;
      int dx = pc[j].x + pc[j].size / 2 - pc[i].x - pc[i].size / 2, dy = pc[i].y - pc[j].y;
      if (FindGroup(parent, j) == FindGroup(parent, i)) { best = -1; break; }
      if (abs(dx) <= 4 && dy >= 0 && dy < 64 && (best < 0 || pc[j].y > pc[best].y) &&
          (link_group < 0 || FindGroup(parent, j) != FindGroup(parent, link_group)))
        best = j;
    }
    if (best >= 0)
      parent[FindGroup(parent, i)] = FindGroup(parent, best);
  }
  for (int i = 0; i < 128; i++)
    foot[i] = -1000, left[i] = 10000, right[i] = -10000, top[i] = 10000;  // the world is 4096 wide
  for (int i = 0; i < 128; i++) {
    if (!pc[i].size) continue;
    int g = pc[i].group = FindGroup(parent, i);
    foot[g] = IntMax(foot[g], pc[i].y + pc[i].size);
    top[g] = IntMin(top[g], pc[i].y);
    left[g] = IntMin(left[g], pc[i].x);
    right[g] = IntMax(right[g], pc[i].x + pc[i].size);
  }
  for (int i = 0; i < 128; i++)  // whoever has a shadow stands where that is
    if (pc[i].size && pc[i].shadow)
      foot[pc[i].group] = pc[i].ground + 3;
  // the piece of a figure that is at his position moves along with that
  bool placed[kOwner_Count] = { false };
  int king = -1000;
  for (int n = 0; n < 256; n++) {
    int i = n & 127, g = pc[i].group, who = pc[i].who;
    if (!pc[i].size || pc[i].flame || who < kOwner_Sprite || who >= kOwner_Ancilla || placed[who] || IsWorm(who)) continue;
    if (n < 128 && !pc[i].shadow) continue;
    int x = (int16)(own->at[who].x - link_x_coord) + LinkX(), y = (int16)(own->at[who].y - link_y_coord) + LinkZ();
    int z = own->at[who].z >= 0xf0 ? own->at[who].z - 256 : own->at[who].z;
    if (left[g] > x + 16 || right[g] < x || top[g] > y - z + 24 || (n >= 128 && foot[g] < y - z - 16)) continue;
    placed[who] = true;
    foot[g] = SteadyFoot(who, n < 128 ? foot[g] - z : foot[g]);
    if (IsKing(who, false)) foot[g] = king = y + 37;
  }
  if (flame_group >= 0)
    foot[flame_group] = AncY(flame_slot) + 20;
  if (link_group >= 0) {
    // his own position is steadier than the outline, which a sword changes
    int g = FindGroup(parent, link_group);
    foot[g] = ly + 24;
    left[g] = lx, right[g] = lx + 16;
  }

  float base[128], line[128];  // height and depth of the ground they stand on
  int lying[128];  // row of the furniture this one lies on, or -1
  float shift[128] = { 0 };  // to the side
  float limit[128];  // nothing of them is seen above this
  bool flat[128];    // a drawing on the floor
  bool round[128] = { false };  // looks bent if it leans to the side like the walls do
  for (int g = 0; g < 128; g++) {
    base[g] = 0, lying[g] = -1, line[g] = foot[g], limit[g] = 10000, flat[g] = false;
    if (foot[g] == -1000) continue;
    int type = pc[g].who >= kOwner_Sprite && pc[g].who < kOwner_Sprite + 16 ? sprite_type[pc[g].who - kOwner_Sprite] : -1;
    round[g] = !g_world && (type == 0x1e || type == 0x93 || type == 0x92 || IsWorm(pc[g].who));  // crystal switch, bumper
    if (!g_world && type == 0x63) {  // the pit in the sand
      flat[g] = true, base[g] = GroundAt((left[g] + right[g]) * 0.5f, foot[g] - 4) + 0.3f;
      continue;
    }
    if (!g_world && type >= 0x66 && type <= 0x68) {  // cannons that slide along a wall look out of it
      float c[2], x = (left[g] + right[g]) * 0.5f, z = foot[g] - 8;
      if (NearestFloor(x, z, c)) {
        base[g] = GroundAt(c[0], c[1]) + 16;
        if (c[0] != x) shift[g] = c[0] + (x > c[0] ? -2 : 2) - x;
        else line[g] = c[1] + 2;
      }
      continue;
    }
    float w = (right[g] - left[g]) * 0.5f + 1, cx = (left[g] + right[g]) * 0.5f, d = w * 0.55f;
    if (g_world) {
      base[g] = WorldHeight(cx, foot[g] - 3) * kHeightScale;
      line[g] = WorldFootZ(cx, foot[g] - 3, link_group >= 0 && g == FindGroup(parent, link_group) ? IntMax(LinkAir(), link_bottom > -1000 ? ly + 24 - link_bottom : 0) : 0) + 3;
      FlatQuad(cx - w, cx + w, line[g] - 3 - d, line[g] - 3 + d, base[g] + 1.0f, -1, 1, -1, 1, 0.4f);
      continue;
    }
    // Drawn entirely within a piece of furniture: a blanket, someone in bed.
    int tx = (left[g] + right[g]) / 16, tz0 = (top[g] + 5) >> 3, tz1 = (foot[g] - 5) >> 3;
    base[g] = FloorBelow((left[g] + right[g]) * 0.5f, foot[g] - 4) + PegAt((left[g] + right[g]) * 0.5f, foot[g] - 4);
    if (IsBelow(link_group >= 0 && g == FindGroup(parent, link_group) ? kOwner_Link : pc[g].who, (int)cx, foot[g] - 4))
      base[g] = 0, limit[g] = kLedge - 1;  // what is above covers the rest
    if (tx >= 0 && tx < g_tw && tz0 >= 0 && tz1 >= tz0 && tz1 < g_th &&
        g_box_len[tz0][tx] > 2 && g_box_len[tz1][tx] && g_box_top[tz0][tx] == g_box_top[tz1][tx]) {
      base[g] = g_surface[tz0][tx];
      lying[g] = g_box_top[tz0][tx];
      continue;
    }
    if (g == flame_group) continue;
    float edge, floor;
    if (FindDoorway((int)cx, foot[g] - 1, &edge, &floor)) {
      float eye[3], h, z;
      CameraEye(eye);
      OnWall(cx, foot[g], &base[g], &line[g]);
      line[g] += 5;  // the figure is a little behind its line
      OnWall(cx, edge, &h, &z);
      limit[g] = eye[1] + (h - eye[1]) * (line[g] - eye[2]) / (z - eye[2]);
      if (foot[g] - edge < 6) limit[g] = -10000;  // no last bit of the feet stuck to the edge
      if (HasFallen()) limit[g] = 10000;  // but there he has to be seen
      if (foot[g] < floor - 3) continue;
    }
    // soft round shadow; v beyond the texture tells the shader to draw it
    float cz = foot[g] - 3;
    FlatQuad(cx - w, cx + w, cz - d, cz + d, base[g] + 0.4f, -1, 1, -1, 1, 0.5f);
  }
  if (g_world) PlaceStill();
  g_shadow_end = g_nvtx;
  if (g_world) DrawStill(false);

  // Upright figures look shorter from above; undo that so they keep their shape.
  float stretch = 1.0f / cosf(kPitch);
  if (link_group >= 0) {
    int g = FindGroup(parent, link_group);
    g_link_at[0] = lx + 8, g_link_at[1] = base[g] + 12 * stretch, g_link_at[2] = line[g];
  }
  g_num_blade = 0;
  int blade_vtx[countof(g_blade)][2], num_blade_vtx = 0;
  double blade[6] = { 0 };  // sums over the pixels of the sword
  float sword_z = 0;
  for (int n = 0; n < 256; n++) {
    int i = n & 127;
    if (n == 128) g_flame_start = g_nvtx;
    if (!pc[i].size || pc[i].shadow || pc[i].flame != (n >= 128)) continue;
    int g = pc[i].group;
    float u = (i & 15) * 16, v = (i >> 4) * 16, s = pc[i].size;
    if (lying[g] >= 0) {
      // same stretch as the top of the furniture below, see EmitBox
      float z0 = lying[g] * 8, len = g_box_len[lying[g]][((left[g] + right[g]) / 16)] * 8;
      float k = len / (len - 8), h = base[g] + 0.5f + (128 - i) * 0.01f;
      FlatQuad(pc[i].x, pc[i].x + s, z0 + (pc[i].y - z0) * k, z0 + (pc[i].y + s - z0) * k, h,
               u, u + s, v, v + s, 1.06f);
      continue;
    }
    if (flat[g]) {
      FlatQuad(pc[i].x, pc[i].x + s, pc[i].y, pc[i].y + s, base[g] + (128 - i) * 0.005f, u, u + s, v, v + s, 1.0f);
      continue;
    }
    float h1 = base[g] + (foot[g] - pc[i].y) * stretch, h0 = h1 - s * stretch;
    // lower entries are drawn over higher ones
    float z = line[g] - 2 + (128 - i) * 0.02f;
    if (!g_world && !pc[i].flame && !sword[i]) {
      int air = pc[i].who >= kOwner_Sprite && pc[i].who < kOwner_Ancilla ? own->at[pc[i].who].z : (uint8)link_z_coord;
      if (air <= 8 || air >= 0xf0)
        HideByRailing(g_atlas_px + ((i >> 4) * 16 * kAtlasW + (i & 15) * 16) * 4, pc[i].size, pc[i].x, h1, z, stretch, foot[g]);
    }
    float x0 = pc[i].x + shift[g], k = 1;
    if (!pc[i].flame && h0 < base[g] - (s > 8 ? 6 : 0.5f)) {  // the big ones often end in empty rows
      // a blade that points at the viewer would sink into the floor: bring it
      // towards the eye until it is above, which looks the same from there
      float eye[3];
      CameraEye(eye);
      k = (eye[1] - base[g]) / (eye[1] - h0);
      x0 = eye[0] + (x0 - eye[0]) * k, z = eye[2] + (z - eye[2]) * k;
      h0 = base[g], h1 = eye[1] + (h1 - eye[1]) * k;
    }
    if (h0 >= limit[g]) continue;
    float v1 = v + s;
    if (h1 > limit[g]) v += (h1 - limit[g]) / (h1 - h0) * s, h1 = limit[g];
    float shade = pc[i].flame ? 1.5f : 1.0f;
    int first = g_nvtx;
    if (sword[i] && n < 128) {
      for (int t = 0; t < (int)(s * s); t++) {
        int px = t % (int)s, py = t / (int)s;
        if (!g_atlas_px[(((i >> 4) * 16 + py) * kAtlasW + (i & 15) * 16 + px) * 4 + 3]) continue;
        float x = x0 + (px + 0.5f) * k, h = h1 - (py + 0.5f) * stretch * k;
        blade[0] += 1, blade[1] += x, blade[2] += h, blade[3] += x * x, blade[4] += h * h, blade[5] += x * h;
      }
      sword_z = z;
      if (g_num_blade < countof(g_blade)) {
        g_blade[g_num_blade].x = x0, g_blade[g_num_blade].h = h1, g_blade[g_num_blade].z = z;
        g_blade[g_num_blade].size = s * k, g_blade[g_num_blade++].cell = i;
      }
      shade += 0.8f * g_charge + 0.5f * g_charge_full;
      if (num_blade_vtx < countof(g_blade)) blade_vtx[num_blade_vtx][0] = g_nvtx, blade_vtx[num_blade_vtx++][1] = g_nvtx + 6;
    }
    if (round[g]) {
      float eye[3];
      CameraEye(eye);
      float far = (eye[1] - base[g]) * sinf(kPitch) + (eye[2] - z) * cosf(kPitch);
      float k1 = 1 - (h1 - base[g]) * sinf(kPitch) / far, k0 = 1 - (h0 - base[g]) * sinf(kPitch) / far, x1 = x0 + s;
#define AT(x, k) (eye[0] + ((x) - eye[0]) * (k))
      Quad((float[4][3]){ {AT(x0, k1), h1, z}, {AT(x1, k1), h1, z}, {AT(x1, k0), h0, z}, {AT(x0, k0), h0, z} },
           (float[4][2]){ {u, v}, {u + s, v}, {u + s, v1}, {u, v1} }, (float[4]){ shade, shade, shade, shade });
#undef AT
      if (king > z && IsKing(pc[i].who, true))
        for (int j = first; j < g_nvtx; j++) BringNearer(&g_vtx[j], (king + 1 - z) * 1.3f / cosf(kPitch));
      continue;
    }
    FrontQuad(x0, x0 + s * k, z, h0, h1, u, u + s, v, v1, shade, shade);
  }
  if (blade[0] > 3) {
    // the line through the blade, from Link outwards
    double n = blade[0], x = blade[1] / n, h = blade[2] / n;
    double xx = blade[3] / n - x * x, hh = blade[4] / n - h * h, xh = blade[5] / n - x * h;
    double a = 0.5 * atan2(2 * xh, xx - hh), d = sqrt((xx - hh) * (xx - hh) * 0.25 + xh * xh);
    float dx = cos(a), dh = sin(a);
    if (dx * (x - g_link_at[0]) + dh * (h - g_link_at[1]) < 0) dx = -dx, dh = -dh;
    g_sword[0] = x, g_sword[1] = h, g_sword[2] = sword_z;
    g_sword[3] = 1.75 * sqrt((xx + hh) * 0.5 + d), g_sword[4] = 1.75 * sqrt(fmax((xx + hh) * 0.5 - d, 0));
    g_sword[5] = dx, g_sword[6] = dh;
    // nothing but walls comes before it; held up, it is behind him anyway
    g_sword_way = dh > 0.5f ? 0 : fminf(FreeWay(x, h, sword_z), FreeWay(x + dx * 8, h + dh * 8, sword_z));
    for (int i = 0; i < num_blade_vtx; i++)
      for (int j = blade_vtx[i][0]; j < blade_vtx[i][1]; j++) BringNearer(&g_vtx[j], g_sword_way);
  }
  g_sprite_end = g_nvtx;

  // Seen from the side a card is a line. For the lights every figure gets a
  // second one across, so that it casts a shadow to all sides.
  for (int i = 0; i < 128; i++) {
    if (!pc[i].size || pc[i].shadow || pc[i].flame || lying[pc[i].group] >= 0 || flat[pc[i].group]) continue;
    int g = pc[i].group;
    float u = (i & 15) * 16, v = (i >> 4) * 16, s = pc[i].size;
    float h1 = base[g] + (foot[g] - pc[i].y) * stretch, h0 = h1 - s * stretch;
    if (h1 > limit[g]) continue;
    float cx = (left[g] + right[g]) * 0.5f + shift[g], z = line[g] - 2 + (pc[i].x - cx) * 0.7f;
    Quad((float[4][3]){ {cx, h1, z}, {cx, h1, z + s * 0.7f}, {cx, h0, z + s * 0.7f}, {cx, h0, z} },
         (float[4][2]){ {u, v}, {u + s, v}, {u + s, v + s}, {u, v + s} }, (float[4]){ 1, 1, 1, 1 });
  }
  if (g_world) DrawStill(true);
  g_caster_end = g_nvtx;
}

// Mist lies in every cave, and in the rooms of the dungeons that have no light of
// their own; it thins out when their torches are lit. In a palace it is only a
// trace, and in the desert it is dust. None in the houses or in the halls of the castle.
static float g_mist;
static bool g_mist_cave;

static bool InCave(void) {
  return cur_palace_index_x2 == 0xff && (main_tile_theme_index == 6 || main_tile_theme_index == 20);
}

static void UpdateMist(bool restart) {
  float want = 0;
  g_mist_cave = InCave();
  if (g_mist_cave) want = 0.80f;
  else if (dung_want_lights_out) want = 1.0f;
  else if (cur_palace_index_x2 == 6) want = 0.32f * (1 - fminf(SpotsLit(), 1));
  else if (cur_palace_index_x2 != 0xff && (int8)dung_cur_floor < 0) want = 0.85f * (1 - fminf(SpotsLit(), 1));
  else if (cur_palace_index_x2 != 0xff && cur_palace_index_x2 > 2) want = 0.45f * (1 - fminf(SpotsLit(), 1));
  g_mist += (want - g_mist) * (restart ? 1 : 0.03f);
  if (g_mist < 0.004f) g_mist = 0;
}

// The sword gathers light while it is held out, and shines when it is ready. Called before BuildSprites.
static void UpdateCharge(bool restart) {
  int n = link_spin_attack_step_counter;
  bool holds = button_b_frames >= 9 && n > 6;  // the counter alone stays behind after letting go
  float want = holds ? fminf((n - 6) / 42.0f, 1) : 0;
  g_charge += (want - g_charge) * (holds ? 0.3f : 0.12f);
  g_charge_full += ((holds && n >= 48) - g_charge_full) * (holds ? 0.09f : 0.14f);
  if (restart || (g_spin >= 0 && ++g_spin > 40)) g_spin = -1;
  if (g_spin < 0 && g_charge_full > 0.05f && link_player_handler_state == kPlayerState_SpinAttacking) g_spin = 0;
  // let go, the veil lifts in steps
  static int wait;
  static float step;
  if (holds && n >= 48) {
    g_veil += (1 - g_veil) * 0.05f, step = 1, wait = 0;
  } else {
    if (g_veil < step - 0.25f) step = ceilf(g_veil * 4) / 4;
    if (step > 0 && --wait < 0) step = fmaxf(step - 0.25f, 0), wait = 10;
    g_veil += (fminf(step, g_veil) - g_veil) * 0.5f;
  }
  if (restart || (g_veil < 0.004f && !(holds && n >= 48))) g_veil = step = 0;
  if (restart || g_charge < 0.01f) g_charge = want * 0.3f;
  if (restart || g_charge_full < 0.004f) g_charge_full = holds && n >= 48 && !restart ? 0.02f : 0;
}

static void ChargeColor(float c[3]) {
  static const float kFirst[3] = { 0.30f, 0.56f, 1.20f }, kReady[3] = { 0.36f, 0.76f, 1.70f };
  for (int i = 0; i < 3; i++)
    c[i] = kFirst[i] + (kReady[i] - kFirst[i]) * g_charge_full;
}

static void ChargeGlow(float x, float h, float z, float w, float t, float power) {
  FrontQuad(x - w, x + w, z, h - t, h + t, -1, 1, -1, 1, -30 - power, -30 - power);
}

static void BuildCharge(void) {
  float x = g_sword[0], h = g_sword[1];
  int first = g_nvtx;
  if (g_charge >= 0.03f && g_sword[3] > 0) {
    // the light follows the outline of the blade: its pieces once more, with room
    // around them, and the shader spreads what is in them
    bool behind = g_sword[6] > 0.5f;  // held up, it is on the other side of him
    ChargeGlow(x, h, g_sword[2] + (behind ? 0.004f : 2.5f), g_sword[3] + 15, g_sword[3] + 15, (0.16f + 0.12f * g_charge_full) * g_charge);
    float up = 1.0f / cosf(kPitch), e = 7;
    for (int i = 0; i < g_num_blade; i++) {
      float u = (g_blade[i].cell & 15) * 16, v = (g_blade[i].cell >> 4) * 16, n = g_blade[i].size;
      float bx = g_blade[i].x, bh = g_blade[i].h, p = -100 - g_blade[i].cell * 2 - fminf(fmaxf(g_charge, 0.05f), 1);
      FrontQuad(bx - e, bx + n + e, behind ? g_blade[i].z + 0.006f : g_sword[2] + 3 + i * 0.02f, bh - (n + e) * up, bh + e * up, u - e, u + n + e, v - e, v + n + e, p, p);
    }
  }
  for (int i = first; i < g_nvtx; i++) BringNearer(&g_vtx[i], g_sword_way);
  enum { kSteps = 40, kSpinFrames = 26 };
  if (g_spin < 0 || g_spin >= kSpinFrames) return;
  // the light that the spin throws around him
  float p = (g_spin + 1) / (float)kSpinFrames, r = 20 + 30 * sqrtf(p), power = fminf((1 - p) * 2.2f, 1);
  float head = (link_direction_facing >> 1 & 3) * 1.5708f + fminf(p * 1.7f, 1) * 7.6f, y = g_link_at[1] - 9;
  for (int i = 0; i < kSteps; i++) {
    float a0 = head - i * 0.14f, a1 = a0 - 0.14f, t0 = i / (float)kSteps, t1 = (i + 1) / (float)kSteps, s = -70 - 1.5f * power;
    float c0 = cosf(a0), s0 = sinf(a0), c1 = cosf(a1), s1 = sinf(a1), q = r * 0.55f;
    // not beyond the walls
    if (!g_world && (!IsOpen((int)(g_link_at[0] + c0 * r) >> 3, (int)(g_link_at[2] + s0 * r + 6) >> 3) ||
                     !IsOpen((int)(g_link_at[0] + c1 * r) >> 3, (int)(g_link_at[2] + s1 * r + 6) >> 3))) continue;
    Quad((float[4][3]){ {g_link_at[0] + c0 * q, y + 4, g_link_at[2] + s0 * q}, {g_link_at[0] + c0 * r, y, g_link_at[2] + s0 * r},
                        {g_link_at[0] + c1 * r, y, g_link_at[2] + s1 * r}, {g_link_at[0] + c1 * q, y + 4, g_link_at[2] + s1 * q} },
         (float[4][2]){ {t0, 0}, {t0, 1}, {t1, 1}, {t1, 0} }, (float[4]){ s, s, s, s });
    // before everything but walls, and yet behind him where it goes around his back
    float w0 = FreeWay(g_link_at[0] + c0 * r, y, g_link_at[2] + s0 * r), w1 = FreeWay(g_link_at[0] + c1 * r, y, g_link_at[2] + s1 * r);
    if (s0 < 0) w0 = fminf(w0, fmaxf((-s0 * q - 3) / cosf(kPitch), 0));
    if (s1 < 0) w1 = fminf(w1, fmaxf((-s1 * q - 3) / cosf(kPitch), 0));
    for (int j = g_nvtx - 6; j < g_nvtx; j++) BringNearer(&g_vtx[j], fabsf(g_vtx[j].u - t0) < 1e-5f ? w0 : w1);
  }
}

// Light hanging in the air: the beam of the window and the glow of the fire.
static void BuildGlows(void) {
  if (g_sun_power > 0) {
    enum { kSlices = 7 };
    float y0 = g_window[0], y1 = g_window[1];
    float t0 = y0 / -kSunDir[1], t1 = y1 / -kSunDir[1], x = g_window_x;
    for (int i = 0; i < kSlices; i++) {
      float z = g_window[2] + (g_window[3] - g_window[2]) * (i + 0.5f) / kSlices;
      Quad((float[4][3]){ {x, y1, z}, {x + t1 * kSunDir[0], 0, z + t1 * kSunDir[2]},
                          {x + t0 * kSunDir[0], 0, z + t0 * kSunDir[2]}, {x, y0, z} },
           (float[4][2]){ {0, -1}, {1, -1}, {1, 1}, {0, 1} },
           (float[4]){ 0.075f, 0.075f, 0.075f, 0.075f });
    }
  }
  if (g_fire_power > 0) {
    // negative shade: round and colored like the fire
    float x = g_fire_pos[0], z = g_fire_pos[2] - 8;
    FrontQuad(x - 15, x + 15, z, 0, 26, -1, 1, -1, 1, -0.55f, -0.55f);
    FrontQuad(x - 46, x + 46, z + 1, -14, 62, -1, 1, -1, 1, -0.16f, -0.16f);
  }
  for (int i = 0; i < g_num_spots; i++)
    if (g_spot[i][3] > 0) {
      float glow = -20 - 0.25f * fminf(g_spot[i][3], 1);
      FrontQuad(g_spot[i][0] - 26, g_spot[i][0] + 26, g_spot[i][2] + 8, g_spot[i][1] - 26, g_spot[i][1] + 26,
                -1, 1, -1, 1, glow, glow);
    }
  if (g_lamp_power > 0) {
    // below -10: the same in the color of the lamp
    float x = g_lamp_pos[0], h = g_lamp_pos[1], z = g_lamp_pos[2] + 3;
    FrontQuad(x - 30, x + 30, z, h - 30, h + 30, -1, 1, -1, 1, -10.3f, -10.3f);
  }
}

// ---------------------------------------------------------------- capture

// Text boxes, menus and the hud live on bg3. Draw that layer alone over a key
// color and keep whatever isn't the key.
static void CaptureOverlay(int width, int height, uint32 render_flags) {
  Ppu *ppu = g_zenv.ppu;
  uint8 enabled0 = ppu->screenEnabled[0], enabled1 = ppu->screenEnabled[1];
  uint8 math = ppu->mathEnabled, clip = ppu->clipMode, brightness = ppu->brightness;
  uint16 backdrop = ppu->cgram[0];
  ppu->screenEnabled[0] = enabled0 & 4;
  ppu->screenEnabled[1] = 0;
  ppu->mathEnabled = 0;
  ppu->clipMode = 0;
  ppu->cgram[0] = 0x7c1f;
  ZeldaDrawPpuFrame((uint8 *)g_ppu_px, width * 4, render_flags);
  uint32 key = ppu->brightnessMult[31] << 16 | ppu->brightnessMult[0] << 8 | ppu->brightnessMult[31];
  int x0 = ppu->extraLeftRight - ppu->extraLeftCur;
  int x1 = ppu->extraLeftRight + 256 + ppu->extraRightCur;
  int y1 = 224 + ppu->extraBottomCur;
  ppu->screenEnabled[0] = enabled0;
  ppu->screenEnabled[1] = enabled1;
  ppu->mathEnabled = math;
  ppu->clipMode = clip;
  ppu->brightness = brightness;
  ppu->cgram[0] = backdrop;

  uint8 *d = g_overlay_px;
  for (int y = 0; y < height; y++) {
    for (int x = 0; x < width; x++, d += 4) {
      uint32 c = g_ppu_px[y * width + x] & 0xffffff;
      if (c == key || x < x0 || x >= x1 || y >= y1) {
        d[0] = d[1] = d[2] = d[3] = 0;
      } else {
        d[0] = c >> 16, d[1] = c >> 8, d[2] = c, d[3] = 255;
      }
    }
  }
  g_overlay_w = width, g_overlay_h = height;
}

// Where the main layer has a hole, the sunken floor of the layer below shows:
// take the tile from there and the room becomes a single one with a ledge.
// Returns whether anything is different from the last time.
static bool MergeLayers(void) {
  int org = g_org_z * 64 + g_org_x;
  const uint16 *top = dung_bg2 + org, *low = dung_bg1 + org;
  const uint8 *top_attr = dung_bg2_attr_table + org, *low_attr = dung_bg1_attr_table + org;
  bool layered = false, changed = false;
  for (int z = 0; z < g_th; z++)
    for (int x = 0; x < g_tw; x++)
      layered |= top_attr[z * 64 + x] == 0x1c;
  uint16 fill[4] = { top[0] & 0x3ff, top[1] & 0x3ff, top[64] & 0x3ff, top[65] & 0x3ff };
  for (int z = 0; z < g_th; z++) {
    for (int x = 0; x < g_tw; x++) {
      int i = z * 64 + x, t = top[i] & 0x3ff;
      bool lower = false;
      if (layered) {
        lower = top_attr[i] == 0x1c || (top_attr[i] != 0x20 && IsBlankTile(top[i]));
        // the way out of the sunken floor passes below the wall
        if (!lower && t != fill[0] && t != fill[1] && t != fill[2] && t != fill[3] && (top_attr[i] == 1 || top_attr[i] == 4))
          for (int k = IntMax(x - 1, 0); k <= IntMin(x + 1, g_tw - 1); k++)
            lower |= (low_attr[z * 64 + k] & 0xfe) == 0x8e;
      }
      uint16 tile = lower ? low[i] : top[i];
      uint8 attr = lower ? low_attr[i] : top_attr[i];
      changed |= g_map[z][x] != tile || g_attr[z][x] != attr || g_lower[z][x] != lower;
      g_map[z][x] = tile, g_attr[z][x] = attr, g_lower[z][x] = lower;
    }
  }
  Bar bars[countof(g_bars)];
  int n = 0, x0 = 0, x1 = g_tw, z0 = 0, z1 = HasBars() ? g_th : 0, shift = g_slide.shift;
  bool slides = g_slide.side != 0;
  FindSlide();
  changed |= slides != (g_slide.side != 0) || (slides && shift != g_slide.shift);
  if (g_slide.side) {
    x0 = g_slide.edge - (g_slide.side > 0 ? 3 : 0), x1 = x0 + 3;
    z0 = g_slide.z0, z1 = IntMin(z1, g_slide.z1);
  }
  for (int z = z0; z < z1; z++)
    for (int x = x0; x < x1; x++)
      if (low_attr[z * 64 + x] != 0x1c && !IsBlankTile(low[z * 64 + x]) && n < g_tw * kBarRows)
        bars[n++] = (Bar){ x, z, low[z * 64 + x] };
  changed |= n != g_num_bars || memcmp(bars, g_bars, n * sizeof(Bar)) != 0;
  memcpy(g_bars, bars, n * sizeof(Bar));
  g_num_bars = n;
  return changed;
}

// The landscape behind the title is as wide as the screen of the console, with black
// around it. Where there is more room it grows until it fills the picture; what is
// in front of it stays as it is.
enum { kSceneY = 31, kSceneW = 256, kSceneH = 144, kTitleMaxW = 448, kTitleMaxH = 240 };

bool Room3D_HasTitleScene(int width, int height) {
  const Ppu *ppu = g_zenv.ppu;
  return main_module_index == 0 && submodule_index == 7 && ppu->mode == 1 &&
         ((ppu->screenEnabled[0] | ppu->screenEnabled[1]) & 2) && width > kSceneW && width <= kTitleMaxW && height <= kTitleMaxH;
}

void Room3D_DrawTitle(uint8 *pixels, int pitch, int width, int height, int scale, uint32 render_flags) {
  static uint32 front[kTitleMaxW * kTitleMaxH], back[kTitleMaxW * kTitleMaxH], scene[kSceneW * kSceneH];
  static uint32 big[kTitleMaxW * kTitleMaxH * 4];
  static int big_w, big_h;
  Ppu *ppu = g_zenv.ppu;
  uint8 enabled0 = ppu->screenEnabled[0], enabled1 = ppu->screenEnabled[1], math = ppu->mathEnabled;
  uint16 backdrop = ppu->cgram[0];
  ppu->screenEnabled[0] = enabled0 & 2;
  ZeldaDrawPpuFrame((uint8 *)back, width * 4, render_flags);
  ppu->screenEnabled[0] = enabled0 & ~2;
  ppu->screenEnabled[1] = 0;
  ppu->mathEnabled = 0;
  ppu->cgram[0] = 0x7c1f;
  ZeldaDrawPpuFrame((uint8 *)front, width * 4, render_flags);
  uint32 key = ppu->brightnessMult[31] << 16 | ppu->brightnessMult[0] << 8 | ppu->brightnessMult[31];
  bool black = ppu->brightness == 0;
  ppu->screenEnabled[0] = enabled0;
  ppu->screenEnabled[1] = enabled1;
  ppu->mathEnabled = math;
  ppu->cgram[0] = backdrop;

  int w = width * scale, h = height * scale;
  bool changed = big_w != w || big_h != h;
  big_w = w, big_h = h;
  for (int y = 0; y < kSceneH; y++) {
    const uint32 *s = back + (kSceneY + y) * width + (width - kSceneW) / 2;
    changed |= memcmp(scene + y * kSceneW, s, kSceneW * 4) != 0;
    memcpy(scene + y * kSceneW, s, kSceneW * 4);
  }
  if (changed) {
    // blend only across the seam between two pixels: crisp, and all of one size
    float k = fmaxf((float)w / kSceneW, (float)h / kSceneH);
    static short at[kTitleMaxW * 2];
    static uint16 part[kTitleMaxW * 2];
    for (int pass = 0; pass < 2; pass++) {
      // pass 0: where each column comes from; then the rows, one by one
      int n = pass ? h : w, size = pass ? kSceneH : kSceneW;
      for (int i = 0; i < n; i++) {
        float p = fminf(fmaxf((i + 0.5f - n * 0.5f) / k + size * 0.5f - 0.5f, 0), size - 1.001f);
        int j = (int)p, f = 256 * fminf(fmaxf((p - j - 0.5f) * k + 0.5f, 0), 1);
        if (!pass) {
          at[i] = j, part[i] = f;
          continue;
        }
        const uint32 *a = scene + j * kSceneW, *b = a + kSceneW;
        uint32 *d = big + i * w;
        for (int x = 0; x < w; x++) {
          int q = at[x], g = part[x];
          uint32 c = 0;
          for (int t = 0; t < 24; t += 8) {
            int u = (a[q] >> t & 255) * (256 - g) + (a[q + 1] >> t & 255) * g;
            int v = (b[q] >> t & 255) * (256 - g) + (b[q + 1] >> t & 255) * g;
            c |= (uint32)((u * (256 - f) + v * f) >> 16) << t;
          }
          d[x] = c;
        }
      }
    }
  }
  for (int y = 0; y < h; y++) {
    uint32 *d = (uint32 *)(pixels + y * pitch);
    const uint32 *s = front + (y / scale) * width;
    memcpy(d, big + y * w, w * 4);
    for (int x = 0; x < width && !black; x++) {
      uint32 c = s[x] & 0xffffff;
      if (c != key)
        for (int i = 0; i < scale; i++) d[x * scale + i] = c;
    }
  }
}

enum { kGlowW = 128, kGlowH = 64 };  // in blocks of 4x4 pixels

// One pass of a running average along a row or column, twice for a soft falloff.
static void GlowBlur(float *p, int n, int step, int radius) {
  float t[kGlowW];
  for (int pass = 0; pass < 2; pass++) {
    float sum = 0;
    for (int i = 0; i < n; i++) t[i] = p[i * step];
    for (int i = -radius; i < n; i++) {
      if (i + radius < n) sum += t[i + radius];
      if (i - radius - 1 >= 0) sum -= t[i - radius - 1];
      if (i >= 0) p[i * step] = sum / (2 * radius + 1);
    }
  }
}

void Room3D_TitleGlow(uint8 *pixels, int pitch, int width, int height, int scale) {
  static float near[kGlowH][kGlowW], far[kGlowH][kGlowW];
  static uint32 ticks;
  if (!Room3D_IsOn() || main_module_index != 0 || width > kGlowW * 4 || height > kGlowH * 4)
    return;
  int gw = (width + 3) / 4, gh = (height + 3) / 4;
  bool any = false;
  memset(near, 0, sizeof(near));
  for (int y = 0; y < height; y++) {
    const uint8 *s = pixels + y * scale * pitch;
    for (int x = 0; x < width; x++, s += 4 * scale) {
      int b = s[0], g = s[1], r = s[2];
      if (r > 60 && g * 10 > r * 6 && g <= r && b * 2 < r)
        near[y / 4][x / 4] += r * (1.0f / (255 * 16)), any = true;
    }
  }
  ticks++;
  if (!any)
    return;
  memcpy(far, near, sizeof(far));
  for (int y = 0; y < gh; y++) GlowBlur(near[y], gw, 1, 2), GlowBlur(far[y], gw, 1, 8);
  for (int x = 0; x < gw; x++) GlowBlur(&near[0][x], gh, kGlowW, 2), GlowBlur(&far[0][x], gh, kGlowW, 8);
  float pulse = 1.0f + 0.18f * sinf(ticks * 0.045f);
  for (int y = 0; y < height * scale; y++) {
    uint8 *d = pixels + y * pitch;
    float v = fminf(fmaxf((y + 0.5f) / (4 * scale) - 0.5f, 0), gh - 1.001f);
    int j = (int)v;
    for (int x = 0; x < width * scale; x++, d += 4) {
      float u = fminf(fmaxf((x + 0.5f) / (4 * scale) - 0.5f, 0), gw - 1.001f);
      int i = (int)u;
      float a = u - i, c = v - j;
      float w00 = (1 - a) * (1 - c), w10 = a * (1 - c), w01 = (1 - a) * c, w11 = a * c;
      float n = near[j][i] * w00 + near[j][i + 1] * w10 + near[j + 1][i] * w01 + near[j + 1][i + 1] * w11;
      float f = far[j][i] * w00 + far[j][i + 1] * w10 + far[j + 1][i] * w01 + far[j + 1][i + 1] * w11;
      float k = (n * 0.45f + f * 1.1f) * pulse;
      if (k < 0.004f) continue;
      // as light: what is already bright gains less
      static const float kGold[3] = { 0.22f, 0.70f, 1.0f };
      for (int q = 0; q < 3; q++)
        d[q] = 255 - (int)((255 - d[q]) * (1 - fminf(k * kGold[q], 0.9f)));
    }
  }
}

#include "room3d_world.inc"

bool Room3D_IsScrollWait(void) {
  if (g_active && g_world) World_FollowFigures();
  return g_active && g_world && !player_is_indoors && main_module_index == 9 && submodule_index >= 1 && submodule_index <= 7;
}

// How far the colors of the room have faded out, 0 when it is black.
static float PaletteLevel(void) {
  int now = 0, full = 0;
  for (int i = 0x20; i < 0x80; i++) {
    uint16 a = main_palette_buffer[i], b = aux_palette_buffer[i];
    now += (a & 31) + (a >> 5 & 31) + (a >> 10 & 31), full += (b & 31) + (b >> 5 & 31) + (b >> 10 & 31);
  }
  return full > 0 ? fminf((float)now / full, 1) : 1;
}

void Room3D_Capture(int width, int height, uint32 render_flags) {
  bool was_active = g_active;
  bool was_world = g_world && was_active;
  g_active = g_world = false;
  UpdateEnd(!was_active);
  // it fades out here and is back at once in red; the light sees to that
  if (HasFallen() && submodule_index == 3 && was_active && Room3D_IsLit()) g_zenv.ppu->brightness = 15;
  if (width <= kOverlayMaxW && height <= kOverlayMaxH && ShouldDrawWorld()) {
    g_world = true;
    kPitch = 0.80f;
    CaptureWorld(width, height, render_flags, was_world);
    return;
  }
  was_active &= !was_world;
  kPitch = 0.86f;
  if (!ShouldDraw() || width > kOverlayMaxW || height > kOverlayMaxH || ((IsVictory() || IsDying()) && !was_active))
    return;

  // The game scrolls to the room next door, which means nothing here. Show the
  // old room fading out until it has arrived.
  if (main_module_index == 7 && (submodule_index == 1 || submodule_index == 2)) {
    if (was_active) {
      g_fade = fmaxf(g_fade - 0.1f, 0);
      CaptureOverlay(width, height, render_flags);
      g_active = true;
    }
    return;
  }
  g_fade = was_active ? fminf(g_fade + 0.08f, 1) : 1;

  // the part of the room that the camera of the game can reach from here
  int tw = quadrant_fullsize_x == 2 ? 64 : 32, th = quadrant_fullsize_y == 2 ? 64 : 32;
  int org_x = tw == 64 ? 0 : (link_x_coord >> 8 & 1) * 32, org_z = th == 64 ? 0 : (link_y_coord >> 8 & 1) * 32;
  static int last_room = -1;
  int room = IsVictory() ? last_room : dungeon_room_index;
  // On a staircase the number is already that of the next room, while this one is still
  // seen as it fades out: that goes on until there are other tiles.
  static uint32 last_sum;
  uint32 sum = 0;
  for (int i = 0; i < 0x1000; i++) sum = sum * 31 + (dung_bg2[i] & ~0x2000);  // the door gets in front of Link
  if (main_module_index == 7 && submodule_index && was_active && room != last_room && sum == last_sum)
    room = last_room, tw = g_tw, th = g_th, org_x = g_org_x, org_z = g_org_z;
  last_sum = sum;
  static bool usable;
  bool moved = !was_active || room != last_room || tw != g_tw || th != g_th ||
               org_x != g_org_x || org_z != g_org_z;
  bool changed = moved;
  // On the way in the tiles of the room come before their pixels and colors, which
  // the shape also depends on: build it again when it shows up and when all is there.
  static uint8 ready;
  if (moved) ready = 0;
  uint8 now = ready | (g_zenv.ppu->brightness != 0) | (main_module_index == 7 && submodule_index == 0) << 1;
  changed |= now != ready;
  ready = now;
  // What can be walked on comes row by row in the next frames, and the shape depends on
  // it: until then what it is going to be is used.
  static bool arriving;
  if (room != last_room) arriving = was_active;
  arriving &= main_module_index == 7 && submodule_index && overworld_map_state != 5;
  if (room != last_room) {
    last_room = room;
    TraceRoom(last_room);
  }
  g_tw = tw, g_th = th, g_org_x = org_x, g_org_z = org_z;
  static uint8 attrs[0x2000];
  if (arriving) memcpy(attrs, dung_bg2_attr_table, 0x2000), memcpy(dung_bg2_attr_table, g_early_attr, 0x2000);
  changed |= MergeLayers();
  if (changed)
    usable = SortCells();
  if (!usable) {
    if (arriving) memcpy(dung_bg2_attr_table, attrs, 0x2000);
    return;
  }
  uint8 pal[256][3];
  BuildPalette(pal);
  if (!HasFallen()) {
    BuildRoomTexture(pal);
    BuildBarTexture(pal);
    BuildPotTexture();
  }
  // surroundings: the filler around the room, darkened
  for (int i = 0; i < 3; i++)
    g_clear[i] = g_room_px[i] / 255.0f * (dung_want_lights_out ? 0.04f : g_open_sky ? 0.7f : HasBlocks() ? 0.11f : 0.35f);
  if (g_open_sky) {  // it is also seen through the walls
    uint8 sky[3] = { g_room_px[0], g_room_px[1], g_room_px[2] };
    for (int i = 0; i < g_tw * g_th * 64; i++)
      if (!memcmp(&g_room_px[i * 4], sky, 3)) g_room_px[i * 4 + 3] = 0;
  }

  if (FollowPegs(moved) || changed) {
    g_nvtx = 0;
    BuildRoom();
    g_room_end = g_nvtx;
  }
  if (arriving) memcpy(dung_bg2_attr_table, attrs, 0x2000);
  g_nvtx = g_room_end;
  FollowTorches(moved);
  UpdateCharge(moved);
  KeepFallen(true);
  BuildSprites(pal, UpdateLamp(moved));
  KeepFallen(false);
  BuildGlows();
  BuildCharge();

  const Ppu *ppu = g_zenv.ppu;
  int fixed = IntMax(IntMax(ppu->fixedColorR, ppu->fixedColorG), ppu->fixedColorB);
  if (!HasFallen()) g_dark = dung_want_lights_out ? fixed / 31.0f : 0;
  g_glow_level = ppu->brightness / 15.0f * (dung_want_lights_out ? 1.0f : (ppu->mathEnabled & 2) ? 1.0f - fixed / 31.0f : 1.0f);
  if (main_module_index == 7 && submodule_index == 24)  // the room fades by its colors, before the maiden speaks
    g_glow_level *= subsubmodule_index ? 0 : 1 - IntMin(palette_filter_countdown, 32) / 32.0f;
  else if (main_module_index == 7 && submodule_index)
    g_glow_level *= PaletteLevel();  // and on staircases
  g_ticks++;
  UpdateMist(moved);
  CaptureOverlay(width, height, render_flags);

  float x = LinkX(), z = LinkZ();
  float tx = tw == 32 ? 128 + (x + 8 - 128) * 0.22f : fminf(fmaxf(x + 8, 150), tw * 8 - 150);
  float tz = th == 32 ? 146 + (z + 24 - 152) * 0.22f : fminf(fmaxf(z + 14, 122), th * 8 - 112);
  float k = moved ? 1.0f : g_end > 0 ? 0.045f : 0.12f;
  if (HasFallen() && submodule_index < 13) tx = x + 8, tz = z + 24 - kEndAhead;  // he lies below the letters
  g_cam_x += (tx - g_cam_x) * k;
  g_cam_y += (FloorBelow(x + 8, z + 20) - g_cam_y) * k;
  g_cam_z += (tz - g_cam_z) * k;
  g_focus_z += (z + 20 - g_focus_z) * k;
  g_active = true;
}

// ---------------------------------------------------------------- gl

static GLuint g_prog, g_depth_prog, g_blur_prog, g_post_prog, g_mist_prog;
static GLuint g_vao, g_vbo, g_tex[3];
static GLuint g_shadow_tex[3], g_shadow_fbo[3];      // fire, window, lamp
static GLuint g_scene_tex, g_scene_depth, g_scene_fbo;
static GLuint g_blur_tex[4], g_blur_fbo[4];          // half size x2, quarter size x2
static GLuint g_mist_tex, g_mist_fbo;                // a third of the size
static int g_target_w, g_target_h;

static GLuint Compile(GLenum type, bool es, const char *body) {
  const char *src[2] = {
    es ? "#version 300 es\nprecision highp float;\nprecision highp int;\nprecision highp sampler2DShadow;\n"
       : "#version 330 core\n", body };
  GLuint sh = glCreateShader(type);
  GLint ok;
  char log[512];
  glShaderSource(sh, 2, src, NULL);
  glCompileShader(sh);
  glGetShaderiv(sh, GL_COMPILE_STATUS, &ok);
  if (!ok) {
    glGetShaderInfoLog(sh, sizeof(log), NULL, log);
    SDL_Log("room3d shader: %s", log);
    glDeleteShader(sh);
    return 0;
  }
  return sh;
}

static GLuint Link(bool es, const char *vs_src, const char *fs_src) {
  GLuint vs = Compile(GL_VERTEX_SHADER, es, vs_src);
  GLuint fs = Compile(GL_FRAGMENT_SHADER, es, fs_src);
  if (!vs || !fs)
    return 0;
  GLuint prog = glCreateProgram();
  GLint ok;
  glAttachShader(prog, vs);
  glAttachShader(prog, fs);
  glLinkProgram(prog);
  glDeleteShader(vs);
  glDeleteShader(fs);
  glGetProgramiv(prog, GL_LINK_STATUS, &ok);
  if (!ok) {
    SDL_Log("room3d: link failed");
    glDeleteProgram(prog);
    return 0;
  }
  return prog;
}

static int Loc(GLuint prog, const char *name) { return glGetUniformLocation(prog, name); }

static void MakeTexture(GLuint *tex, int filter) {
  glGenTextures(1, tex);
  glBindTexture(GL_TEXTURE_2D, *tex);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, filter);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, filter);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
  glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
}

static bool InitShadowMaps(void) {
  bool ok = true;
  GLenum none = GL_NONE;
  for (int i = 0; i < 3; i++) {
    MakeTexture(&g_shadow_tex[i], GL_LINEAR);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_COMPARE_MODE, GL_COMPARE_REF_TO_TEXTURE);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_COMPARE_FUNC, GL_LEQUAL);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_DEPTH_COMPONENT24, kShadowRes, kShadowRes, 0,
                 GL_DEPTH_COMPONENT, GL_UNSIGNED_INT, NULL);
    glGenFramebuffers(1, &g_shadow_fbo[i]);
    glBindFramebuffer(GL_FRAMEBUFFER, g_shadow_fbo[i]);
    glFramebufferTexture2D(GL_FRAMEBUFFER, GL_DEPTH_ATTACHMENT, GL_TEXTURE_2D, g_shadow_tex[i], 0);
    glDrawBuffers(1, &none);
    glReadBuffer(GL_NONE);
    ok &= glCheckFramebufferStatus(GL_FRAMEBUFFER) == GL_FRAMEBUFFER_COMPLETE;
  }
  glBindFramebuffer(GL_FRAMEBUFFER, 0);
  return ok;
}

// The offscreen pictures follow the size of the window.
static bool ResizeTargets(int w, int h) {
  if (g_target_w == w && g_target_h == h)
    return true;
  if (!g_scene_fbo) {
    MakeTexture(&g_scene_tex, GL_LINEAR);
    MakeTexture(&g_scene_depth, GL_NEAREST);
    glGenFramebuffers(1, &g_scene_fbo);
    glGenFramebuffers(4, g_blur_fbo);
    glGenFramebuffers(1, &g_mist_fbo);
    MakeTexture(&g_mist_tex, GL_LINEAR);
    for (int i = 0; i < 4; i++)
      MakeTexture(&g_blur_tex[i], GL_LINEAR);
  }
  glBindTexture(GL_TEXTURE_2D, g_scene_tex);
  glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, w, h, 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
  glBindTexture(GL_TEXTURE_2D, g_scene_depth);
  glTexImage2D(GL_TEXTURE_2D, 0, GL_DEPTH_COMPONENT24, w, h, 0, GL_DEPTH_COMPONENT, GL_UNSIGNED_INT, NULL);
  glBindFramebuffer(GL_FRAMEBUFFER, g_scene_fbo);
  glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, g_scene_tex, 0);
  glFramebufferTexture2D(GL_FRAMEBUFFER, GL_DEPTH_ATTACHMENT, GL_TEXTURE_2D, g_scene_depth, 0);
  bool ok = glCheckFramebufferStatus(GL_FRAMEBUFFER) == GL_FRAMEBUFFER_COMPLETE;
  for (int i = 0; i < 4; i++) {
    int s = i < 2 ? 2 : 4;
    glBindTexture(GL_TEXTURE_2D, g_blur_tex[i]);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, IntMax(w / s, 1), IntMax(h / s, 1), 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
    glBindFramebuffer(GL_FRAMEBUFFER, g_blur_fbo[i]);
    glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, g_blur_tex[i], 0);
    ok &= glCheckFramebufferStatus(GL_FRAMEBUFFER) == GL_FRAMEBUFFER_COMPLETE;
  }
  glBindTexture(GL_TEXTURE_2D, g_mist_tex);
  glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, IntMax(w / 3, 1), IntMax(h / 3, 1), 0, GL_RGBA, GL_UNSIGNED_BYTE, NULL);
  glBindFramebuffer(GL_FRAMEBUFFER, g_mist_fbo);
  glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, g_mist_tex, 0);
  ok &= glCheckFramebufferStatus(GL_FRAMEBUFFER) == GL_FRAMEBUFFER_COMPLETE;
  glBindFramebuffer(GL_FRAMEBUFFER, 0);
  g_target_w = w, g_target_h = h;
  return ok;
}

void Room3D_InitGL(bool opengl_es) {
  static const char kVs[] = CODE(
    layout(location = 0) in vec3 aPos;
    layout(location = 1) in vec2 aUv;
    layout(location = 2) in float aShade;
    uniform mat4 mvp;
    out vec3 pos;
    out vec2 uv;
    out float shade;
    void main() {
      gl_Position = mvp * vec4(aPos, 1.0);
      pos = aPos;
      uv = aUv;
      shade = aShade;
    }
  );
  static const char kFs[] = CODE(
    in vec3 pos;
    in vec2 uv;
    in float shade;
    uniform sampler2D tex;
    uniform sampler2DShadow fireMap;
    uniform sampler2DShadow sunMap;
    uniform int mode;
    uniform vec2 size;
    uniform bool lit;
    uniform vec3 eye;
    uniform mat4 fireMat;
    uniform mat4 sunMat;
    uniform vec3 firePos;
    uniform vec3 fireColor;
    uniform vec3 sunDir;
    uniform vec3 sunColor;
    uniform vec4 window;
    uniform float windowX;
    uniform vec3 ambient;
    uniform sampler2DShadow lampMap;
    uniform vec3 lampPos;
    uniform vec3 lampColor;
    uniform vec4 lampView;
    uniform int spots;
    uniform vec4 spot[16];
    uniform vec3 spotColor[16];
    uniform float glow;
    uniform bool outdoor;
    uniform vec4 fallen;     // Link on the floor; how far the light is gone
    uniform vec3 fallenTint; // what is left of it
    uniform vec3 haze;
    uniform vec3 chargePos;
    uniform vec3 chargeColor;
    uniform vec2 chargeDir;  // along the blade, in its picture
    uniform vec4 fog;        // height it lies on, amount, time, thinner around this x
    uniform float fogClear;  // and this z
    uniform vec3 fogColor;
    uniform vec3 fogEnd;     // where the woods end; amount everywhere, with the rain
    uniform vec3 skyColor;   // of the clouds themselves
    uniform vec4 sky;        // how fair it is, strength of the rays, how far the clouds have drifted
    out vec4 color;

    float hash(vec2 p) {
      vec3 q = fract(vec3(p.xyx) * 0.1031);
      q += dot(q, q.yzx + 33.33);
      return fract((q.x + q.y) * q.z);
    }
    float noise(vec2 p) {
      vec2 i = floor(p);
      vec2 f = p - i;
      f = f * f * (3.0 - 2.0 * f);
      return mix(mix(hash(i), hash(i + vec2(1.0, 0.0)), f.x),
                 mix(hash(i + vec2(0.0, 1.0)), hash(i + vec2(1.0, 1.0)), f.x), f.y);
    }
    // Where the light that gets to a point comes through the clouds.
    vec2 through(vec3 p) {
      return p.xz - sunDir.xz * (p.y / sunDir.y) - sky.zw;
    }
    // How much of a cloud is there, 0 to 1.
    float cloud(vec2 q) {
      return smoothstep(0.48, 0.70, noise(q / 250.0) * 0.68 + noise(q / 92.0 + 5.0) * 0.32);
    }
    // Light seen in the air on the way to the eye, in shafts that come down steeper
    // than the shadows tell, to look like it. The gaps they fall through are long the
    // way the eye crosses them: that is what makes them shafts and not patches.
    float rays(vec3 p) {
      vec3 d = eye - p;
      float top = min((fog.x + 200.0 - p.y) / d.y, 0.8);
      if (top <= 0.0) return 0.0;
      float sum = 0.0;
      for (int k = 0; k < 3; k++) {
        float t = (float(k) + 0.5) / 3.0;
        vec3 a = p + d * (t * top);
        vec2 q = a.xz + vec2(0.625, 0.125) * a.y - sky.zw;
        vec2 s = vec2(dot(q, vec2(-0.843, 0.538)), dot(q, vec2(0.538, 0.843)));
        float n = noise(s / vec2(34.0, 230.0) + 31.0) * 0.66 + noise(s / vec2(12.0, 310.0) + 7.0) * 0.34;
        sum += smoothstep(0.44, 0.74, n) * (1.0 - 0.4 * t);
      }
      return sum / 3.0 * (1.0 - 0.8 * cloud(through(p + d * top * 0.5)));
    }
    // Wisps of cloud high above the ground, between it and the eye. They keep away
    // from Link, and those further up pass faster.
    float wisps(vec3 p) {
      float near = length((p.xz - vec2(fog.w, fogClear)) * vec2(0.75, 1.0));
      if (near < 70.0) return 0.0;
      vec3 d = eye - p;
      float open = 1.0;
      for (int k = 0; k < 2; k++) {
        float at = fog.x + 105.0 + 55.0 * float(k);
        vec2 q = p.xz + d.xz * max((at - p.y) / d.y, 0.0);
        vec2 s = (q - sky.zw * (1.6 + 0.7 * float(k))) / vec2(150.0, 105.0) + float(k) * 13.7;
        float n = noise(s) * 0.56 + noise(s * 2.3 + 3.0) * 0.28 + noise(s * 5.1 + 8.0) * 0.16;
        open *= 1.0 - 0.42 * smoothstep(0.50, 0.86, n);
      }
      return (1.0 - open) * smoothstep(70.0, 230.0, near);
    }
    // How much of the mist of the woods lies here.
    float woods(vec2 q) {
      return fog.y * smoothstep(fogEnd.x + 20.0, fogEnd.x - 110.0, q.x) * smoothstep(fogEnd.y + 20.0, fogEnd.y - 110.0, q.y);
    }
    // Sheets of mist one above the other. The way to the eye goes through those
    // that are higher than the point, so they slide over each other.
    float mist(vec3 p) {
      float open = 1.0;
      vec3 d = eye - p;
      for (int k = 0; k < 4; k++) {
        float at = fog.x + 5.0 + 15.0 * float(k);
        vec2 q = p.xz + d.xz * max((at - p.y) / d.y, 0.0);
        vec2 s = q / 95.0 + vec2(fog.z * (0.9 + 0.35 * float(k)), fog.z * 0.4 - float(k) * 7.3);
        float n = noise(s) * 0.62 + noise(s * 2.7 + 11.0) * 0.38;
        float a = smoothstep(0.22, 0.85, n) * smoothstep(-9.0, 9.0, at - p.y);
        a *= max(fogEnd.z, woods(q));
        open *= 1.0 - 0.36 * a;
      }
      float near = length(vec2(p.x - fog.w, p.z - fogClear));
      return (1.0 - open) * mix(0.55, 1.0, smoothstep(30.0, 150.0, near));
    }

    // share of the light that arrives, averaged over a disc
    float visible(sampler2DShadow map, mat4 m, vec3 p, float radius) {
      vec4 c = m * vec4(p, 1.0);
      if (c.w <= 0.0) return 1.0;
      vec3 s = c.xyz / c.w * 0.5 + 0.5;
      if (any(lessThan(s, vec3(0.0))) || any(greaterThan(s, vec3(1.0)))) return 1.0;
      float sum = 0.0;
      for (int i = 0; i < 20; i++) {
        float a = float(i) * 2.39996;
        float r = sqrt((float(i) + 0.5) / 20.0) * radius;
        sum += texture(map, vec3(s.xy + r * vec2(cos(a), sin(a)), s.z));
      }
      return sum / 20.0;
    }

    // the lamp shines to all sides: four views share its map, see DrawLampMap
    float lampVisible(vec3 p, float radius) {
      vec3 d = p - lampPos;
      vec2 cell;
      vec3 q;
      if (abs(d.x) > abs(d.z)) {
        cell = vec2(d.x > 0.0 ? 0.0 : 1.0, 0.0);
        q = vec3(d.x > 0.0 ? d.z : -d.z, d.y, abs(d.x));
      } else {
        cell = vec2(d.z > 0.0 ? 0.0 : 1.0, 1.0);
        q = vec3(d.z > 0.0 ? -d.x : d.x, d.y, abs(d.z));
      }
      vec2 s = q.xy * lampView.xy / max(q.z, 0.01);
      if (abs(s.y) > 0.98) return 1.0;
      float z = (lampView.z - lampView.w / max(q.z, 0.01)) * 0.5 + 0.5;
      float sum = 0.0;
      for (int i = 0; i < 20; i++) {
        float a = float(i) * 2.39996;
        float r = sqrt((float(i) + 0.5) / 20.0) * radius;
        vec2 t = clamp(s + r * vec2(cos(a), sin(a)), -0.99, 0.99);
        sum += texture(lampMap, vec3((cell + t * 0.5 + 0.5) * 0.5, z));
      }
      return sum / 20.0;
    }

    vec3 lighting(vec3 p, vec3 n, bool sprite) {
      vec3 sum = ambient;
      if (chargeColor.b > 0.0) {
        vec3 e = chargePos - p;
        float far = length(e);
        float f = sprite ? 0.45 : clamp(dot(n, e / max(far, 0.01)) * 0.6 + 0.4, 0.0, 1.0);
        sum += chargeColor * f / (1.0 + far * far / 700.0);
      }
      vec3 d = firePos - p;
      float len = length(d);
      vec3 l = d / len;
      // sprites are flat but stand for something round
      float facing = sprite ? 0.62 : clamp(dot(n, l) * 0.75 + 0.25, 0.0, 1.0);
      float fall = 1.0 / (1.0 + len * len / 7000.0);
      if (dot(fireColor, vec3(1.0)) > 0.0)
        sum += fireColor * facing * fall *
               visible(fireMap, fireMat, p + (sprite ? l * 11.0 : n * 1.2 + l * 0.6), 0.006 + 0.00011 * len);
      if (outdoor) {
        float f = sprite ? 0.6 : max(dot(n, -sunDir), 0.0);
        if (f > 0.0)
          sum += sunColor * f * visible(sunMap, sunMat, p + (sprite ? -sunDir * 9.0 : n * 1.6), 0.006);
        if (sky.x > 0.0) sum *= 1.0 - 0.30 * sky.x * cloud(through(p));
        return sum;
      }
      if (dot(sunColor, vec3(1.0)) > 0.0) {
        float t = (p.x - windowX) / sunDir.x;
        vec3 q = p - sunDir * t;
        float e = 1.5 + max(t, 0.0) * 0.045;
        float hole = smoothstep(window.x - e, window.x + e, q.y) * smoothstep(window.y + e, window.y - e, q.y)
                   * smoothstep(window.z - e, window.z + e, q.z) * smoothstep(window.w + e, window.w - e, q.z);
        // crossbars
        vec2 c = (window.xz + window.yw) * 0.5;
        hole *= 1.0 - 0.55 * smoothstep(1.2 + e, 0.0, min(abs(q.y - c.x), abs(q.z - c.y)));
        float f = sprite ? 0.7 : max(dot(n, -sunDir), 0.0) * 1.3;
        if (t > 0.0 && hole * f > 0.0)
          sum += sunColor * hole * f * visible(sunMap, sunMat, p + (sprite ? -sunDir * 11.0 : n * 1.2), 0.004);
      }
      if (dot(lampColor, vec3(1.0)) > 0.0) {
        vec3 e = lampPos - p;
        float far = length(e);
        vec3 g = e / max(far, 0.01);
        float f = sprite ? 0.4 : clamp(dot(n, g) * 0.8 + 0.2, 0.0, 1.0);
        sum += lampColor * f / (1.0 + far * far / 3200.0) *
               (sprite && far < 12.0 ? 1.0 : lampVisible(p + (sprite ? g * 11.0 : n * 1.2 + g * 0.6), 0.035));
      }
      for (int i = 0; i < spots; i++) {
        vec3 e = spot[i].xyz - p;
        float far = length(e);
        float f = sprite ? 0.5 : clamp(dot(n, e / max(far, 0.01)) * 0.7 + 0.3, 0.0, 1.0);
        sum += spotColor[i] * (spot[i].w * f / (1.0 + far * far / 1500.0));
      }
      return sum;
    }

    void main() {
      if (mode == 2) {
        float r = dot(uv, uv);
        color = vec4(0.0, 0.0, 0.0, shade * smoothstep(1.0, 0.2, r));
        return;
      }
      if (mode == 3) {
        if (shade < -99.0) {
          // light around a piece of the sword, by the distance to its pixels
          float code = -100.0 - shade;
          int cell = int(floor(code * 0.5));
          float power = code - 2.0 * float(cell);
          ivec2 org = ivec2(cell & 15, cell >> 4) * 16;
          float t = fog.z * 625.0;
          float n = noise(uv * 0.30 - chargeDir * t * 0.085) * 0.6 + noise(uv * 0.62 - chargeDir * t * 0.15 + 9.0) * 0.4;
          float width = (1.0 + 0.9 * power) * (0.80 + 0.45 * n);
          float sum = 0.0;
          ivec2 mid = ivec2(floor(uv));
          for (int y = -5; y <= 5; y++) {
            for (int x = -5; x <= 5; x++) {
              ivec2 q = mid + ivec2(x, y);
              ivec2 r = q - org;
              if (r.x < 0 || r.y < 0 || r.x > 15 || r.y > 15) continue;
              vec2 d = vec2(q) + 0.5 - uv;
              sum += step(0.5, texelFetch(tex, q, 0).a) * exp(-dot(d, d) / (2.0 * width * width));
            }
          }
          float light = sum / (6.2832 * width * width);
          float aura = 1.0 - exp(-light * 3.2);
          float streak = smoothstep(0.48, 0.75, n) * aura;
          vec3 c = vec3(0.09, 0.36, 0.98) * aura + vec3(0.42, 0.56, 0.42) * aura * aura + vec3(0.35, 0.40, 0.25) * streak * aura;
          color = vec4(c * power * glow, aura * 0.55 * power * glow);
          return;
        }
        if (shade < -69.0) {
          // the sweep: brightest at its head and along the edge
          float a = pow(1.0 - uv.x, 1.6) * (0.18 + 0.82 * pow(uv.y, 5.0)) * smoothstep(1.0, 0.93, uv.y) * (-70.0 - shade) * glow;
          color = vec4(mix(vec3(0.25, 0.60, 1.35), vec3(0.9, 1.1, 1.3), pow(uv.y, 9.0) * (1.0 - uv.x)) * a, a * 0.35);
          return;
        }
        if (shade < -59.0) {
          // waves on the water: one ring after another, light on one side and dark on the other
          float r = length(uv), fade = (1.0 - smoothstep(0.75, 1.0, r)) * smoothstep(0.05, 0.3, r), power = (-60.0 - shade) * glow;
          float wave = sin(r * 13.0 - 1.2) * fade, side = 0.65 + 0.35 * dot(uv / max(r, 0.01), vec2(-0.5, -0.86));
          color = vec4(vec3(0.50, 0.72, 1.0) * max(wave, 0.0) * side * power, max(-wave, 0.0) * 0.45 * power);
          return;
        }
        if (shade < -49.0) {
          // a drop has landed: a small ring
          float r = length(uv);
          color = vec4(vec3(0.62, 0.74, 0.92) * (-50.0 - shade) * smoothstep(0.45, 0.75, r) * smoothstep(1.0, 0.8, r) * glow, 1.0);
        } else if (shade < -39.0) {
          // a drop on its way, brighter at the lower end
          color = vec4(vec3(0.60, 0.72, 0.92) * (-40.0 - shade) * (1.0 - uv.x * uv.x) * (uv.y * 0.5 + 0.5) * glow, 1.0);
        } else if (shade < -29.0) {
          float r = max(1.0 - length(uv), 0.0);
          color = vec4(chargeColor * (-30.0 - shade) * r * r * glow, 1.0);
        } else if (shade < -19.0) {
          float r = max(1.0 - length(uv), 0.0);
          color = vec4(vec3(1.3, 0.8, 0.4) * (-20.0 - shade) * r * r * glow, 1.0);
        } else if (shade < -9.0) {
          float r = max(1.0 - length(uv), 0.0);
          color = vec4(lampColor * (-10.0 - shade) * r * r * glow, 1.0);
        } else if (shade < 0.0) {
          float r = max(1.0 - length(uv), 0.0);
          color = vec4(fireColor * -shade * r * r * glow, 1.0);
        } else {
          float v = 1.0 - uv.y * uv.y;
          color = vec4(sunColor * shade * v * (1.0 - uv.x * 0.75) * glow, 1.0);
        }
        color.a = 0.0;  // only adds light
        return;
      }
      vec2 p = uv;
      if (mode == 0) {
        // blend only across the seam between texels: crisp, but no shimmer
        vec2 w = max(fwidth(uv), vec2(0.0001));
        vec2 s = floor(uv + 0.5);
        p = s + clamp((uv - s) / w, -0.5, 0.5);
      }
      vec3 n = cross(dFdx(pos), dFdy(pos));
      vec4 c = texture(tex, p / size);
      if (c.a < 0.5) discard;
      if (mode == 4) {
        color = vec4(c.rgb * shade, 1.0);
        return;
      }
      if (mode == 0 && shade < 0.0) {  // top of a block
        color = vec4(haze, lit && shade < -1.5 ? 0.0 : 1.0);
        return;
      }
      vec3 light = vec3(1.0);
      // what stands outdoors brings how much it faces up instead of a shade
      bool stands = mode == 0 && shade > 1.9;
      if (lit) {
        n = normalize(n);
        if (dot(n, eye - pos) < 0.0) n = -n;
        if (stands) {
          float up = clamp(shade - 2.0, 0.0, 1.0);
          n = vec3(0.0, up, sqrt(1.0 - up * up));
        }
        if (outdoor) n = normalize(mix(n, vec3(0.0, 1.0, 0.0), smoothstep(0.75, 0.92, n.y)));
        light = lighting(pos, n, mode == 1);
      }
      c.rgb *= stands ? 1.0 : shade;
      vec3 plain = c.rgb * (0.55 + 0.45 * min(light, 1.3));
      c.rgb *= light;
      if (outdoor) c.rgb = mix(c.rgb, haze, smoothstep(540.0, 860.0, length(eye - pos)) * 0.8);
      if (outdoor && fog.y + fogEnd.z > 0.0) c.rgb = mix(c.rgb, fogColor, mist(pos));
      if (outdoor && sky.x > 0.0) {
        // the woods have enough with their mist
        float w = woods(pos.xz), near = length(pos.xz - vec2(fog.w, fogClear));
        c.rgb = mix(c.rgb, skyColor, wisps(pos) * sky.x * (1.0 - 0.85 * w));
        c.rgb += sunColor * (sky.y * glow * rays(pos) * (1.0 - 0.5 * w) * mix(0.6, 1.0, smoothstep(15.0, 90.0, near))) * (1.0 - 0.75 * min(c.rgb, 1.0));
      }
      if (fallen.w > 0.0) {
        // a last light from above, on him alone
        vec3 e = pos - fallen.xyz;
        float r = length(vec3(e.x * 0.92, e.z, mode == 1 ? 0.0 : max(e.y, 0.0) * 1.1));
        float beam = smoothstep(46.0, 12.0, r) * 0.80 + smoothstep(120.0, 20.0, r) * 0.16;
        c.rgb = mix(c.rgb, c.rgb * fallenTint + plain * vec3(0.92, 0.98, 1.12) * beam, fallen.w);
      }
      color = vec4(c.rgb, 1.0);
    }
  );
  static const char kDepthFs[] = CODE(
    in vec3 pos;
    in vec2 uv;
    in float shade;
    uniform sampler2D tex;
    uniform vec2 size;
    uniform int cut;
    void main() {
      if (cut != 0 && texture(tex, uv / size).a < 0.5) discard;
    }
  );
  static const char kScreenVs[] = CODE(
    out vec2 uv;
    void main() {
      uv = vec2(float((gl_VertexID << 1) & 2), float(gl_VertexID & 2));
      gl_Position = vec4(uv * 2.0 - 1.0, 0.0, 1.0);
    }
  );
  static const char kBlurFs[] = CODE(
    in vec2 uv;
    uniform sampler2D tex;
    uniform vec2 delta;
    out vec4 color;
    void main() {
      // 9 tap gaussian, in 5 reads between texels
      vec3 c = texture(tex, uv).rgb * 0.2270270;
      c += (texture(tex, uv + delta * 1.3846154).rgb + texture(tex, uv - delta * 1.3846154).rgb) * 0.3162162;
      c += (texture(tex, uv + delta * 3.2307692).rgb + texture(tex, uv - delta * 3.2307692).rgb) * 0.0702703;
      color = vec4(c, 1.0);
    }
  );
  // The mist of caves and of dark rooms fills the air: the way from the eye to what
  // is seen is walked in steps, gathering what floats there and the light on it.
  static const char kMistFs[] = CODE(
    in vec2 uv;
    uniform sampler2D depth;
    uniform sampler2D scene;
    uniform sampler2DShadow lampMap;
    uniform vec4 lens;    // near, far, half the width and the height seen at depth 1
    uniform vec3 eye;
    uniform vec3 view;    // sine and cosine of the angle down; height of the lowest floor
    uniform vec4 link;    // where he is; how much mist there is
    uniform vec4 time;    // how far it has drifted, in x and z; how it changes; depth in focus
    uniform vec2 range;   // as for the blur
    uniform vec3 tint;
    uniform vec3 lampPos;
    uniform vec3 lampColor;
    uniform vec4 lampView;
    uniform vec3 firePos;
    uniform vec3 fireColor;
    uniform int spots;
    uniform vec4 spot[16];
    uniform vec3 spotColor[16];
    out vec4 color;

    float hash(vec3 p) {
      p = fract(p * 0.1031);
      p += dot(p, p.zyx + 31.32);
      return fract((p.x + p.y) * p.z);
    }
    float noise(vec3 p) {
      vec3 i = floor(p);
      vec3 f = p - i;
      f = f * f * (3.0 - 2.0 * f);
      vec2 e = vec2(0.0, 1.0);
      return mix(mix(mix(hash(i), hash(i + e.yxx), f.x), mix(hash(i + e.xyx), hash(i + e.yyx), f.x), f.y),
                 mix(mix(hash(i + e.xxy), hash(i + e.yxy), f.x), mix(hash(i + e.xyy), hash(i + e.yyy), f.x), f.y), f.z);
    }
    // the big shapes roll along, the small ones curl around them and rise
    float big(vec3 p) {
      return noise(vec3(p.x + time.x, p.y * 1.9 - time.z * 3.0, p.z + time.y) / 46.0);
    }
    float amount(vec3 p, float n) {
      float m = noise(vec3(p.x - time.x * 0.6, p.y * 1.6 - time.z * 9.0, p.z + time.y * 1.7) / 17.0 + n * 2.6);
      float y = max(p.y - view.z, 0.0);
      float low = exp(-y / 13.0);
      // a bed that lies on the floor, and veils that come loose from it
      return low * (0.20 + 1.15 * smoothstep(0.34, 0.74, n * 0.62 + m * 0.38)) +
             0.55 * smoothstep(0.52, 0.80, n * 0.55 + m * 0.45) * smoothstep(58.0, 22.0, y);
    }
    float lamp(vec3 p) {
      vec3 d = p - lampPos;
      vec2 cell;
      vec3 q;
      if (abs(d.x) > abs(d.z)) {
        cell = vec2(d.x > 0.0 ? 0.0 : 1.0, 0.0);
        q = vec3(d.x > 0.0 ? d.z : -d.z, d.y, abs(d.x));
      } else {
        cell = vec2(d.z > 0.0 ? 0.0 : 1.0, 1.0);
        q = vec3(d.z > 0.0 ? -d.x : d.x, d.y, abs(d.z));
      }
      vec2 s = q.xy * lampView.xy / max(q.z, 0.01);
      if (abs(s.y) > 0.98 || q.z < 2.0) return 1.0;
      return texture(lampMap, vec3((cell + clamp(s, -0.99, 0.99) * 0.5 + 0.5) * 0.5, (lampView.z - lampView.w / q.z) * 0.5 + 0.5));
    }
    void main() {
      float d = texture(depth, uv).r * 2.0 - 1.0;
      // the top of what goes on outside of the room is seen as the surroundings are
      if (texture(scene, uv).a < 0.5) d = 1.0;
      float z = 2.0 * lens.x * lens.y / (lens.x + lens.y - d * (lens.y - lens.x));
      vec2 s = (uv * 2.0 - 1.0) * lens.zw;
      // for each unit of depth
      vec3 ray = vec3(s.x, -view.x + s.y * view.y, -view.y - s.y * view.x);
      float first = (view.z + 58.0 - eye.y) / ray.y;
      float last = min(z, (view.z - 6.0 - eye.y) / ray.y);
      color = vec4(0.0);
      if (last <= first) return;
      const int kSteps = 12;
      float len = (last - first) / float(kSteps), open = 1.0;
      float jump = fract(52.9829189 * fract(dot(gl_FragCoord.xy, vec2(0.06711056, 0.00583715))));
      vec3 sum = vec3(0.0);
      float side = smoothstep(0.24, 0.52, abs(uv.x - 0.5));
      // little of it outside of the room, and before the edge that it is cut off at
      float there = mix(0.34, 1.15, smoothstep(-9.0, -0.5, eye.y + ray.y * z - view.z));
      for (int i = 0; i < kSteps; i++) {
        float t = first + len * (float(i) + jump);
        vec3 p = eye + ray * t;
        float n = big(p), a = amount(p, n);
        // it parts around Link and gathers where the picture is out of focus
        float near = length((p - link.xyz) * vec3(1.0, 0.7, 1.0));
        float far = max(smoothstep(range.x * 0.35, range.y * 0.6, abs(t - time.w)), side);
        a *= there * link.w * mix(0.25, 1.0, smoothstep(14.0, 85.0, near)) * (0.75 + 0.95 * far);
        if (a < 0.002) continue;
        // lit from above: what has more mist over it is darker
        float relief = clamp(0.85 + 1.9 * (n - big(p + vec3(-5.0, 11.0, -4.0))), 0.35, 1.5);
        vec3 light = tint * relief;
        for (int k = 0; k < spots; k++) {
          vec3 e = spot[k].xyz - p;
          light += spotColor[k] * (spot[k].w * 0.55 / (1.0 + dot(e, e) / 620.0));
        }
        vec3 e = lampPos - p;
        if (lampColor.r > 0.0) light += lampColor * (0.55 / (1.0 + dot(e, e) / 1100.0) * lamp(p));
        e = firePos - p;
        light += fireColor * (0.35 / (1.0 + dot(e, e) / 2600.0));
        float gone = 1.0 - exp(-a * len * 0.030);
        sum += light * open * gone;
        open *= 1.0 - gone;
      }
      color = vec4(sum, 1.0 - open);
    }
  );
  static const char kPostFs[] = CODE(
    in vec2 uv;
    uniform sampler2D tex;
    uniform sampler2D depth;
    uniform sampler2D blur1;
    uniform sampler2D blur2;
    uniform vec4 lens;   // near, far, depth in focus, brightness
    uniform vec2 range;  // sharp up to x, fully blurred from y
    uniform float rim;
    uniform sampler2D mist;
    uniform float misty;
    uniform vec4 charge;  // Link on the screen, how far the sword is charged, shape of the screen
    out vec4 color;
    void main() {
      float d = texture(depth, uv).r * 2.0 - 1.0;
      float z = 2.0 * lens.x * lens.y / (lens.x + lens.y - d * (lens.y - lens.x));
      float coc = smoothstep(range.x, range.y, abs(z - lens.z));
      // outdoors the sides go soft too, like a small model through a lens
      coc = max(coc, rim * smoothstep(0.30, 0.56, abs(uv.x - 0.5)));
      // with the sword ready everything but Link drifts out of focus, the more the farther
      float away = 0.0; float dusk = 0.0;
      if (charge.z > 0.0) {
        float far = length((uv - charge.xy) * vec2(charge.w, 1.0)); away = charge.z * smoothstep(0.10, 0.72, far); dusk = charge.z * (0.38 * smoothstep(0.05, 0.30, far) + 0.62 * smoothstep(0.30, 0.98, far));
        coc = max(coc, min(away * 1.5, 1.0));
      }
      vec3 c = texture(tex, uv).rgb;
      vec3 b1 = texture(blur1, uv).rgb;
      vec3 b2 = texture(blur2, uv).rgb;
      c = coc < 0.5 ? mix(c, b1, coc * 2.0) : mix(b1, b2, coc * 2.0 - 1.0);
      if (away > 0.35) {
        vec3 wide = b2;
        for (int i = 0; i < 12; i++) {
          float a = float(i) * 2.39996;
          wide += texture(blur2, uv + sqrt(float(i) + 1.0) * 0.0052 * vec2(cos(a) / charge.w, sin(a))).rgb;
        }
        c = mix(c, wide / 13.0, smoothstep(0.35, 0.95, away));
      }
      if (misty > 0.0) {
        vec4 m = texture(mist, uv);
        c = c * (1.0 - m.a) + m.rgb;
      }
      c += max(b2 - 0.52, 0.0) * 0.55;
      c *= 1.0 - dusk;  // and into the dark
      // a little contrast, then darker corners
      c = mix(c, c * c * (3.0 - 2.0 * min(c, 1.0)), 0.22);
      vec2 v = uv - 0.5;
      c *= (1.0 - dot(v, v) * 0.55) * lens.w;
      color = vec4(c, 1.0);
    }
  );
  g_prog = Link(opengl_es, kVs, kFs);
  if (!g_prog)
    return;  // stays in 2d
  g_depth_prog = Link(opengl_es, kVs, kDepthFs);
  g_blur_prog = Link(opengl_es, kScreenVs, kBlurFs);
  g_post_prog = Link(opengl_es, kScreenVs, kPostFs);
  g_mist_prog = Link(opengl_es, kScreenVs, kMistFs);

  glGenVertexArrays(1, &g_vao);
  glGenBuffers(1, &g_vbo);
  glBindVertexArray(g_vao);
  glBindBuffer(GL_ARRAY_BUFFER, g_vbo);
  glVertexAttribPointer(0, 3, GL_FLOAT, GL_FALSE, sizeof(Vtx), (void *)0);
  glVertexAttribPointer(1, 2, GL_FLOAT, GL_FALSE, sizeof(Vtx), (void *)(3 * sizeof(float)));
  glVertexAttribPointer(2, 1, GL_FLOAT, GL_FALSE, sizeof(Vtx), (void *)(5 * sizeof(float)));
  for (int i = 0; i < 3; i++)
    glEnableVertexAttribArray(i);
  glBindVertexArray(0);

  for (int i = 0; i < 3; i++)
    MakeTexture(&g_tex[i], i == 0 ? GL_LINEAR : GL_NEAREST);
  g_effects = g_depth_prog && g_blur_prog && g_post_prog && InitShadowMaps();
  if (!g_effects)
    SDL_Log("room3d: no lighting on this device");

  // a sampler of each kind needs a unit of its own even when it isn't read
  glUseProgram(g_prog);
  glUniform1i(Loc(g_prog, "fireMap"), 1);
  glUniform1i(Loc(g_prog, "sunMap"), 2);
  glUniform1i(Loc(g_prog, "lampMap"), 4);
  if (g_post_prog) {
    glUseProgram(g_post_prog);
    glUniform1i(Loc(g_post_prog, "depth"), 1);
    glUniform1i(Loc(g_post_prog, "blur1"), 2);
    glUniform1i(Loc(g_post_prog, "blur2"), 3);
    glUniform1i(Loc(g_post_prog, "mist"), 5);
  }
  if (g_mist_prog) {
    glUseProgram(g_mist_prog);
    glUniform1i(Loc(g_mist_prog, "lampMap"), 4);
    glUniform1i(Loc(g_mist_prog, "scene"), 1);
  }
  glUseProgram(0);
  g_gl_ready = true;
}

static const float kNear = 60, kFar = 1200;

static void CameraEye(float eye[3]) {
  eye[0] = g_cam_x;
  eye[1] = 8 + g_cam_y + kCamDist * sinf(kPitch);
  eye[2] = g_cam_z + kCamDist * cosf(kPitch);
}

// Looks from |eye| along |dir|. fx, fy scale the picture; perspective if |persp|.
static void BuildView(const float eye[3], const float dir[3], float fx, float fy,
                      float n, float f, bool persp, float m[16]) {
  float l = sqrtf(dir[0] * dir[0] + dir[1] * dir[1] + dir[2] * dir[2]);
  float b[3] = { -dir[0] / l, -dir[1] / l, -dir[2] / l };        // backwards
  float h = sqrtf(b[0] * b[0] + b[2] * b[2]);
  float r[3] = { b[2] / h, 0, -b[0] / h };                       // right: up x back
  float u[3] = { b[1] * r[2], b[2] * r[0] - b[0] * r[2], -b[1] * r[0] };  // back x right
  float pr = -(r[0] * eye[0] + r[2] * eye[2]);
  float pu = -(u[0] * eye[0] + u[1] * eye[1] + u[2] * eye[2]);
  float pb = -(b[0] * eye[0] + b[1] * eye[1] + b[2] * eye[2]);
  float za = persp ? (f + n) / (n - f) : 2 / (n - f);
  float zb = persp ? 2 * f * n / (n - f) : (f + n) / (n - f);
  float w = persp ? -1.0f : 0.0f;
  float q[4][4] = {
    { r[0] * fx, 0, r[2] * fx, pr * fx },
    { u[0] * fy, u[1] * fy, u[2] * fy, pu * fy },
    { b[0] * za, b[1] * za, b[2] * za, pb * za + zb },
    { b[0] * w, b[1] * w, b[2] * w, persp ? -pb : 1.0f },
  };
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      m[j * 4 + i] = q[i][j];
}

static void BindTexture(int unit, GLuint tex) {
  glActiveTexture(GL_TEXTURE0 + unit);
  glBindTexture(GL_TEXTURE_2D, tex);
}

static void DrawCasters(const float mat[16]) {
  glUniformMatrix4fv(Loc(g_depth_prog, "mvp"), 1, GL_FALSE, mat);
  glUniform1i(Loc(g_depth_prog, "cut"), 0);
  glDrawArrays(GL_TRIANGLES, 0, g_furniture_end);
  glUniform1i(Loc(g_depth_prog, "cut"), 1);
  glDrawArrays(GL_TRIANGLES, g_shadow_end, g_flame_start - g_shadow_end);
  glDrawArrays(GL_TRIANGLES, g_sprite_end, g_caster_end - g_sprite_end);
}

static void DrawWorldCasters(const float mat[16]) {
  glUniformMatrix4fv(Loc(g_depth_prog, "mvp"), 1, GL_FALSE, mat);
  glUniform1i(Loc(g_depth_prog, "cut"), 1);
  glDrawArrays(GL_TRIANGLES, g_shadow_end, g_flame_start - g_shadow_end);
  glDrawArrays(GL_TRIANGLES, g_sprite_end, g_caster_end - g_sprite_end);
  glUniform2f(Loc(g_depth_prog, "size"), kWTexW, kWTexH);
  BindTexture(0, g_tex[0]);
  glDrawArrays(GL_TRIANGLES, 0, g_room_end);
}

static void DrawShadowMap(int which, const float mat[16]) {
  glBindFramebuffer(GL_FRAMEBUFFER, g_shadow_fbo[which]);
  glClear(GL_DEPTH_BUFFER_BIT);
  DrawCasters(mat);
}

static const float kLampNear = 1.5f, kLampFar = 300;
static const float kLampFx = 1 / 1.1f, kLampFy = 1 / 2.5f;  // a bit over 90 degrees wide

static void DrawLampMap(void) {
  static const float kDirs[4][3] = { {1, 0, 0}, {-1, 0, 0}, {0, 0, 1}, {0, 0, -1} };
  glBindFramebuffer(GL_FRAMEBUFFER, g_shadow_fbo[2]);
  glViewport(0, 0, kShadowRes, kShadowRes);
  glClear(GL_DEPTH_BUFFER_BIT);
  for (int i = 0; i < 4; i++) {
    float mat[16];
    int half = kShadowRes / 2;
    glViewport((i & 1) * half, (i >> 1) * half, half, half);
    BuildView(g_lamp_pos, kDirs[i], kLampFx, kLampFy, kLampNear, kLampFar, true, mat);
    DrawCasters(mat);
  }
}

static void Blur(int first, GLuint src, int w, int h) {
  glViewport(0, 0, w, h);
  for (int i = 0; i < 2; i++) {
    glBindFramebuffer(GL_FRAMEBUFFER, g_blur_fbo[first + i]);
    glBindTexture(GL_TEXTURE_2D, i ? g_blur_tex[first] : src);
    glUniform2f(Loc(g_blur_prog, "delta"), i ? 0 : 1.0f / w, i ? 1.0f / h : 0);
    glDrawArrays(GL_TRIANGLES, 0, 3);
  }
}

static void Upload(int which, int w, int h, const void *px) {
  static int last_w[3], last_h[3];
  glBindTexture(GL_TEXTURE_2D, g_tex[which]);
  if (last_w[which] != w || last_h[which] != h) {
    last_w[which] = w, last_h[which] = h;
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, w, h, 0, GL_RGBA, GL_UNSIGNED_BYTE, px);
  } else {
    glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, w, h, GL_RGBA, GL_UNSIGNED_BYTE, px);
  }
}

// What the rain and the mist of the woods look like, for g_prog.
static void SetWeather(void) {
  bool night = sram_progress_indicator < 2, dark = savegame_is_darkworld & 0x40;
  float v = g_glow_level;
  if (dark) glUniform3f(Loc(g_prog, "fogColor"), 0.50f * v, 0.45f * v, 0.55f * v);
  else if (night) glUniform3f(Loc(g_prog, "fogColor"), 0.36f * v, 0.42f * v, 0.50f * v);
  else glUniform3f(Loc(g_prog, "fogColor"), 0.76f * v, 0.84f * v, 0.82f * v);
  glUniform3f(Loc(g_prog, "fogEnd"), 1024, 1024 * kDepthScale, 0.42f * g_rain);
  float r = night ? 0 : g_rain, back = g_sun_back, f = g_flash;
  float amb[3] = { 0.68f - 0.08f * r, 0.70f - 0.06f * r, 0.78f }, sun[3] = { 0.62f - 0.40f * r, 0.55f - 0.31f * r, 0.40f - 0.12f * r };
  if (night) amb[0] = 0.62f, amb[1] = 0.66f, amb[2] = 0.80f, sun[0] = 0.20f, sun[1] = 0.26f, sun[2] = 0.36f;
  static const float kBolt[3] = { 1.25f, 1.40f, 1.72f };
  for (int i = 0; i < 3; i++) {
    // the shadows can only fall one way at a time: those of the lightning while it lasts
    amb[i] += sun[i] * 0.55f * (1 - back) + 0.10f * f;
    sun[i] = f > 0 ? kBolt[i] * f : sun[i] * back;
  }
  // clouds pass by when it doesn't rain, and the sun comes down between them
  float fair = night ? 0 : 1 - g_rain, drift = g_ticks * 0.20f;
  glUniform4f(Loc(g_prog, "sky"), fair, fair * (dark ? 0.62f : 0.92f), drift, drift * 0.35f);
  if (dark) glUniform3f(Loc(g_prog, "skyColor"), 0.62f * v, 0.54f * v, 0.64f * v);
  else glUniform3f(Loc(g_prog, "skyColor"), 0.94f * v, 0.97f * v, 1.0f * v);
  glUniform3fv(Loc(g_prog, "ambient"), 1, amb);
  glUniform3fv(Loc(g_prog, "sunColor"), 1, sun);
  glUniform3fv(Loc(g_prog, "sunDir"), 1, f > 0 ? g_bolt : kWorldSun);
}

// |half|: half the width and height seen at depth 1. Leaves the mist in g_mist_tex.
static void DrawMist(int w, int h, const float eye[3], float half_h, float focus, const float range[2]) {
  GLuint p = g_mist_prog;
  float v = g_glow_level * (1 - 0.8f * g_end), dark = dung_want_lights_out ? 0.34f : 1, t = g_ticks;
  float lamp = 1.9f * g_lamp_power, fire = 1.45f * g_fire_power;
  glBindFramebuffer(GL_FRAMEBUFFER, g_mist_fbo);
  glViewport(0, 0, IntMax(w / 3, 1), IntMax(h / 3, 1));
  glUseProgram(p);
  BindTexture(4, g_shadow_tex[2]);
  BindTexture(1, g_scene_tex);
  BindTexture(0, g_scene_depth);
  glUniform4f(Loc(p, "lens"), kNear, kFar, half_h * w / h, half_h);
  glUniform3fv(Loc(p, "eye"), 1, eye);
  glUniform3f(Loc(p, "view"), sinf(kPitch), cosf(kPitch), 0);
  glUniform4f(Loc(p, "link"), g_link_at[0], g_link_at[1], g_link_at[2], g_mist);
  glUniform4f(Loc(p, "time"), t * 0.11f, t * 0.035f, t * 0.016f, focus);
  glUniform2f(Loc(p, "range"), range[0], range[1]);
  if (g_mist_cave) glUniform3f(Loc(p, "tint"), 0.50f * v * dark, 0.60f * v * dark, 0.64f * v * dark);
  else if (cur_palace_index_x2 == 6) glUniform3f(Loc(p, "tint"), 0.62f * v * dark, 0.52f * v * dark, 0.36f * v * dark);
  else glUniform3f(Loc(p, "tint"), 0.42f * v * dark, 0.54f * v * dark, 0.80f * v * dark);
  glUniform3fv(Loc(p, "lampPos"), 1, g_lamp_pos);
  glUniform3f(Loc(p, "lampColor"), lamp, lamp * 0.70f, lamp * 0.34f);
  glUniform4f(Loc(p, "lampView"), kLampFx, kLampFy, (kLampFar + kLampNear) / (kLampFar - kLampNear),
              2 * kLampFar * kLampNear / (kLampFar - kLampNear));
  glUniform3fv(Loc(p, "firePos"), 1, g_fire_pos);
  glUniform3f(Loc(p, "fireColor"), fire, fire * 0.62f, fire * 0.28f);
  glUniform1i(Loc(p, "spots"), g_num_spots);
  if (g_num_spots) {
    glUniform4fv(Loc(p, "spot"), g_num_spots, g_spot[0]);
    glUniform3fv(Loc(p, "spotColor"), g_num_spots, g_spot_color[0]);
  }
  glDrawArrays(GL_TRIANGLES, 0, 3);
}

// The letters of the game over: solid, turning a little, in front of everything.
// Already in clip space. The game slides them in and lines them up.
static void BuildEndText(void) {
  enum { kLayers = 14 };
  static const float kGrow = 1.75f, kMidY = 78, kThick = 7, kEye = 420;
  float extra = (g_overlay_w - 256) * 0.5f;
  for (int layer = 0; layer < kLayers; layer++) {
    float t = layer / (kLayers - 1.0f);  // from the back to the front
    for (int i = g_num_end_text - 1; i >= 0; i--) {
      float u = (g_end_text[i].cell & 15) * 16, v = (g_end_text[i].cell >> 4) * 16, s = g_end_text[i].size;
      float p[4][3], shade = t < 1 ? 0.22f + 0.30f * t : 1.0f, light[4] = { shade, shade, shade, shade };
      if (s == 16) {  // the fairy stays with the text she points at
        if (layer) continue;
        for (int c = 0; c < 4; c++) {
          p[c][0] = (g_end_text[i].x + extra + (c == 1 || c == 2) * s) / g_overlay_w * 2 - 1;
          p[c][1] = 1 - (g_end_text[i].y + (c > 1) * s) / g_overlay_h * 2, p[c][2] = 0, light[c] = 1;
        }
      } else {
        float mid = (g_end_text[i].x + 4 - 128) * kGrow, turn = 0.42f * sinf(g_ticks * 0.035f - mid * 0.012f);
        float gleam = sinf(g_ticks * 0.05f - mid * 0.022f), cs = cosf(turn), sn = sinf(turn);
        if (t == 1) shade = 1.05f + 0.25f * turn + 0.45f * fmaxf(gleam - 0.8f, 0) * 5;
        for (int c = 0; c < 4; c++) {
          float x = (c == 1 || c == 2 ? 4 : -4) * kGrow, z = (t - 0.5f) * kThick;
          float y = (g_end_text[i].y + (c > 1) * 8 - 0x5f) * kGrow + kMidY - g_overlay_h * 0.5f;
          float wx = mid + x * cs + z * sn, wz = z * cs - x * sn, k = kEye / (kEye - wz);
          p[c][0] = wx * k / g_overlay_w * 2, p[c][1] = -y * k / g_overlay_h * 2, p[c][2] = 0;
          light[c] = shade * (t < 1 ? 1 : g_end_text[i].y + (c > 1) * 8 > 0x5f ? 0.86f : 1.12f);
        }
      }
      Quad(p, (float[4][2]){ {u, v}, {u + s, v}, {u + s, v + s}, {u, v + s} }, light);
    }
  }
}

void Room3D_Render(int drawable_width, int drawable_height,
                   int vp_x, int vp_y, int vp_w, int vp_h) {
  float m[16];
  int sprites_end = g_nvtx;
  // the overlay goes last in the same buffer, already in clip space
  Quad((float[4][3]){ {-1, 1, 0}, {1, 1, 0}, {1, -1, 0}, {-1, -1, 0} },
       (float[4][2]){ {0, 0}, {g_overlay_w, 0}, {g_overlay_w, g_overlay_h}, {0, g_overlay_h} },
       (float[4]){ 1, 1, 1, 1 });
  BuildEndText();
  int letters = g_nvtx;

  int room_w = g_world ? kWTexW : g_tw * 8, room_h = g_world ? kWTexH : (g_th + kBarRows + kPotRows) * 8;
  static bool had_world;
  if (!g_world)
    Upload(0, room_w, room_h, g_room_px);
  else if (g_world_dirty || !had_world)
    Upload(0, room_w, room_h, g_world_px), g_world_dirty = false;
  had_world = g_world;
  Upload(1, kAtlasW, kAtlasH, g_atlas_px);
  Upload(2, g_overlay_w, g_overlay_h, g_overlay_px);

  glBindVertexArray(g_vao);
  glBindBuffer(GL_ARRAY_BUFFER, g_vbo);
  glBufferData(GL_ARRAY_BUFFER, g_nvtx * sizeof(Vtx), g_vtx, GL_STREAM_DRAW);
  glDisable(GL_CULL_FACE);
  glDisable(GL_BLEND);
  glEnable(GL_DEPTH_TEST);
  glDepthFunc(GL_LEQUAL);
  glDepthMask(GL_TRUE);

  bool effects = g_effects && ResizeTargets(drawable_width, drawable_height);
  float fire_mat[16], sun_mat[16], eye[3];
  if (effects) {
    float fire_dir[3] = { 0, -0.6f, 1 };
    // around the quadrant with the window
    float sun_x = ((int)g_window_x >> 8) * 256, sun_z = ((int)g_window[2] >> 8) * 256;
    float sun_eye[3] = { sun_x + 128 - kSunDir[0] * 200, -kSunDir[1] * 200, sun_z + 150 - kSunDir[2] * 200 };
    BuildView(g_fire_pos, fire_dir, 0.42f, 0.55f, 4, 260, true, fire_mat);
    BuildView(sun_eye, kSunDir, 1 / 130.0f, 1 / 130.0f, 20, 400, false, sun_mat);
    if (g_world) {
      const float *sun = g_flash > 0 ? g_bolt : kWorldSun;
      float d[3] = { g_cam_x - sun[0] * 500, g_cam_y - sun[1] * 500, g_cam_z - 60 - sun[2] * 500 };
      BuildView(d, sun, 1 / 330.0f, 1 / 330.0f, 20, 1000, false, sun_mat);
    }
    glUseProgram(g_depth_prog);
    glUniform2f(Loc(g_depth_prog, "size"), kAtlasW, kAtlasH);
    BindTexture(0, g_tex[1]);
    glViewport(0, 0, kShadowRes, kShadowRes);
    if (g_world) {
      glBindFramebuffer(GL_FRAMEBUFFER, g_shadow_fbo[1]);
      glClear(GL_DEPTH_BUFFER_BIT);
      DrawWorldCasters(sun_mat);
    } else {
      DrawShadowMap(0, fire_mat);
      DrawShadowMap(1, sun_mat);
    }
    if (g_lamp_power > 0)
      DrawLampMap();
    BindTexture(4, g_shadow_tex[2]);
    BindTexture(1, g_shadow_tex[0]);
    BindTexture(2, g_shadow_tex[1]);
    glActiveTexture(GL_TEXTURE0);
    glBindFramebuffer(GL_FRAMEBUFFER, g_scene_fbo);
  }

  glViewport(0, 0, drawable_width, drawable_height);
  float left = 1 - 0.85f * g_end;
  glClearColor(g_clear[0] * left, g_clear[1] * left, g_clear[2] * left, 1.0f);
  glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);

  float view_dir[3] = { 0, -sinf(kPitch), -cosf(kPitch) };
  float fy = 1.0f / tanf(kFov * 0.5f);
  CameraEye(eye);
  BuildView(eye, view_dir, fy * drawable_height / drawable_width, fy, kNear, kFar, true, m);

  int loc_mvp = Loc(g_prog, "mvp"), loc_mode = Loc(g_prog, "mode"), loc_size = Loc(g_prog, "size");
  glUseProgram(g_prog);
  glUniformMatrix4fv(loc_mvp, 1, GL_FALSE, m);
  glUniform1i(Loc(g_prog, "lit"), effects);
  if (effects) {
    // two slow waves that never line up make a calm, uneven flicker
    float flicker = 1.0f + 0.045f * sinf(g_ticks * 0.17f) + 0.03f * sinf(g_ticks * 0.41f + 1.3f);
    float fire = 1.45f * flicker * g_fire_power, sun = g_sun_power;
    // it rains in the dark until Zelda is safe: the window only gives a cold gleam
    bool night = sram_progress_indicator < 2;
    glUniformMatrix4fv(Loc(g_prog, "fireMat"), 1, GL_FALSE, fire_mat);
    glUniformMatrix4fv(Loc(g_prog, "sunMat"), 1, GL_FALSE, sun_mat);
    glUniform3fv(Loc(g_prog, "eye"), 1, eye);
    glUniform3fv(Loc(g_prog, "firePos"), 1, g_fire_pos);
    glUniform3f(Loc(g_prog, "fireColor"), fire, fire * 0.62f, fire * 0.28f);
    glUniform3fv(Loc(g_prog, "sunDir"), 1, kSunDir);
    if (night) glUniform3f(Loc(g_prog, "sunColor"), sun * 0.42f, sun * 0.54f, sun * 0.80f);
    else glUniform3f(Loc(g_prog, "sunColor"), sun * 1.15f, sun * 0.92f, sun * 0.58f);
    glUniform4fv(Loc(g_prog, "window"), 1, g_window);
    glUniform1f(Loc(g_prog, "windowX"), g_window_x);
    glUniform1i(Loc(g_prog, "spots"), g_num_spots);
    float lit = SpotsLit();
    if (g_num_spots) {
      float spot[kMaxSpots][4];
      memcpy(spot, g_spot, sizeof(spot));
      for (int i = 0; i < g_num_spots; i++)
        spot[i][3] *= 0.85f / (1 + 0.12f * fmaxf(lit - 1, 0)) * (1.0f + 0.05f * sinf(g_ticks * 0.21f + i * 1.7f) + 0.03f * sinf(g_ticks * 0.47f + i));
      glUniform4fv(Loc(g_prog, "spot"), g_num_spots, spot[0]);
      glUniform3fv(Loc(g_prog, "spotColor"), g_num_spots, g_spot_color[0]);
    }
    float level = fmaxf(1 - g_dark, 0.07f) * (g_fire_power + g_sun_power > 0 ? 1 : 1.25f - 0.25f * fminf(lit, 1));
    if (night) glUniform3f(Loc(g_prog, "ambient"), 0.62f * level, 0.60f * level, 0.70f * level);
    else glUniform3f(Loc(g_prog, "ambient"), 0.70f * level, 0.66f * level, 0.66f * level);
    glUniform1i(Loc(g_prog, "outdoor"), g_world);
    glUniform3f(Loc(g_prog, "haze"), g_clear[0] * left, g_clear[1] * left, g_clear[2] * left);
    if (g_world) {
      glUniform3fv(Loc(g_prog, "sunDir"), 1, kWorldSun);
      if (night) glUniform3f(Loc(g_prog, "ambient"), 0.62f, 0.66f, 0.80f), glUniform3f(Loc(g_prog, "sunColor"), 0.20f, 0.26f, 0.36f);
      else glUniform3f(Loc(g_prog, "ambient"), 0.68f, 0.70f, 0.78f), glUniform3f(Loc(g_prog, "sunColor"), 0.62f, 0.55f, 0.40f);
    }
    glUniform1f(Loc(g_prog, "glow"), g_glow_level * (1 - 0.85f * g_end));
    glUniform4f(Loc(g_prog, "fallen"), g_link_at[0], g_link_at[1] - 12, g_link_at[2], g_end);
    float red = g_end_red;
    glUniform3f(Loc(g_prog, "fallenTint"), 0.10f + 0.62f * red, 0.12f - 0.01f * red, 0.21f - 0.08f * red);
    float cc[3], cp = g_charge * (0.75f + 0.35f * g_charge_full * (1 + 0.2f * sinf(g_ticks * 0.35f)));
    ChargeColor(cc);
    if (g_charge < 0.03f) cp = 0;
    glUniform3f(Loc(g_prog, "chargeColor"), cc[0] * cp, cc[1] * cp, cc[2] * cp);
    glUniform3f(Loc(g_prog, "chargePos"), g_sword[0], g_sword[1] + 4, g_sword[2] + 6);
    glUniform4f(Loc(g_prog, "fog"), g_cam_y, g_world && g_cam_x < 1500 && g_cam_z < 1700 ? g_fog : 0, g_ticks * 0.0016f, g_link_at[0]);
    glUniform1f(Loc(g_prog, "fogClear"), g_link_at[2]);
    glUniform2f(Loc(g_prog, "chargeDir"), g_sword[5], -g_sword[6]);
    if (g_world) SetWeather();
    float lamp = 1.9f * g_lamp_power * (1.0f + 0.07f * sinf(g_ticks * 0.53f));
    glUniform3fv(Loc(g_prog, "lampPos"), 1, g_lamp_pos);
    glUniform3f(Loc(g_prog, "lampColor"), lamp, lamp * 0.70f, lamp * 0.34f);
    glUniform4f(Loc(g_prog, "lampView"), kLampFx, kLampFy, (kLampFar + kLampNear) / (kLampFar - kLampNear),
                2 * kLampFar * kLampNear / (kLampFar - kLampNear));
  }

  glUniform1i(loc_mode, kModeRoom);
  glUniform2f(loc_size, room_w, room_h);
  glBindTexture(GL_TEXTURE_2D, g_tex[0]);
  glDrawArrays(GL_TRIANGLES, 0, g_room_end);

  glUniform1i(loc_mode, kModeBlob);
  glEnable(GL_BLEND);
  glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
  glDepthMask(GL_FALSE);
  glDrawArrays(GL_TRIANGLES, g_room_end, g_shadow_end - g_room_end);
  glDepthMask(GL_TRUE);
  glDisable(GL_BLEND);

  glUniform1i(loc_mode, kModeSprite);
  glUniform2f(loc_size, kAtlasW, kAtlasH);
  glBindTexture(GL_TEXTURE_2D, g_tex[1]);
  glDrawArrays(GL_TRIANGLES, g_shadow_end, g_sprite_end - g_shadow_end);

  if (effects) {
    glUniform1i(loc_mode, kModeGlow);
    glEnable(GL_BLEND);
    glBlendFunc(GL_ONE, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_FALSE);
    glDrawArrays(GL_TRIANGLES, g_caster_end, sprites_end - g_caster_end);
    glDepthMask(GL_TRUE);
    glDisable(GL_BLEND);
  }
  glDisable(GL_DEPTH_TEST);

  if (effects) {
    int w = drawable_width, h = drawable_height;
    glUseProgram(g_blur_prog);
    Blur(0, g_scene_tex, IntMax(w / 2, 1), IntMax(h / 2, 1));
    Blur(2, g_blur_tex[1], IntMax(w / 4, 1), IntMax(h / 4, 1));
    float focus = (eye[1] - 10 - g_cam_y) * sinf(kPitch) + (eye[2] - g_focus_z) * cosf(kPitch);
    const float *range = g_world ? kFocusWorld : g_th == 32 ? kFocusSmall : kFocusLarge;
    bool misty = !g_world && g_mist > 0 && g_mist_prog;
    if (misty) DrawMist(w, h, eye, 1 / fy, focus, range);
    glBindFramebuffer(GL_FRAMEBUFFER, 0);
    glViewport(0, 0, w, h);
    glUseProgram(g_post_prog);
    glUniform1f(Loc(g_post_prog, "misty"), misty);
    BindTexture(5, misty ? g_mist_tex : 0);
    BindTexture(3, g_blur_tex[3]);
    BindTexture(2, g_blur_tex[1]);
    BindTexture(1, g_scene_depth);
    BindTexture(0, g_scene_tex);
    glUniform4f(Loc(g_post_prog, "lens"), kNear, kFar, focus, g_fade);
    glUniform2f(Loc(g_post_prog, "range"), range[0] * (1 + g_end), range[1] * (1 + g_end));
    glUniform1f(Loc(g_post_prog, "rim"), g_world ? 0.75f : 0.0f);
    float cw = m[3] * g_link_at[0] + m[7] * g_link_at[1] + m[11] * g_link_at[2] + m[15];
    glUniform4f(Loc(g_post_prog, "charge"),
                (m[0] * g_link_at[0] + m[4] * g_link_at[1] + m[8] * g_link_at[2] + m[12]) / cw * 0.5f + 0.5f,
                (m[1] * g_link_at[0] + m[5] * g_link_at[1] + m[9] * g_link_at[2] + m[13]) / cw * 0.5f + 0.5f,
                g_veil, (float)w / h);
    glDrawArrays(GL_TRIANGLES, 0, 3);
    // the next frame must not read what it draws to
    BindTexture(5, 0);
    BindTexture(3, 0);
    BindTexture(2, g_shadow_tex[1]);
    BindTexture(1, g_shadow_tex[0]);
    glActiveTexture(GL_TEXTURE0);
    glUseProgram(g_prog);
  }

  static const float kIdentity[16] = { 1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1 };
  glUniform1i(loc_mode, kModeFlat);
  glViewport(vp_x, vp_y, vp_w, vp_h);
  glUniformMatrix4fv(loc_mvp, 1, GL_FALSE, kIdentity);
  glUniform2f(loc_size, g_overlay_w, g_overlay_h);
  if (letters > sprites_end + 6) {
    glUniform2f(loc_size, kAtlasW, kAtlasH);
    glBindTexture(GL_TEXTURE_2D, g_tex[1]);
    glDrawArrays(GL_TRIANGLES, sprites_end + 6, letters - sprites_end - 6);
    glUniform2f(loc_size, g_overlay_w, g_overlay_h);
  }
  glBindTexture(GL_TEXTURE_2D, g_tex[2]);
  glDrawArrays(GL_TRIANGLES, sprites_end, 6);
  glBindVertexArray(0);
  g_nvtx = sprites_end;
}
