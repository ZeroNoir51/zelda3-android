#include "world_view.h"
#include <string.h>
#include <stdlib.h>
#include "zelda_rtl.h"
#include "variables.h"
#include "overworld.h"
#include "load_gfx.h"
#include "assets.h"
#include "sprite.h"
#include "snes/ppu.h"
#include "room3d.h"
#include "oam_owner.h"
#include <math.h>
#include <SDL.h>

enum { kWorldSize = 4096, kBlend = 56, kNumPals = 128 };

static WorldArea g_worlds[2][64];  // light and dark, by first screen
#define g_areas g_worlds[g_dark > 0]
static uint8 g_ram_copy[0x20000];
static uint16 g_vram_copy[0x8000];
static int g_dark = -1;
static bool g_wide;               // the last frame came from here
static bool g_moving;             // between two areas: the tilemap of the game holds bits of both
static int g_cur;                 // first screen of the area the game is in
static uint16 g_live[64][kNumPals];  // colors of an area right now
static uint32 g_live_frame[64], g_diff_frame, g_frame;


enum { kMaxPieces = 400 };

// Runs the sprite in slot |k| with the screen around it and keeps what it draws.
// The memory of the game has to be put back by the caller.
static int CapturePieces(int k, int runs, int who, WorldPiece *out, int max) {
  BG2HOFS_copy2 = (sprite_x_lo[k] | sprite_x_hi[k] << 8) - 120;
  BG2VOFS_copy2 = (sprite_y_lo[k] | sprite_y_hi[k] << 8) - 120;
  for (int i = 0; i < runs && sprite_state[k]; i++) {
    for (int j = 0; j < 128; j++) oam_buf[j].y = 0xf0;
    Oam_ResetRegionBases();
    cur_object_index = k;
    Sprite_ExecuteSingle(k);
  }
  int n = 0;
  for (int j = 0; j < 128 && n < max && sprite_state[k]; j++) {
    const OamEnt *o = &oam_buf[j];
    if (o->y == 0xf0) continue;
    WorldPiece *q = &out[n];
    int ext = bytewise_extended_oam[j], size = ext & 2 ? 16 : 8, any = 0;
    memset(q->px, 0, sizeof(q->px));
    for (int py = 0; py < size; py++) {
      for (int px = 0; px < size; px++) {
        int sx = o->flags & 0x40 ? size - 1 - px : px, sy = o->flags & 0x80 ? size - 1 - py : py;
        int t = ((o->charnum >> 4) + (sy >> 3)) << 4 & 0xf0 | ((o->charnum & 15) + (sx >> 3) & 15);
        const uint16 *src = &g_zenv.vram[((o->flags & 1 ? 0x5000 : 0x4000) + t * 16 + (sy & 7)) & 0x7fff];
        int b = 7 - (sx & 7), c = (src[0] >> b & 1) | (src[0] >> (b + 8) & 1) << 1 | (src[8] >> b & 1) << 2 | (src[8] >> (b + 8) & 1) << 3;
        if (c) q->px[py * 16 + px] = c | (o->flags >> 1 & 7) << 4, any = 1;
      }
    }
    if (!any) continue;
    q->x = BG2HOFS_copy2 + o->x - (ext & 1 ? 256 : 0);
    q->y = BG2VOFS_copy2 + o->y;
    q->size = size, q->who = who;
    q->shadow = !(o->flags & 1) && (o->charnum == 0x6c || o->charnum == 0x38);
    n++;
  }
  return n;
}

// Lets the game make each figure of the area, one at a time in the middle of an
// otherwise empty screen, and keeps what it draws. For use within LoadArea.
static void LoadFigures(WorldArea *a) {
  static WorldPiece found[kMaxPieces];
  int n = 0;
  a->num_figures = a->num_pieces = 0;
  a->lived = false;
  submodule_index = 0;
  overworld_area_index = a->area;
  Sprite_DisableAll();
  Sprite_ResetAll_noDisable();
  Overworld_LoadSprites();
  // nobody to look at, talk to or chase
  link_x_coord = a->org_x ^ 2048, link_y_coord = a->org_y ^ 2048;
  for (int blk = 0; blk < 0x1000 && a->num_figures < countof(a->figures); blk++) {
    int type = sprite_where_in_overworld[blk];
    if (!type || type >= 0xf4) continue;
    memset(sprite_state, 0, 16);
    Overworld_LoadProximaSpriteIfAlive(blk);
    int k = 15;
    while (k >= 0 && !sprite_state[k]) k--;
    if (k < 0) continue;
    int got = CapturePieces(k, 3, a->num_figures, found + n, kMaxPieces - n);  // it gets ready, and shows up
    if (!got) continue;
    n += got;
    a->figures[a->num_figures++] = (WorldFigure){ blk, sprite_x_lo[k] | sprite_x_hi[k] << 8, sprite_y_lo[k] | sprite_y_hi[k] << 8 };
  }
  free(a->pieces);
  a->pieces = n ? malloc(n * sizeof(WorldPiece)) : NULL;
  if (a->pieces) memcpy(a->pieces, found, n * sizeof(WorldPiece)), a->num_pieces = n;
}

// The game is about to forget the sprite in slot |k|: from now on it is shown as
// it is at this moment.
static void FreezeFigure(WorldArea *a, int who, int k) {
  static WorldPiece got[128];
  memcpy(g_ram_copy, g_ram, sizeof(g_ram_copy));
  WorldFigure *f = &a->figures[who];
  submodule_index = 1;  // it is drawn, but does nothing
  for (int i = 0; i < 42; i++) g_ram[0xd00 + i * 16 + k] = f->slot[i];
  int n = CapturePieces(k, 1, who, got, countof(got));
  memcpy(g_ram, g_ram_copy, sizeof(g_ram_copy));
  WorldPiece *all = n ? malloc((a->num_pieces + n) * sizeof(WorldPiece)) : NULL;
  if (!all) return;
  int m = 0, i = 0;
  while (i < a->num_pieces && a->pieces[i].who < who) all[m++] = a->pieces[i++];
  while (i < a->num_pieces && a->pieces[i].who == who) i++;
  memcpy(all + m, got, n * sizeof(WorldPiece)), m += n;
  while (i < a->num_pieces) all[m++] = a->pieces[i++];
  free(a->pieces);
  a->pieces = all, a->num_pieces = m;
  f->x = f->slot[1] | f->slot[3] << 8, f->y = f->slot[0] | f->slot[2] << 8;
}

static int g_figures_of = -1;  // the area whose figures the game has
static bool g_apart[16];

bool World_IsApart(int k) {
  return g_apart[k];
}

// The game leaves out pieces above and below its screen, and far to the sides
// all of them, but the 3d view shows more than that.
static bool IsOverEdge(int k) {
  int x = (int16)((sprite_x_lo[k] | sprite_x_hi[k] << 8) - BG2HOFS_copy2);
  int y = (int16)((sprite_y_lo[k] | sprite_y_hi[k] << 8) - BG2VOFS_copy2);
  return y - sprite_z[k] < 24 || y > 192 || x < -40 || x > 280;
}

int World_EdgePieces(EdgePiece *out, int max, uint16 *mask) {
  int n = 0;
  *mask = 0;
  for (int k = 0; k < 16; k++) {
    // only those of the room Link is in
    if (sprite_state[k] != 9 || !IsOverEdge(k) || (sprite_x_hi[k] ^ link_x_coord >> 8) & 0xfe || (sprite_y_hi[k] ^ link_y_coord >> 8) & 0xfe) continue;
    if (!*mask) memcpy(g_ram_copy, g_ram, sizeof(g_ram_copy));
    int first = n, hofs = BG2HOFS_copy2, vofs = BG2VOFS_copy2;
    BG2HOFS_copy2 = (sprite_x_lo[k] | sprite_x_hi[k] << 8) - 120;
    BG2VOFS_copy2 = (sprite_y_lo[k] | sprite_y_hi[k] << 8) - 120;
    int dx = (int16)(BG2HOFS_copy2 - hofs), dy = (int16)(BG2VOFS_copy2 - vofs);
    for (int j = 0; j < 128; j++) oam_buf[j].y = 0xf0;
    submodule_index = 1;  // it is drawn, but does nothing
    Oam_ResetRegionBases();
    cur_object_index = k;
    Sprite_ExecuteSingle(k);
    for (int j = 0; j < 128 && n < max; j++) {
      const OamEnt *o = &oam_buf[j];
      if (o->y == 0xf0) continue;
      int ext = bytewise_extended_oam[j];
      out[n++] = (EdgePiece){ o->x - (ext & 1 ? 256 : 0) + dx, o->y + dy, o->charnum | o->flags << 8, ext & 2 ? 16 : 8, k };
    }
    BG2HOFS_copy2 = hofs, BG2VOFS_copy2 = vofs;
    if (n > first) *mask |= 1 << k;
    else if (!*mask) memcpy(g_ram, g_ram_copy, sizeof(g_ram_copy));
  }
  if (*mask) memcpy(g_ram, g_ram_copy, sizeof(g_ram_copy));
  return n;
}

// Well inside of where the game keeps what is alive, and of where it brings it in.
static bool IsWithinScreen(int x, int y) {
  x -= BG2HOFS_copy2, y -= BG2VOFS_copy2;
  return x >= -8 && x < 264 && y >= -8 && y < 264;
}

void World_FollowFigures(void) {
  memset(g_apart, 0, sizeof(g_apart));
  if (g_dark < 0 || player_is_indoors) return;
  // which that is isn't clear from the screen between two areas
  int head = GetOverworldAreaHead((sprcoll_y_base >> 9) * 8 + (sprcoll_x_base >> 9) & 63);
  WorldArea *a = &g_areas[head];
  static int last_sub;
  bool leaving = submodule_index && !last_sub, fresh = g_figures_of != (head | g_dark);
  last_sub = submodule_index;
  if (fresh && g_figures_of >= 0)
    for (int i = 0; i < g_worlds[g_figures_of >> 6][g_figures_of & 63].num_figures; i++)
      g_worlds[g_figures_of >> 6][g_figures_of & 63].figures[i].active = false;
  g_figures_of = head | g_dark;
  if (!a->ready) return;
  for (int i = 0; i < a->num_figures; i++) {
    WorldFigure *f = &a->figures[i];
    uint8 *loaded = &overworld_sprite_was_loaded[f->blk >> 3], bit = 0x80 >> (f->blk & 7);
    int k = 15;
    while (k >= 0 && !(sprite_state[k] && sprite_N_word[k] == f->blk)) k--;
    if (fresh && f->gone) {  // stays that way until out of sight
      *loaded |= bit;
      if (k >= 0) sprite_state[k] = 0;
      continue;
    }
    if (k >= 0 && sprite_state[k] == 8) continue;  // not ready yet
    bool was = f->active;
    f->active = k >= 0, f->apart = false;
    f->gone = k < 0 && (*loaded & bit || (!submodule_index && !sprite_where_in_overworld[f->blk]));
    if (k < 0) {
      // The game brings it back where it started. If it went away from there and is
      // seen again somewhere else, it has to come to life in that place.
      if (!was && !f->gone && !submodule_index && IsWithinScreen(f->x, f->y)) Overworld_LoadProximaSpriteIfAlive(f->blk);
      if (was && !f->gone && f->saved) {  // too far away
        for (k = 15; k >= 0 && sprite_state[k]; k--) {}
        if (k >= 0) FreezeFigure(a, i, k);
      }
      continue;
    }
    if (!was && f->saved) {
      // Soldiers go on with what they were doing. For others the place and the
      // direction will do: some of them keep track of each other.
      int type = f->slot[(0xe20 - 0xd00) / 16];
      bool all = type >= 0x41 && type <= 0x4b;
      for (int j = 0; j < 42; j++)
        if (all || j < 4 || j == (0xde0 - 0xd00) / 16 || j == (0xeb0 - 0xd00) / 16)
          g_ram[0xd00 + j * 16 + k] = f->slot[j];
    }
    if (sprite_state[k] == 9) {
      bool same = f->saved && was;
      for (int j = 0; j < 42; j++) {
        uint8 v = g_ram[0xd00 + j * 16 + k];
        same &= f->slot[j] == v, f->slot[j] = v;
      }
      f->saved = a->lived = true;
      f->apart = g_apart[k] = !submodule_index && IsOverEdge(k);
      if (leaving || (f->apart && !(same && f->kept))) FreezeFigure(a, i, k), f->kept = true;
      else if (!f->apart && !same) f->kept = false;
    }
  }
}

// After a visit indoors and the like everybody is where they start, as in the game.
static void ForgetFigures(void) {
  if (g_figures_of < 0) return;
  g_figures_of = -1;
  for (int i = 0; i < 128; i++)
    if (g_worlds[i >> 6][i & 63].lived) g_worlds[i >> 6][i & 63].ready = false;
}

const WorldArea *World_FiguresAt(int i) {
  for (int h = 0; h < 64; h++)
    if (g_areas[h].ready && GetOverworldAreaHead(h) == h && g_areas[h].num_pieces && i-- == 0)
      return &g_areas[h];
  return NULL;
}

const uint16 *World_SpriteColors(const WorldArea *a) {
  static uint16 out[128];
  static int8 diff[128][3];
  static uint32 frame;
  if (!g_zenv.ppu || g_dark < 0) return a->sprite_pal;
  const uint16 *now = g_zenv.ppu->cgram + 128, *base = g_areas[g_cur].sprite_pal;
  if (!g_moving && a == &g_areas[g_cur]) return now;
  if (!g_moving && frame != g_frame) {  // as LivePalette
    frame = g_frame;
    for (int i = 0; i < 128; i++)
      for (int s = 0; s < 3; s++)
        diff[i][s] = (now[i] >> s * 5 & 31) - (base[i] >> s * 5 & 31);
  }
  for (int i = 0; i < 128; i++) {
    int c = 0;
    for (int s = 0; s < 15; s += 5) {
      int v = (a->sprite_pal[i] >> s & 31) + diff[i][s / 5];
      c |= (v < 0 ? 0 : v > 31 ? 31 : v) << s;
    }
    out[i] = c;
  }
  return out;
}

static bool IsMountain(int head);

static void FindTreeColors(WorldArea *a) {
  int count[8] = { 0 }, best = 0;
  for (int y = 0; y < a->tiles; y++)
    for (int x = 0; x < a->tiles; x++)
      if ((a->map[y][x] & 0x1ff) == 0x12) count[a->map[y][x] >> 10 & 7]++;
  for (int i = 1; i < 8; i++)
    if (count[i] > count[best]) best = i;
  a->tree_pal = count[best] ? best : -1;
  a->tree_mask = 0;
  for (int t = 0; t < 0x40; t++) {
    if ((t & 15) > (t < 16 ? 5 : 2)) continue;
    for (int y = 0; y < 8; y++)
      for (int x = 0; x < 8; x++) {
        uint32 w = (a->gfx[t * 16 + y] | (uint32)a->gfx[t * 16 + y + 8] << 16) >> x;
        a->tree_mask |= 1 << ((w & 1) | (w >> 7 & 2) | (w >> 14 & 4) | (w >> 21 & 8));
      }
  }
}

static void LoadArea(int head) {
  WorldArea *a = &g_areas[head];
  memcpy(g_ram_copy, g_ram, sizeof(g_ram_copy));
  memcpy(g_vram_copy, g_zenv.vram, sizeof(g_vram_copy));

  int area = head | g_dark;
  a->event = save_ow_event_info[area];
  a->progress = sram_progress_indicator;
  main_module_index = 9;
  overworld_screen_index = area;
  ow_entrance_value = 0;
  Overworld_LoadGFXAndScreenSize();
  InitializeTilesets();
  OverworldLoadScreensPaletteSet();
  Overworld_LoadPalettes(GetOverworldBgPalette(area), overworld_sprite_palettes[area]);
  Palette_SpecialOw();
  Overworld_DecompressAndDrawAllQuadrants();
  Overworld_HandleOverlaysAndBombDoors();

  a->area = area;
  a->tiles = BYTE(overworld_area_is_big) ? 128 : 64;
  a->org_x = (head & 7) * 512, a->org_y = (head >> 3) * 512;
  memcpy(a->gfx, &g_zenv.vram[0x2000], sizeof(a->gfx));
  DecompressAnimatedOverworldTiles((head == 3 || head == 5 || head == 7) ? 0x58 : 0x5a);
  memcpy(a->moving, &g_ram[0xa680], sizeof(a->moving));
  memcpy(a->pal, aux_palette_buffer, sizeof(a->pal));
  const uint16 *map8 = GetMap16toMap8Table();
  for (int y = 0; y < a->tiles; y++)
    for (int x = 0; x < a->tiles; x++)
      a->map[y][x] = map8[dung_bg2[(y >> 1) * 64 + (x >> 1)] * 4 + (y & 1) * 2 + (x & 1)];
  memcpy(a->sprite_pal, aux_palette_buffer + 128, sizeof(a->sprite_pal));
  FindTreeColors(a);
  LoadFigures(a);
  a->ready = true, a->touched = false;

  memcpy(g_ram, g_ram_copy, sizeof(g_ram_copy));
  memcpy(g_zenv.vram, g_vram_copy, sizeof(g_vram_copy));
}

static bool IsStale(int head) {
  const WorldArea *a = &g_areas[head];
  return !a->ready || (head != g_cur && (a->event != save_ow_event_info[head | g_dark] || a->progress != sram_progress_indicator));
}

// Bushes that were cut and the like.
static void FollowChanges(void) {
  static uint16 last[64 * 64];
  static int last_area = -1;
  WorldArea *a = &g_areas[g_cur];
  a->touched = true;
  if (last_area == a->area && !memcmp(last, dung_bg2, sizeof(last)))
    return;
  last_area = a->area;
  memcpy(last, dung_bg2, sizeof(last));
  const uint16 *map8 = GetMap16toMap8Table();
  for (int y = 0; y < a->tiles; y++) {
    for (int x = 0; x < a->tiles; x++) {
      int k = last[(y >> 1) * 64 + (x >> 1)];
      if (k < 0xea8)
        a->map[y][x] = map8[k * 4 + (y & 1) * 2 + (x & 1)];
    }
  }
}

const WorldArea *World_AreaAt(int wx, int wy) {
  if ((wx | wy) < 0 || wx >= kWorldSize || wy >= kWorldSize)
    return NULL;
  const WorldArea *a = &g_areas[GetOverworldAreaHead((wy >> 9) * 8 + (wx >> 9))];
  return a->ready ? a : NULL;
}

// The colors an area has at the moment: whatever happens to those of the
// current one, like lightning, happens to all.
static const uint16 *LivePalette(const WorldArea *a) {
  int head = a->area & 0x3f;
  uint16 *p = g_live[head];
  if (g_live_frame[head] == g_frame)
    return p;
  g_live_frame[head] = g_frame;
  // what the game did to its colors, as of the last frame that wasn't between two areas
  static int8 diff[kNumPals][3];
  const uint16 *now = g_zenv.ppu->cgram, *base = g_areas[g_cur].pal;
  if (!g_moving && g_diff_frame != g_frame) {
    g_diff_frame = g_frame;
    for (int i = 0; i < kNumPals; i++)
      for (int s = 0; s < 3; s++)
        diff[i][s] = (now[i] >> s * 5 & 31) - (base[i] >> s * 5 & 31);
  }
  for (int i = 0; i < kNumPals; i++) {
    int c = 0;
    for (int s = 0; s < 15; s += 5) {
      int v = (a->pal[i] >> s & 31) + diff[i][s / 5];
      c |= (v < 0 ? 0 : v > 31 ? 31 : v) << s;
    }
    p[i] = head == g_cur && !g_moving ? now[i] : c;
  }
  p[0] = now[0];  // goes with what the game adds behind everything, like at the pyramid, not with an area
  return p;
}

void World_NewColors(void) {
  memset(g_live_frame, 0xff, sizeof(g_live_frame));
  g_diff_frame = 0xffffffff;
}

static inline int Mix(int a, int b, int t) {  // t of 256
  int out = 0;
  for (int s = 0; s < 15; s += 5)
    out |= ((a >> s & 31) * (256 - t) + (b >> s & 31) * t + 128) >> 8 << s;
  return out;
}

// Areas also use the same entry for different things. Those are left alone.
static inline int MixArea(const uint16 *p, const uint16 *q, int v, int color, int t) {
  for (int s = 0; s < 15; s += 5)
    if (abs((p[v] >> s & 31) - (q[v] >> s & 31)) > 6)
      return color;
  return Mix(color, q[v], t);
}

// The colors of a tile in the next area: p in this one. The big trees are the same
// everywhere, whatever their colors: those always mix.
static void NextColors(uint16 out[16], const uint16 *p, int base, uint16 trees, const WorldArea *b) {
  const uint16 *q = LivePalette(b), *r = q + (b->tree_pal < 0 ? 0 : b->tree_pal * 16);
  if (b->tree_pal < 0) trees = 0;
  q += base * 16;
  for (int i = 0; i < 16; i++)
    out[i] = trees >> i & 1 ? r[i] : MixArea(p, q, i, p[i], 256);
}

// How much of a neighbor's colors there is |d| pixels from the border.
static inline int BlendAt(int d) {
  return d < kBlend ? 128 - d * 128 / kBlend : 0;
}

// The top right area of the map lies above the clouds, and they end in a straight line
// where the rock of the next areas begins. Close to it they get a border of their own, in
// puffs, and past it that rock goes on, mirrored.
enum { kCloudX = 3584, kCloudY = 512, kCloudDeep = 40, kCloud_Left = 1, kCloud_Below = 2 };

static inline bool IsNearCloudEnd(int wx, int wy) {
  return wx >= kCloudX && wy >= 0 && wy < kCloudY && (wx < kCloudX + kCloudDeep || wy >= kCloudY - kCloudDeep);
}

// Which side the rock at a place comes from, 0 if there is none. |part| is how much of it there is, of 32.
// At the foot of the mountain the tiles have rock of their own, which is not as pale as |r| and |b|.
static int PastClouds(const WorldArea *a, int wx, int wy, int r, int b, int *part) {
  static uint8 depth[512];
  if (!a || (a->area & 0x3f) != 7 || !IsNearCloudEnd(wx, wy)) return 0;
  if (!depth[0]) {
    for (int i = 0; i < 512; i++)
      depth[i] = 31.5f - 15 * fabsf(sinf(i * 0.0736f + 0.5f)) - 6 * fabsf(sinf(i * 0.171f + 1.9f));
  }
  int t = a->map[(wy - a->org_y) >> 3][(wx - a->org_x) >> 3] & 0x1ff;
  bool cloud = a->area & 0x40 ? t == 0x165 || t == 0x175 || (t >= 0x1c5 && t <= 0x1cf) || (t >= 0x12b && t <= 0x12f) || (t >= 0x13b && t <= 0x13d) :
                                t == 0x16f || t == 0x17f || t == 0x1e3 || (t >= 0x1d5 && t <= 0x1df);
  if (!cloud && (t < 0x1d0 || t > 0x1d4 || r < 8 || b * 5 < r * 3)) return 0;
  int dx = wx - kCloudX, dy = kCloudY - 1 - wy;
  int left = depth[wy & 511] - dx, below = depth[wx & 511] - dy;
  if (left <= 0 && below <= 0) return 0;
  *part = IntMin(IntMax(left, below) * 11, 32);
  return dx < dy ? kCloud_Left : kCloud_Below;
}

// Main layer of one line from |x0| on, seen from the screen of the game, whose
// tilemap is only used there and only while it holds nothing but the current area.
static void DrawGround(Ppu *ppu, int x0, int y, int width, PpuZbufType *z, uint16 *rgb, PpuZbufType zhi, PpuZbufType zlo) {
  BgLayer *bg = &ppu->bgLayer[1];
  int wx0 = BG2HOFS_copy2 + ((int16)((bg->hScroll - BG2HOFS_copy2) << 6) >> 6) + x0;
  int wy = BG2VOFS_copy2 + ((int16)((bg->vScroll - BG2VOFS_copy2) << 6) >> 6) + y;
  int animated = animated_tile_vram_addr - 0x2000;
  int frame = (uint16)(animated_tile_data_src - 0xa680) >> 10;
  if (frame > 2) frame = 0;
  const WorldArea *cur = &g_areas[g_cur];
  // between two areas one above the other a color comes out the same all along the line
  static uint16 mixed[kNumPals];
  static uint32 mixed_id[kNumPals], id;
  const uint16 *mixed_of = NULL, *mixed_with = NULL;

  for (int sx = 0; sx < width; ) {
    int wx = wx0 + sx, n = IntMin(8 - (wx & 7), width - sx);
    const WorldArea *a = World_AreaAt(wx, wy);
    PpuZbufType *d = z + sx;
    uint16 *c = rgb + sx;
    if (!a) {
      for (int i = 0; i < n; i++)
        d[i] = 0x500, c[i] = 0;
      sx += n;
      continue;
    }
    int lx = wx - a->org_x, ly = wy - a->org_y, size = a->tiles * 8;
    uint32 e = a->map[ly >> 3][lx >> 3];
    bool live = false;
    if (a == cur && !g_moving && sx + n > -x0 && sx < 256 - x0 && y >= 0 && y <= 240) {
      e = ppu->vram[(bg->tilemapAdr + ((wx & 0x100) << 2) + ((wy & 0x100) << 3) + ((wy >> 3 & 31) << 5) + (wx >> 3 & 31)) & 0x7fff];
      live = true;
    }
    int t = (e & 0x3ff) * 16, row = e & 0x8000 ? 7 - (ly & 7) : ly & 7;
    const uint16 *src = live || t >= 0x2000 ? &ppu->vram[(bg->tileAdr + t) & 0x7fff] : &a->gfx[t];
    if (!live && t >= animated && t < animated + 0x200)
      src = &a->moving[frame][t - animated];
    uint32 bits = src[row] | (uint32)src[row + 8] << 16;
    int base = (e & 0x2000 ? zhi : zlo) + (e >> 10 & 7) * 16;

    // the colors of the screens around mix in close to the borders
    const uint16 *pal = LivePalette(a), *pal_h = NULL, *pal_v = NULL, *pal_d = NULL;
    int cx = wx & 511, cy = wy & 511;
    bool west = cx < 256;
    int x2 = west ? wx - cx - 1 : wx - cx + 512, y2 = cy < 256 ? wy - cy - 1 : wy - cy + 512;
    int tv = BlendAt(cy < 256 ? cy : 511 - cy);
    bool near_h = (west ? cx : 512 - cx - n) < kBlend;
    const WorldArea *bh = near_h ? World_AreaAt(x2, wy) : NULL, *bv = tv ? World_AreaAt(wx, y2) : NULL;
    const WorldArea *bd = near_h && tv ? World_AreaAt(x2, y2) : NULL;
    if (bh) pal_h = LivePalette(bh);
    if (bv) pal_v = LivePalette(bv);
    if (bd) pal_d = LivePalette(bd);
    if (bh == a && (!tv || (bv == a && bd == a)))
      pal_h = pal_d = NULL;
    if (bv == a && !pal_h)
      pal_v = NULL;
    if (pal_v && !pal_h && (pal != mixed_of || pal_v != mixed_with))
      mixed_of = pal, mixed_with = pal_v, id++;

    for (int i = 0; i < n; i++, sx++) {
      int px = (wx & 7) + i, k = e & 0x4000 ? px : 7 - px;
      uint32 w = bits >> k;
      int p = (w & 1) | (w >> 7 & 2) | (w >> 14 & 4) | (w >> 21 & 8);
      int v = p ? base + p : 0x500;
      d[i] = v;
      v &= 0x7f;
      int color = pal[v];
      if (pal_v && !pal_h) {
        if (mixed_id[v] != id) mixed_id[v] = id, mixed[v] = Mix(color, MixArea(pal, pal_v, v, color, 256), tv);
        color = mixed[v];
      } else if (pal_h) {
        int own = color, th = BlendAt(west ? cx + i : 511 - cx - i);
        if (th) color = MixArea(pal, pal_h, v, own, th);
        if (pal_v) {
          int color2 = MixArea(pal, pal_v, v, own, 256);
          if (th && pal_d) color2 = Mix(color2, MixArea(pal, pal_d, v, own, 256), th);
          color = Mix(color, color2, tv);
        }
      }
      if (!p && a != cur && IsMountain(a->area & 0x3f))
        color = a->area & 0x40 ? 0x18c6 : 0x7fff;
      c[i] = color;
    }
  }

  const WorldArea *a = wx0 + width > kCloudX && wy >= 0 && wy < kCloudY ? World_AreaAt(IntMax(wx0, kCloudX), wy) : NULL;
  if (!a || (a->area & 0x3f) != 7) return;
  int from = IntMax(kCloudX - wx0, 0), to = wy >= kCloudY - kCloudDeep ? width : IntMin(kCloudX + kCloudDeep - wx0, width);
  PpuZbufType side_z[kCloudDeep], below_z[1024];
  uint16 side[kCloudDeep], below[1024];
  bool has_side = false, has_below = false;
  for (int sx = from; sx < to && sx < 1024; sx++) {
    int part, wx = wx0 + sx, way = PastClouds(a, wx, wy, rgb[sx] & 31, rgb[sx] >> 10 & 31, &part);
    if (!way) continue;
    if (way == kCloud_Left) {
      if (!World_AreaAt(kCloudX - 1, wy)) continue;
      if (!has_side) DrawGround(ppu, x0 + kCloudX - kCloudDeep - wx0, y, kCloudDeep, side_z, side, zhi, zlo), has_side = true;
      int at = kCloudDeep - 1 - (wx - kCloudX);
      rgb[sx] = Mix(rgb[sx], side[at], part * 8), z[sx] = side_z[at];
    } else {
      if (!World_AreaAt(wx, kCloudY)) continue;
      if (!has_below) DrawGround(ppu, x0, y + 2 * kCloudY - 1 - 2 * wy, IntMin(width, 1024), below_z, below, zhi, zlo), has_below = true;
      rgb[sx] = Mix(rgb[sx], below[sx], part * 8), z[sx] = below_z[sx];
    }
  }
}

// Pieces of those who stand still, where they are on the screen of the game.
typedef struct SeenPiece {
  int16 x, y;
  const WorldPiece *from;
  uint8 colors;  // index into g_seen_colors
} SeenPiece;
static SeenPiece g_seen[1024];
static int g_num_seen;
static uint16 g_seen_colors[16][128];

// Those within a part of the screen. |all|: also the ones of the game that are drawn
// from here because its own pieces are cut off at the edge of its screen.
static void FindSeen(int x0, int y0, int x1, int y1, bool all) {
  const WorldArea *a;
  int colors = 0;
  g_num_seen = 0;
  for (int h = 0; (a = World_FiguresAt(h)) != NULL && colors < countof(g_seen_colors); h++) {
    int ax = a->org_x - BG2HOFS_copy2, ay = a->org_y - BG2VOFS_copy2, size = a->tiles * 8 + 64;
    if (ax - 64 > x1 || ay - 64 > y1 || ax + size < x0 || ay + size < y0) continue;
    int before = g_num_seen;
    for (int i = 0; i < a->num_pieces && g_num_seen < countof(g_seen); i++) {
      const WorldPiece *q = &a->pieces[i];
      const WorldFigure *f = &a->figures[q->who];
      int x = q->x - BG2HOFS_copy2, y = q->y - BG2VOFS_copy2;
      if ((f->active && !(all && f->apart)) || f->gone || x >= x1 || y >= y1 || x + q->size <= x0 || y + q->size <= y0) continue;
      g_seen[g_num_seen++] = (SeenPiece){ x, y, q, colors };
    }
    if (g_num_seen != before) memcpy(g_seen_colors[colors++], World_SpriteColors(a), sizeof(g_seen_colors[0]));
  }
}

// Puts them on a line of the ground, below the treetops and the like. |row| is counted as
// the sprites are, one less than for the layers.
static void DrawSeen(int x0, int row, int width, PpuZbufType *z, uint16 *rgb, PpuZbufType zhi, PpuZbufType zlo) {
  for (int i = g_num_seen - 1; i >= 0; i--) {  // the first ones are in front
    const SeenPiece *q = &g_seen[i];
    int py = row - q->y, size = q->from->size;
    if ((uint)py >= (uint)size) continue;
    const uint8 *px = &q->from->px[py * 16];
    for (int j = IntMax(0, x0 - q->x), e = IntMin(size, x0 + width - q->x); j < e; j++) {
      int at = q->x + j - x0;
      if (!px[j] || (z[at] & 0xff00) == (zhi & 0xff00)) continue;
      z[at] = zlo | 1, rgb[at] = g_seen_colors[q->colors][px[j] & 0x7f];
    }
  }
}

// How far the rain and such were shifted when the game drew a line.
typedef struct LineState { uint16 h, v; } LineState;
static LineState g_lines[241];
static bool g_zoomed;  // the flat game is being drawn from another distance

static void DrawLine(Ppu *ppu, int y, PpuZbufType *z, uint16 *rgb, PpuZbufType zhi, PpuZbufType zlo) {
  int extra = ppu->extraLeftRight, left = kPpuExtraLeftRight - extra, width = 256 + extra * 2;
  DrawGround(ppu, -extra, y, width, z + left, rgb + left, zhi, zlo);
  if (g_num_seen) DrawSeen(-extra, y - 1, width, z + left, rgb + left, zhi, zlo);
  if (!g_zoomed || y < 1 || y > 240) return;
  LineState *l = &g_lines[y];
  l->h = ppu->bgLayer[0].hScroll, l->v = ppu->bgLayer[0].vScroll;
}

// ---------------------------------------------------------------- the flat game from further away

enum { kFlatW = 816, kFlatH = 492, kHudH = 240 };
static uint32 g_flat_px[kFlatW * kFlatH], g_hud_px[256 * kHudH];
static uint16 g_flat_obj[kFlatW * kFlatH];
static WorldZoomView g_view;
static bool g_has_view;
static float g_center_x, g_center_y;  // of the screen of the game in it

// What is seen, from the corner of the screen of the game.
static void ViewRect(const Ppu *ppu, int height, float zoom, float *x0, float *y0, float *w, float *h) {
  *w = (256 + ppu->extraLeftRight * 2) * zoom, *h = height * zoom;
  *x0 = 128 - *w * 0.5f, *y0 = (height - *h) * 0.5f;
  // not past the end of the world, except for what the game itself shows of that, which goes away by and by
  float keep = zoom < 1 ? 1 : fmaxf(0, 1 - (zoom - 1) * 2);
  float *at[2] = { x0, y0 }, size[2] = { *w, *h }, base[2] = { BG2HOFS_copy2, BG2VOFS_copy2 + 1 };
  for (int i = 0; i < 2; i++) {
    float from = base[i] + *at[i], past = from + size[i] - kWorldSize, more = size[i] * (1 - 1 / zoom) * 0.5f;
    if (from < 0) *at[i] += fmaxf(0, -from - fmaxf(0, -from - more) * keep);
    else if (past > 0) *at[i] -= fmaxf(0, past - fmaxf(0, past - more) * keep);
  }
}

// The sprites of the game, the first ones in front.
static void DrawObjects(const Ppu *ppu, int bx, int by, int w, int h) {
  static const uint8 kSizes[8][2] = { {8, 16}, {8, 32}, {8, 64}, {16, 32}, {16, 64}, {32, 64}, {16, 32}, {16, 32} };
  memset(g_flat_obj, 0, sizeof(uint16) * kFlatW * h);
  if (!(ppu->screenEnabled[0] & 16)) return;
  for (int i = 0; i < 128; i++) {
    int pos = ppu->oam[i * 2], e = ppu->oam[i * 2 + 1], ext = ppu->oam[0x100 + (i >> 3)] >> (i & 7) * 2;
    int x = (pos & 0xff) + (ext & 1) * 256, y = pos >> 8, size = kSizes[ppu->objSize][ext >> 1 & 1];
    int slot = g_oam_owners.who[i] - kOwner_Sprite;
    if (y == 0xf0 || (slot >= 0 && slot < 16 && World_IsApart(slot))) continue;
    if (x >= 256 + ppu->extraLeftRight) x -= 512;
    if (y > 0xf0) y -= 256;
    int adr = e & 0x100 ? ppu->objTileAdr2 : ppu->objTileAdr1;
    int v = 0x80 + ((e & 0xe00) >> 9) * 16 + (((e >> 12 & 3) * 4 + 2) << 12) + (e & 0x800 ? 0x400 : 0x600);
    for (int py = IntMax(0, by - y), ye = IntMin(size, by + h - y); py < ye; py++) {
      int sy = e & 0x8000 ? size - 1 - py : py;
      uint16 *d = &g_flat_obj[(y + py - by) * kFlatW + x - bx];
      for (int px = IntMax(0, bx - x), xe = IntMin(size, bx + w - x); px < xe; px++) {
        if (d[px]) continue;
        int sx = e & 0x4000 ? size - 1 - px : px;
        int t = ((e >> 4 & 15) + (sy >> 3) & 15) << 4 | ((e & 15) + (sx >> 3) & 15);
        const uint16 *src = &ppu->vram[(adr + t * 16 + (sy & 7)) & 0x7fff];
        uint32 bits = (src[0] | (uint32)src[8] << 16) >> (7 - (sx & 7));
        int p = (bits & 1) | (bits >> 7 & 2) | (bits >> 14 & 4) | (bits >> 21 & 8);
        if (p) d[px] = v + p;
      }
    }
  }
}

// Rain, fog and the tops of the woods, which repeat.
static void DrawOverlay(const Ppu *ppu, int x, int y, int w, PpuZbufType *z) {
  const BgLayer *bg = &ppu->bgLayer[0];
  int map = bg->tilemapAdr + ((y >> 3 & 31) << 5) + (y & 0x100 && bg->tilemapHigher ? bg->tilemapWider ? 0x800 : 0x400 : 0);
  for (int i = 0; i < w; ) {
    int wx = x + i, n = IntMin(8 - (wx & 7), w - i);
    int e = ppu->vram[(map + (wx >> 3 & 31) + (wx & 0x100 && bg->tilemapWider ? 0x400 : 0)) & 0x7fff];
    const uint16 *src = &ppu->vram[(bg->tileAdr + (e & 0x3ff) * 16 + (e & 0x8000 ? 7 - (y & 7) : y & 7)) & 0x7fff];
    uint32 plane = src[0] | (uint32)src[8] << 16;
    int v = (e & 0x2000 ? 0xc000 : 0x8000) + (e >> 10 & 7) * 16;
    if (!plane) memset(z + i, 0, n * sizeof(*z));
    else for (int j = 0; j < n; j++) {
      uint32 bits = plane >> (e & 0x4000 ? (wx & 7) + j : 7 - (wx & 7) - j);
      int p = (bits & 1) | (bits >> 7 & 2) | (bits >> 14 & 4) | (bits >> 21 & 8);
      z[i + j] = p ? v + p : 0;
    }
    i += n;
  }
}

static uint8 g_bright[2][64];  // by level of a color, and the same where two layers are mixed

// Hearts, texts and the menu stay as large as they are.
static void DrawHud(const Ppu *ppu, int height) {
  const BgLayer *bg = &ppu->bgLayer[2];
  memset(g_hud_px, 0, sizeof(g_hud_px));
  if (!(ppu->screenEnabled[0] & 4) || ppu->forcedBlank) return;
  for (int r = 0; r < height; r++) {
    int y = bg->vScroll + r + 1;
    for (int c = 0; c < 256; c++) {
      int x = bg->hScroll + c;
      int map = (y >> 3 & 31) * 32 + (x >> 3 & 31) + (x & 0x100 && bg->tilemapWider ? 0x400 : 0) +
                (y & 0x100 && bg->tilemapHigher ? bg->tilemapWider ? 0x800 : 0x400 : 0);
      int e = ppu->vram[(bg->tilemapAdr + map) & 0x7fff];
      if (!(e & 0x2000)) continue;  // behind everything
      int w = ppu->vram[(bg->tileAdr + (e & 0x3ff) * 8 + (e & 0x8000 ? 7 - (y & 7) : y & 7)) & 0x7fff] >> (e & 0x4000 ? x & 7 : 7 - (x & 7));
      int p = (w & 1) | (w >> 7 & 2);
      if (!p) continue;
      int color = ppu->cgram[(e >> 10 & 7) * 4 + p];
      g_hud_px[r * 256 + c] = 0xff000000 | g_bright[0][color & 31] << 16 | g_bright[0][color >> 5 & 31] << 8 | g_bright[0][color >> 10 & 31];
    }
  }
}

static void SetBrightness(const Ppu *ppu) {
  // doors: as in the 3d view the picture fades, the circle of the game is for its own screen
  int level = (main_module_index == 15 || main_module_index == 16) && ppu->screenWindowed[0] & 2 && ppu->windowsel & 0x20 ? IntMin(spotlight_var1, 126) : 126;
  for (int i = 0; i < 64; i++) {
    g_bright[0][i] = ppu->brightnessMult[IntMin(i, 62)] * level / 126;
    g_bright[1][i] = (ppu->halfColor ? ppu->brightnessMultHalf[i] : ppu->brightnessMult[IntMin(i, 62)]) * level / 126;
  }
}

// The same as the ppu does, for a larger piece of the world.
static void DrawFlat(Ppu *ppu, int height, float zoom) {
  float x0, y0, vw, vh;
  ViewRect(ppu, height, zoom, &x0, &y0, &vw, &vh);
  int bx = (int)floorf(x0) - 1, by = (int)floorf(y0) - 1;  // and one more around, to blend with
  int w = IntMin((int)ceilf(x0 + vw) + 1 - bx, kFlatW), h = IntMin((int)ceilf(y0 + vh) + 1 - by, kFlatH);
  g_view.width = w, g_view.height = h;
  g_view.x0 = x0 - bx, g_view.y0 = y0 - by, g_view.x1 = g_view.x0 + vw, g_view.y1 = g_view.y0 + vh;
  g_center_x = 128 - bx, g_center_y = height * 0.5f - by;
  if (ppu->forcedBlank) {
    memset(g_flat_px, 0, sizeof(g_flat_px));
    return;
  }
  FindSeen(bx, by, bx + w, by + h, true);
  DrawObjects(ppu, bx, by, w, h);
  int mosaic = ppu->mosaicEnabled & 2 ? IntMax(ppu->mosaicSize, 1) : 1;
  bool over = ppu->screenEnabled[0] & 1;
  bool sub = ppu->preventMathMode != 3 && ppu->addSubscreen && ppu->mathEnabled && ppu->screenEnabled[1] & 1;
  int fixed = ppu->fixedColorR | ppu->fixedColorG << 5 | ppu->fixedColorB << 10;
  int clip = ppu->clipMode & 1 ? 0 : 31, math = ppu->preventMathMode & 1 ? 0 : ppu->mathEnabled;  // no window
  for (int r = 0; r < h; r++) {
    static PpuZbufType z[kFlatW], o[kFlatW];
    static uint16 rgb[kFlatW];
    int row = r + by, line = IntMin(IntMax(row + 1, 1), height);
    uint32 *dst = &g_flat_px[r * kFlatW];
    if (ppu->screenEnabled[0] & 2) {
      int m = row - (row % mosaic + mosaic) % mosaic;
      DrawGround(ppu, bx, m + 1, w, z, rgb, 0xb100, 0x7100);
      DrawSeen(bx, m, w, z, rgb, 0xb100, 0x7100);
      if (mosaic > 1)
        for (int i = w - 1, j; i >= 0; i--) j = IntMax(i - ((i + bx) % mosaic + mosaic) % mosaic, 0), z[i] = z[j], rgb[i] = rgb[j];
    } else {
      for (int i = 0; i < w; i++) z[i] = 0x500, rgb[i] = ppu->cgram[0];
    }
    if (over | sub) DrawOverlay(ppu, g_lines[line].h + bx, g_lines[line].v + row + 1, w, o);
    const uint16 *obj = &g_flat_obj[r * kFlatW];
    for (int i = 0; i < w; i++) {
      int v = z[i], color = rgb[i];
      if (over && o[i] > v) v = o[i], color = ppu->cgram[v & 0xff];
      if (obj[i] > v) v = obj[i], color = ppu->cgram[v & 0xff];
      int cr = color & clip, cg = color >> 5 & clip, cb = color >> 10 & clip;
      const uint8 *map = g_bright[0];
      if (math >> (v >> 8 & 15) & 1) {
        int c2 = fixed;
        if (!ppu->addSubscreen) map = g_bright[1];
        else if (sub && o[i]) c2 = ppu->cgram[o[i] & 0xff], map = g_bright[1];
        int r2 = c2 & 31, g2 = c2 >> 5 & 31, b2 = c2 >> 10 & 31;
        if (ppu->subtractColor) cr = IntMax(cr - r2, 0), cg = IntMax(cg - g2, 0), cb = IntMax(cb - b2, 0);
        else cr += r2, cg += g2, cb += b2;
      }
      dst[i] = map[cb] | map[cg] << 8 | map[cr] << 16;
    }
  }
}

// After the lines of a frame: the larger picture, if that is what is wanted.
void World_EndFrame(Ppu *ppu, uint32 render_flags) {
  int height = render_flags & kPpuRenderFlags_Height240 ? 240 : 224;
  bool had = g_has_view;
  float zoom = Room3D_FlatZoom();
  g_has_view = false;
  Room3D_StepFlatZoom(g_wide, !ppu->brightness || ppu->forcedBlank || player_is_indoors);
  if (zoom == 1 || Room3D_IsOn()) return;
  SetBrightness(ppu);
  DrawHud(ppu, height);
  if (g_zoomed) {
    DrawFlat(ppu, height, zoom);
  } else {
    // something begins that has no world around it: the last picture of that comes closer
    if (!had || !ppu->brightness || ppu->forcedBlank || player_is_indoors || ppu->mode != 1) return;
    float cx = (g_view.x0 + g_view.x1) * 0.5f, cy = (g_view.y0 + g_view.y1) * 0.5f;
    cx += (g_center_x - cx) * 0.3f, cy += (g_center_y - cy) * 0.3f;
    float vw = (256 + ppu->extraLeftRight * 2) * zoom * 0.5f, vh = height * zoom * 0.5f;
    g_view.x0 = cx - vw, g_view.x1 = cx + vw, g_view.y0 = cy - vh, g_view.y1 = cy + vh;
  }
  g_view.px = g_flat_px, g_view.stride = kFlatW, g_view.max_height = kFlatH;
  g_view.hud = g_hud_px, g_view.hud_height = kHudH;
  g_view.screen_width = 256 + ppu->extraLeftRight * 2, g_view.screen_height = height;
  g_has_view = true;
}

const WorldZoomView *World_ZoomView(void) { return g_has_view ? &g_view : NULL; }

// ---------------------------------------------------------------- heights

// The drawings show the ground from the south and from above at once: what is
// h higher appears h further up. The face of a cliff thus tells how high it is.
// Every tile of a cliff gets a slope; the heights are those that agree best
// with all of them.
enum { kW = kWorldTiles };

typedef struct Level {
  int n;
  float *x, *b, *r, *right, *down, *diag;  // unknowns, right side, weights to the next one
} Level;

static float g_height[2][kW * kW];
static uint16 g_grid[2][kW * kW];
static uint8 g_grid_head[2][kW * kW];
static uint8 g_tile_attr[512];
static SDL_atomic_t g_heights_ready;

// The castle is drawn like a cliff: walls from the front and from the side.
static bool IsCastleWall(int t, float *gx, float *gy) {
  static const uint16 kFront[] = { 0x171, 0x131, 0x148, 0x149, 0x168, 0x169, 0x158, 0x159, 0x154, 0x117, 0x127, 0x160,
    0x17b, 0x107, 0x177, 0x153, 0x179, 0x176, 0x109, 0x108, 0x110, 0x120, 0x134, 0x170, 0x17a, 0x12b };
  *gx = *gy = 0;
  if (t == 0x111 || t == 0x112) return *gx = 3, true;
  for (int i = 0; i < countof(kFront); i++)
    if (kFront[i] == t) return *gy = -1, true;
  return false;
}

static bool IsCastle(int area, int t) {
  return area == 0x1b && t >= 0x100 && t < 0x180 && t != 0x106 && t != 0x116 && t != 0x126 && t != 0x136 &&
         t != 0x137 && t != 0x138 && t != 0x139 && t != 0x14e && t != 0x15e && t != 0x13b;
}

// The lost woods have tiles of their own: undergrowth and fallen trunks to walk
// on, the edges of the big trees, and round bushes.
static int WoodsKind(int t) {
  static const uint16 kTree[] = { 0x108, 0x15a, 0x15b, 0x16a, 0x16b, 0x17a, 0x17b, 0x145, 0x146, 0x147, 0x155 };
  static const uint16 kBush[] = { 0x106, 0x144, 0x116, 0x126, 0x136, 0x137, 0x118, 0x171, 0x142, 0x143, 0x152, 0x14b, 0x162, 0x163, 0x109, 0x119 };
  for (int i = 0; i < countof(kTree); i++) if (kTree[i] == t) return kWorldTree;
  for (int i = 0; i < countof(kBush); i++) if (kBush[i] == t) return kWorldRock;
  return 0;
}

// The Skull Woods use the same numbers for something else: tall grass with an edge
// all around, skulls, and rib cages to walk through.
static int SkullWoodsKind(int t) {
  static const uint16 kTree[] = { 0x112, 0x113, 0x168, 0x169, 0x178, 0x179, 0x142, 0x143, 0x105, 0x144, 0x106, 0x126 };
  static const uint16 kRibs[] = { 0x150, 0x160, 0x100, 0x13f, 0x10e, 0x11e, 0x11f, 0x16b, 0x10f };
  static const uint16 kSkull[] = { 0x12d, 0x120, 0x101, 0x141, 0x111, 0x151, 0x14d, 0x131, 0x121, 0x161, 0x110, 0x12e,
    0x114, 0x115, 0x12a, 0x12b, 0x124, 0x125, 0x156, 0x157, 0x134, 0x135, 0x166, 0x167, 0x122, 0x123, 0x176, 0x177,
    0x132, 0x133, 0x116, 0x17a, 0x146, 0x147, 0x16d };
  for (int i = 0; i < countof(kTree); i++) if (kTree[i] == t) return kWorldTree;
  for (int i = 0; i < countof(kRibs); i++) if (kRibs[i] == t) return kWorldRibs;
  for (int i = 0; i < countof(kSkull); i++) if (kSkull[i] == t) return kWorldHouse;
  return 0;
}

// The houses in ruins of the dark world, drawn with numbers that are something else in other places.
static bool IsRuin(int t) {
  static const uint16 kRuin[] = { 0x10d, 0x11d, 0x11e, 0x12d, 0x13b, 0x13d, 0x143, 0x144, 0x163, 0x166, 0x16a, 0x173, 0x17a, 0x17c, 0x17d };
  for (int i = 0; i < countof(kRuin); i++) if (kRuin[i] == t) return true;
  return false;
}

// The big stone faces of the desert, with their stairs, and the sanctuary. -1: none of them.
static int LandmarkKind(int t, int head, bool solid) {
  static const uint16 kStairs[] = { 0x144, 0x147, 0x154, 0x16a, 0x17a };
  static const uint16 kFace[] = { 0x100, 0x101, 0x110, 0x111, 0x120, 0x121, 0x134, 0x135, 0x143, 0x145, 0x146, 0x148, 0x149, 0x14a,
    0x14c, 0x14d, 0x14e, 0x155, 0x157, 0x158, 0x159, 0x15a, 0x15b, 0x15c, 0x15d, 0x15e, 0x167, 0x168, 0x169, 0x16b, 0x16f, 0x175,
    0x176, 0x177, 0x178, 0x179, 0x17b, 0x17f };
  static const uint16 kGraves[] = { 0x107, 0x117, 0x127, 0x108, 0x118, 0x128, 0x144, 0x154, 0x174 };
  if (head == 0x30) {
    for (int i = 0; i < countof(kStairs); i++) if (kStairs[i] == t) return 0;
    for (int i = 0; i < countof(kFace); i++) if (kFace[i] == t) return kWorldHouse;
  } else if (head == 0x13 && (solid || t == 0x10c || t == 0x11c)) {  // and its steps
    for (int i = 0; i < countof(kGraves); i++) if (kGraves[i] == t) return -1;
    return kWorldHouse;
  } else if (head == 3 && (t == 0x10a || t == 0x11a || t == 0x12a || t == 0x13a || t == 0x11b || t == 0x12e)) {
    return kWorldBlock;  // the tower, with the tops of its turrets and its stairs
  }
  return -1;
}

static int SkullWoodsSlope(int t, float *x, float *y) {
  if (t == 0x139) *y = -1;                                             // the edge of the grass, from the front
  else if (t == 0x107) *y = 1;                                         // from the back
  else if (t == 0x108 || t == 0x118) *x = 1;                           // from the side
  else if (t == 0x128 || t == 0x138) *x = *y = 0.5f;
  else if (t == 0x14c || t == 0x12c || t == 0x119) *x = 0.5f, *y = -0.5f;
  else return t >= 0x40 && SkullWoodsKind(t) ? 2 : 0;
  return 1;
}

static bool IsMountain(int head) { return head == 3 || head == 5 || head == 7; }

// Whether the area gives this number to the dark rock below the usual cliffs.
static bool IsDeepRock(int t, int head) {
  return IsMountain(head) && ((t >= 0x148 && t <= 0x14a) || t == 0x158 || t == 0x159 ||
                              t == 0x168 || t == 0x169 || t == 0x178 || t == 0x179);
}

// The rock below the ledges of the mountain, where there is a cave.
static bool IsLedgeFoot(int t, int head) {
  return IsMountain(head) && ((t >= 0x107 && t <= 0x109) || (t >= 0x117 && t <= 0x119) || t == 0x122);
}

// Slope of a cliff tile to the right and down, in heights of a tile. Returns
// 0: plain ground, 1: part of a cliff, 2: unknown, follows what is around.
static int TileSlope(uint16 e, int head, float *gx, float *gy) {
  int t = e & 0x1ff, col = t & 15, row = t >> 4, at = g_tile_attr[t], kind = 1;
  float x = 0, y = 0;
  if (head == 0x40 && (t < 0x40 || (t >= 0x100 && t < 0x180))) kind = SkullWoodsSlope(t, &x, &y);
  else if (row >= 4 && row <= 7 && col < 2) y = -1;                       // seen from the front
  else if (t == 0xb0 || t == 0xb1 || t == 0x88 || t == 0x89) y = -1;
  else if (row >= 4 && row <= 7 && col < 4) x = y = -1;              // front, diagonal
  else if (t == 0xa0 || t == 0xa1) x = y = -0.5f;
  else if ((row == 6 || row == 7) && col >= 4 && col <= 6) x = -1;   // from the side
  else if (t == 0x80 || t == 0x81 || t == 0x90 || t == 0x91 || t == 0x4c) y = 1;  // back
  else if (t == 0x44 || t == 0x45 || t == 0x54 || t == 0x55) x = -0.8f, y = 0.8f;
  else if (t == 0x46 || t == 0x56 || t == 0x4d) x = -0.4f, y = 0.4f;
  else if (IsDeepRock(t, head & 63) || IsLedgeFoot(t, head & 63)) y = -1;
  else if (IsCastle(head, t)) kind = IsCastleWall(t, &x, &y);
  else if (t == 0x47 || t == 0x57 || t == 0x48 || t == 0x58 || t == 0x5e || t == 0x5f || t == 0x6e || t == 0x6f ||
           t == 0x67 || t == 0x68 || t == 0x77 || t == 0x4a || t == 0x4b || t == 0x7e || t == 0x7f || t == 0x9a ||
           t == 0x99 || t == 0x8a || t == 0xa9 || at == 0x22 || (t >= 0x1c0 && at == 2)) kind = 2;
  else kind = 0;
  *gx = e & 0x4000 ? -x : x, *gy = e & 0x8000 ? -y : y;
  return kind;
}

static bool BlocksWay(int at) {
  return at != 0 && at != 9 && at != 0x40 && at != 0x48 && at != 0x46 && at != 0x27 && !(at >= 0x50 && at <= 0x57);
}

static void Smooth(Level *l, int from, int to, int step) {
  int n = l->n;
  for (int i = from; i != to; i += step) {
    int x = i % n, y = i / n;
    float s = l->b[i];
    if (x) s += l->right[i - 1] * l->x[i - 1];
    if (x < n - 1) s += l->right[i] * l->x[i + 1];
    if (y) s += l->down[i - n] * l->x[i - n];
    if (y < n - 1) s += l->down[i] * l->x[i + n];
    l->x[i] = s / l->diag[i];
  }
}

// r = b - A x
static void Residual(const Level *l, const float *v, const float *b, float *r) {
  int n = l->n;
  for (int y = 0, i = 0; y < n; y++) {
    for (int x = 0; x < n; x++, i++) {
      float s = -l->diag[i] * v[i];
      if (x) s += l->right[i - 1] * v[i - 1];
      if (x < n - 1) s += l->right[i] * v[i + 1];
      if (y) s += l->down[i - n] * v[i - n];
      if (y < n - 1) s += l->down[i] * v[i + n];
      r[i] = (b ? b[i] : 0) + s;
    }
  }
}

static void Cycle(Level *l, int count) {
  int n = l->n, total = n * n;
  memset(l->x, 0, total * sizeof(float));
  Smooth(l, 0, total, 1);
  if (count > 1) {
    Level *c = l + 1;
    Residual(l, l->x, l->b, l->r);
    memset(c->b, 0, c->n * c->n * sizeof(float));
    for (int i = 0; i < total; i++)
      c->b[(i / n >> 1) * c->n + (i % n >> 1)] += l->r[i];
    Cycle(c, count - 1);
    for (int i = 0; i < total; i++)
      l->x[i] += c->x[(i / n >> 1) * c->n + (i % n >> 1)] * 1.5f;
  } else {
    for (int i = 0; i < 20; i++) Smooth(l, 0, total, 1), Smooth(l, total - 1, -1, -1);
  }
  Smooth(l, total - 1, -1, -1);
}

static double Dot(const float *a, const float *b) {
  double s = 0;
  for (int i = 0; i < kW * kW; i++) s += a[i] * b[i];
  return s;
}

enum { kMaxSeams = 48 };
static WorldSeam g_seams[2][kMaxSeams];
static int g_num_seams[2];

// What a tile is, as far as it has to go on in the next area.
static int SeamClass(uint16 e, int kind) {
  int t = e & 0x1ff, at = g_tile_attr[t];
  if (t < 0x40 || (t >= 0xc0 && t < 0x1c0 && BlocksWay(at))) return 0;  // things
  return kind == 1 ? 1 : at == 8 ? 2 : t >= 0x1c0 && kind == 2 ? 3 : 4;
}

static void FindSeams(int world, const uint8 *kind) {
  const uint16 *grid = g_grid[world];
  const uint8 *head = g_grid_head[world];
  int n = 0;
  for (int across = 0; across < 2; across++) {
    int along = across ? 1 : kW, over = across ? kW : 1;
    for (int line = 64; line < kW; line += 64) {
      uint8 a[kW], b[kW];
      const int first = (line - 1) * over;
      for (int k = 0; k < kW; k++) {
        int i = first + k * along, j = i + over;
        a[k] = SeamClass(grid[i], kind[i]), b[k] = SeamClass(grid[j], kind[j]);
        if (head[i] == head[j]) a[k] = b[k] = 0;
      }
      for (int k = 4; k < kW - 4; k++) {
        if (a[k] == b[k] || !a[k] || !b[k]) continue;
        int end = k, best = 0;
        while (end + 2 < kW - 4 && end - k < 14 && (a[end + 1] != b[end + 1] || a[end + 2] != b[end + 2]) && a[end + 1] && b[end + 1]) end++;
        for (int s = -2; s <= 2 && !best; s += 4) {  // a single tile is not seen
          bool fits = end - k + 1 >= abs(s), edge = false;
          // what comes before goes on for longer on one side, and from there on both are the same
          for (int m = k; m < k + abs(s) && fits; m++) fits = s > 0 ? b[m] == a[k - 1] : a[m] == b[k - 1];
          for (int m = IntMax(k, k + s - 1); m <= end + 1 && fits; m++) {
            int c = (m - s) >> 6 == k >> 6 ? a[m - s] : 0, d = m >> 6 == k >> 6 ? b[m] : 0;
            if (c && d) fits = c == d, edge |= c == 1 || c == 3;
          }
          if (fits && edge) best = s;
        }
        // not across the corner where four areas meet
        if (best && k >> 6 == end >> 6 && n < kMaxSeams)
        {
          bool held = true;  // a cliff whose other edge fits; its tiles repeat every two
          for (int m = k - 3; m < k; m++) {
            int i = first + m * along;
            held &= a[m] && a[m] == b[m] && grid[i] == grid[i + 2 * over];
          }
          g_seams[world][n++] = (WorldSeam){ across, best, line, k, end + 1, held };
        }
        k = end + abs(best);
      }
    }
  }
  g_num_seams[world] = n;
  SDL_Log("world: %d seams in %d", n, world);
}

const WorldSeam *World_Seams(int *count) {
  *count = g_num_seams[g_dark > 0];
  return g_seams[g_dark > 0];
}

// Whether a river or a cliff goes on from one area to the next.
static bool GoesOn(const uint16 *grid, const uint8 *kind, const float *gx, const float *gy, int i, int j) {
  if (kind[i] == 1 && kind[j] == 1) return gx[i] == gx[j] && gy[i] == gy[j];
  return g_tile_attr[grid[i] & 0x1ff] == 8 && g_tile_attr[grid[j] & 0x1ff] == 8;
}

// Where two areas don't fit together some tiles are drawn as others that are near. Nothing but the drawing changes.
// East of the village the river is four tiles wider above the line between two areas than below it, and the
// cliff beside it ends there as if cut. Farther up it gets narrow by as much, little by little: that is
// drawn here once more. Below the line, where nobody gets to: above it Link can swim.
// The others are cliffs whose edge the map leaves out because of the trees in front of it.
bool World_MendedFrom(int dark, int tx, int ty, int *from_x, int *from_y) {
  static const struct { uint8 worlds; uint16 x0, x1, y0, y1, row; } kEdges[] = {
    {1, 134, 137, 248, 256, 242}, {3, 182, 184, 246, 256, 244}, {3, 274, 275, 128, 136, 134}, {3, 301, 302, 128, 136, 134},
  };
  for (int i = 0; i < countof(kEdges); i++) {
    if (!(kEdges[i].worlds >> dark & 1) || tx < kEdges[i].x0 || tx >= kEdges[i].x1 || ty < kEdges[i].y0 || ty >= kEdges[i].y1) continue;
    *from_x = tx, *from_y = kEdges[i].row + (ty & 1);  // they repeat every two rows
    return true;
  }
  if (dark || tx < 126 || tx >= 137 || ty < 256 || ty >= 260) return false;
  *from_x = tx + 4, *from_y = ty - 18;
  return true;
}

static void SolveHeights(int world, Level *lv, int count, float *mem) {
  enum { N = kW * kW };
  const uint16 *grid = g_grid[world];
  const uint8 *head = g_grid_head[world];
  float *gx = mem, *gy = mem + N, *p = mem + 2 * N, *q = mem + 3 * N, *h = g_height[world];
  uint8 *kind = (uint8 *)(mem + 4 * N);
  for (int i = 0; i < N; i++)
    kind[i] = TileSlope(grid[i], head[i] | world << 6, &gx[i], &gy[i]);
  // doors, waterfalls and the like in the face of a cliff
  for (int y = 0; y < kW; y++) {
    int last = -100, solid = 0;
    for (int x = 0; x < kW; x++) {
      int i = y * kW + x;
      if (kind[i] == 1) {
        bool front = gy[i] == -1 && gx[i] == 0;
        int gap = x - last - 1;
        if (front && gap > 0 && gap <= 8 && head[i] == head[i - gap - 1] && solid * 2 > gap)
          for (int j = i - gap; j < i; j++) gy[j] = -1, gx[j] = 0, kind[j] = 1;
        last = front ? x : -100, solid = 0;
      } else {
        solid += BlocksWay(g_tile_attr[grid[i] & 0x1ff]);
      }
    }
  }
  // a cliff goes on behind the big trees in front of it, to where it comes out again or the area ends
  for (int y = 0; y < kW; y++) {
    for (int x = 0, end; x < kW; x = end + 1) {
      end = x;
      while (end < kW && (grid[y * kW + end] & 0x1ff) < 0x40 && head[y * kW + end] == head[y * kW + x]) end++;
      if (end == x || end - x > 12) continue;
      int i = y * kW + x, j = y * kW + end - 1, face[2];
      for (int k = 0; k < 2; k++) {
        int n = k ? j + 1 : i - 1;
        bool out = k ? end == kW || head[n] != head[j] : x == 0 || head[n] != head[i];
        face[k] = out ? 0 : kind[n] == 1 && gx[n] == 0 ? (int)gy[n] : 9;
      }
      int slope = face[0] ? face[0] : face[1];  // -1 from the front, 1 from the back
      if (abs(slope) != 1 || (face[1] && face[1] != slope)) continue;
      for (; i <= j; i++) kind[i] = 1, gx[i] = 0, gy[i] = slope;
    }
  }
  FindSeams(world, kind);
  Level *l = lv;
  memset(l->b, 0, N * sizeof(float));
  for (int i = 0; i < N; i++) l->diag[i] = 1e-6f;
  for (int i = 0; i < N; i++) {
    for (int v = 0; v < 2; v++) {
      int j = v ? i + kW : i + 1;
      float *weight = v ? &l->down[i] : &l->right[i];
      *weight = 0;
      if (v ? j >= N : i % kW == kW - 1) continue;
      float a = v ? gy[i] : gx[i], b = v ? gy[j] : gx[j], d = (a + b) * 4, w = kind[i] == 2 || kind[j] == 2 ? 0.03f : 1;
      // neighboring areas don't always fit together
      if (head[i] != head[j] && !GoesOn(grid, kind, gx, gy, i, j) && (BlocksWay(g_tile_attr[grid[i] & 0x1ff]) || BlocksWay(g_tile_attr[grid[j] & 0x1ff]))) {
        w = 0.02f;
        if (a == 0 || b == 0) d = 0;
      }
      *weight = w;
      l->diag[i] += w, l->diag[j] += w;
      l->b[i] -= w * d, l->b[j] += w * d;
    }
  }
  // what is shifted from one area to the next is as high as its other half, not as what is beside it
  for (int n = 0; n < g_num_seams[world]; n++) {
    const WorldSeam *s = &g_seams[world][n];
    int along = s->across ? 1 : kW, over = s->across ? kW : 1;
    float *weight = s->across ? l->down : l->right;
    const float *slope = s->across ? gx : gy;
    for (int k = s->from - 1; k <= s->to; k++) {
      int i = (s->line - 1) * over + k * along, j = i + over, m = i;
      float d = 0, w = 1;
      for (int r = 0; r < abs(s->shift); r++) {
        int next = s->shift > 0 ? m - along : m + along;
        d += (slope[m] + slope[next]) * (s->shift > 0 ? -4 : 4);
        if (kind[m] == 2 || kind[next] == 2) w = 0.03f;
        m = next;
      }
      if (kind[j] == 2) w = 0.03f;
      float old = weight[i], oa = s->across ? gy[i] : gx[i], ob = s->across ? gy[j] : gx[j], od = (oa + ob) * 4;
      if (old == 0.02f && (oa == 0 || ob == 0)) od = 0;
      l->b[i] += old * od - w * d, l->b[j] -= old * od - w * d;
      l->diag[i] += w - old, l->diag[j] += w - old;
      weight[i] = w;
    }
  }
  for (int k = 1; k < count; k++) {
    Level *f = &lv[k - 1], *c = &lv[k];
    memset(c->right, 0, c->n * c->n * sizeof(float));
    memset(c->down, 0, c->n * c->n * sizeof(float));
    for (int i = 0; i < c->n * c->n; i++) c->diag[i] = 1e-6f;
    for (int i = 0; i < f->n * f->n; i++) {
      int x = i % f->n, y = i / f->n, j = (y >> 1) * c->n + (x >> 1);
      if (x & 1) c->right[j] += f->right[i];
      if (y & 1) c->down[j] += f->down[i];
    }
    for (int i = 0; i < c->n * c->n; i++) {
      float r = c->right[i], d = c->down[i];
      c->diag[i] += r + d;
      if (r) c->diag[i + 1] += r;
      if (d) c->diag[i + c->n] += d;
    }
  }
  // conjugate gradients, with one multigrid cycle as a first guess for each step
  float *r = mem + 5 * N, *z = l->x;
  memset(h, 0, N * sizeof(float));
  memcpy(r, l->b, N * sizeof(float));
  double rz = 0, first = Dot(r, r);
  int step = 0;
  for (; step < 60; step++) {
    memcpy(l->b, r, N * sizeof(float));
    Cycle(l, count);
    double now = Dot(r, z), beta = step ? now / rz : 0;
    rz = now;
    for (int i = 0; i < N; i++) p[i] = z[i] + (float)beta * p[i];
    Residual(l, p, NULL, q);  // -A p
    double alpha = -rz / Dot(p, q);
    for (int i = 0; i < N; i++) h[i] += (float)alpha * p[i], r[i] += (float)alpha * q[i];
    if (Dot(r, r) < first * 1e-7) break;
  }
  SDL_Log("world: heights of %d in %d steps", world, step);
}

static int SDLCALL HeightThread(void *unused) {
  Level lv[8];
  float *mem = malloc(6 * kW * kW * sizeof(float));
  int count = 0;
  uint32 start = SDL_GetTicks();
  for (int n = kW; count < 8; n >>= 1, count++) {
    float *m = malloc(6 * n * n * sizeof(float));
    lv[count] = (Level){ n, m, m + n * n, m + 2 * n * n, m + 3 * n * n, m + 4 * n * n, m + 5 * n * n };
  }
  for (int w = 0, fx, fy; w < 2; w++)
    for (int i = 0; i < kW * kW; i++)
      if (World_MendedFrom(w, i % kW, i / kW, &fx, &fy)) g_grid[w][i] = g_grid[w][fy * kW + fx];
  for (int w = 0; w < 2; w++)
    SolveHeights(w, lv, count, mem);
  for (int i = 0; i < count; i++) free(lv[i].x);
  free(mem);
  SDL_Log("world: heights took %d ms", SDL_GetTicks() - start);
  SDL_AtomicSet(&g_heights_ready, 1);
  return 0;
}

// Collects the maps, one area per frame, and then leaves the rest to a thread.
static void PrepareHeights(void) {
  static int next;
  if (next > 128 || !Room3D_IsOn() || main_module_index < 6 || main_module_index == 20)
    return;
  if (next == 128) {
    next++;
    memcpy(g_tile_attr, GetMap8toTileAttr(), sizeof(g_tile_attr));
    SDL_DetachThread(SDL_CreateThread(&HeightThread, "heights", NULL));
    return;
  }
  while (next < 128 && GetOverworldAreaHead(next & 63) != (next & 63)) next++;
  if (next == 128) return;
  int keep = g_dark, w = next >> 6;
  g_dark = next & 64;
  WorldArea *a = &g_areas[next & 63];
  if (!a->ready) LoadArea(next & 63);
  g_dark = keep;
  for (int y = 0; y < a->tiles; y++) {
    int i = (a->org_y / 8 + y) * kW + a->org_x / 8;
    memcpy(&g_grid[w][i], a->map[y], a->tiles * 2);
    memset(&g_grid_head[w][i], next & 63, a->tiles);
  }
  next++;
}

const float *World_Heights(void) {
  return SDL_AtomicGet(&g_heights_ready) && g_wide ? g_height[g_dark > 0] : NULL;
}

// ---------------------------------------------------------------- tiles for the 3d view

uint16 World_Tile(int tx, int ty, int *head) {
  const WorldArea *a = World_AreaAt(tx * 8, ty * 8);
  if (!a) return 0xffff;
  *head = a->area & 0x3f;
  return a->map[ty - a->org_y / 8][tx - a->org_x / 8];
}

// Whether a tile belongs to the walls and gates of the castle.
bool World_IsCastle(int tx, int ty) {
  int head = 0, e = World_Tile(tx, ty, &head);
  return e != 0xffff && IsCastle(head | (g_dark & 0x40), e & 0x1ff);
}

int World_ObjectKind(uint16 e, int head) {
  int t = e & 0x1ff, at = GetMap8toTileAttr()[t];
  if (t < 0x40) return kWorldTree;
  if (t < 0xc0) return 0;
  if (t < 0x100) {
    if (t == 0xed || t == 0xfd || t == 0xef || t == 0xe3 || t == 0xaa) return 0;
    return at || e & 0x2000 || (t >= 0xcd && t <= 0xcf) || (t >= 0xdd && t <= 0xdf) || t == 0xee || t >= 0xfe ? kWorldHouse : 0;
  }
  if (t < 0x180) {
    if ((head & 63) == 0) return g_dark > 0 ? SkullWoodsKind(t) : WoodsKind(t);
    if (g_dark > 0 && IsMountain(head & 63) && (t == 0x165 || t == 0x175)) return 0;  // the clouds below the mountain
    int landmark = g_dark > 0 ? -1 : LandmarkKind(t, head & 63, at || e & 0x2000);
    if (landmark >= 0) return landmark;
    if (g_dark > 0 && ((head & 63) == 0x18 || (head & 63) == 0x22) && IsRuin(t)) return kWorldHouse;
    if (IsDeepRock(t, head) || IsLedgeFoot(t, head) || IsCastle(head | (g_dark & 0x40), t) || at == 0x22 || at == 0x29) return 0;
    return at || e & 0x2000 ? kWorldBlock : 0;
  }
  if (t < 0x1c0) {
    if (at >= 0x50 && at <= 0x54) return kWorldSmall;
    if (at == 0x57) return kWorldSmall;
    if (at == 0x55 || at == 0x56) return kWorldRock;
    if (at == 0x27) return kWorldPost;
    if ((t >= 0x1a5 && t <= 0x1a7) || (t >= 0x1b5 && t <= 0x1b7)) return kWorldSlab;
  }
  return 0;
}

// Colors as they come out in the end. |lut| has the brightness and such.
void World_DrawTile(uint8 *px, int stride, int tx, int ty, uint16 e, const uint8 lut[3][32]) {
  const Ppu *ppu = g_zenv.ppu;
  const WorldArea *a = World_AreaAt(tx * 8, ty * 8);
  if (!a) {
    for (int y = 0; y < 8; y++) memset(px + y * stride, 0, 32);
    return;
  }
  int t = (e & 0x3ff) * 16, animated = animated_tile_vram_addr - 0x2000;
  int frame = (uint16)(animated_tile_data_src - 0xa680) >> 10;
  if (frame > 2) frame = 0;
  const uint16 *src = t >= 0x2000 || (a == &g_areas[g_cur] && !g_moving) ? &ppu->vram[(ppu->bgLayer[1].tileAdr + t) & 0x7fff] :
                      t >= animated && t < animated + 0x200 ? &a->moving[frame][t - animated] : &a->gfx[t];
  const uint16 *pal = LivePalette(a);
  uint16 mixed[16];
  int base = e >> 10 & 7, cx = (tx * 8 + 4) & 511, cy = (ty * 8 + 4) & 511;
  int th = BlendAt(IntMin(cx, 511 - cx)), tv = BlendAt(IntMin(cy, 511 - cy));
  pal += base * 16;
  if (th | tv) {
    int x2 = cx < 256 ? tx * 8 + 4 - cx - 1 : tx * 8 + 4 - cx + 512, y2 = cy < 256 ? ty * 8 + 4 - cy - 1 : ty * 8 + 4 - cy + 512;
    const WorldArea *h = th ? World_AreaAt(x2, ty * 8) : a, *v = tv ? World_AreaAt(tx * 8, y2) : a;
    const WorldArea *d = th && tv ? World_AreaAt(x2, y2) : NULL;
    if (!h) h = a;
    if (!v) v = a;
    if (!d) d = th ? h : v;
    if (h != a || v != a || d != a) {
      uint16 ch[16], cv[16], cd[16], *pv = cv, *pd = cd;
      uint16 trees = base == a->tree_pal && World_ObjectKind(e, a->area & 0x3f) == kWorldTree ? a->tree_mask : 0;
      NextColors(ch, pal, base, trees, h);
      if (v == h) pv = ch; else NextColors(cv, pal, base, trees, v);
      if (d == h) pd = ch; else if (d == v) pd = pv; else NextColors(cd, pal, base, trees, d);
      for (int i = 0; i < 16; i++)
        mixed[i] = !tv ? Mix(pal[i], ch[i], th) : Mix(Mix(pal[i], ch[i], th), Mix(pv[i], pd[i], th), tv);
      pal = mixed;
    }
  }
  int empty = LivePalette(a)[0];
  uint8 rgb[16][4];
  for (int i = 0; i < 16; i++) {
    int c = i ? pal[i] : empty;
    rgb[i][0] = lut[0][c & 31], rgb[i][1] = lut[1][c >> 5 & 31], rgb[i][2] = lut[2][c >> 10 & 31];
    rgb[i][3] = i ? 255 : IsMountain(a->area & 63) ? 0 : 254;  // the sky, or the color behind it all
  }
  for (int y = 0; y < 8; y++) {
    int row = e & 0x8000 ? 7 - y : y;
    uint32 plane = src[row] | (uint32)src[row + 8] << 16;
    uint8 *d = px + y * stride;
    for (int x = 0; x < 8; x++, d += 4) {
      uint32 bits = plane >> (e & 0x4000 ? x : 7 - x);
      memcpy(d, rgb[(bits & 1) | (bits >> 7 & 2) | (bits >> 14 & 4) | (bits >> 21 & 8)], 4);
    }
  }

  if ((a->area & 0x3f) != 7 || !IsNearCloudEnd(tx * 8, ty * 8)) return;
  uint8 rock[2][8 * 8 * 4];
  bool has[2] = { false, false };
  for (int i = 0; i < 64; i++) {
    uint8 *d = px + (i >> 3) * stride + (i & 7) * 4;
    int part, wx = tx * 8 + (i & 7), wy = ty * 8 + (i >> 3), way = PastClouds(a, wx, wy, d[0] >> 3, d[2] >> 3, &part);
    if (!way) continue;
    bool below = way == kCloud_Below;
    int mx = below ? tx : kCloudX / 8 * 2 - 1 - tx, my = below ? kCloudY / 8 * 2 - 1 - ty : ty;
    if (!World_AreaAt(mx * 8, my * 8)) continue;
    if (!has[below]) {
      int head;
      World_DrawTile(rock[below], 32, mx, my, World_Tile(mx, my, &head), lut), has[below] = true;
    }
    const uint8 *s = &rock[below][below ? (7 - (i >> 3)) * 32 + (i & 7) * 4 : (i >> 3) * 32 + (7 - (i & 7)) * 4];
    for (int k = 0; k < 4; k++) d[k] += (s[k] - d[k]) * part / 32;
  }
}

bool World_BeginFrame(Ppu *ppu) {
  g_ppu_world_line = NULL;
  g_wide = g_zoomed = false;
  g_num_seen = 0;
  g_frame++;
  PrepareHeights();
  if (player_is_indoors) ForgetFigures();
  int mod = main_module_index == 14 ? saved_module_for_menu : main_module_index;
  int sub = main_module_index == 9 && !Room3D_IsAcross() ? submodule_index : 0;
  bool fallen = mod == 18 && Room3D_IsLit();  // stays there while Link has fallen
  if (!(mod == 9 || mod == 15 || mod == 16 || fallen || Room3D_IsAcross()) || player_is_indoors || overworld_screen_index >= 0x80 ||
      ppu->mode != 1 || (main_module_index == 14 && submodule_index == 7 && overworld_map_state >= 4) ||
      (sub > 22 && sub != 42 && sub != 43 && sub != 45 && sub != 47))
    return false;
  int dark = overworld_screen_index & 0x40;
  g_dark = dark;
  g_cur = GetOverworldAreaHead(overworld_screen_index & 0x3f);
  g_moving = (sub >= 1 && sub <= 8) || (sub >= 13 && sub <= 22);
  if (!g_areas[g_cur].ready)
    LoadArea(g_cur);
  if (!g_moving)
    FollowChanges();

  // what can be seen has to be there, the rest around comes one at a time
  int budget = 1;
  uint64 visible = 1ull << g_cur;
  float more = Room3D_SeenZoom() - 1, x0, y0, vw, vh;
  g_zoomed = Room3D_FlatZoom() != 1;
  if (g_zoomed) ViewRect(ppu, 240, Room3D_FlatZoom(), &x0, &y0, &vw, &vh);
  for (int ring = 0; ring < 2; ring++) {
    int mx = ring ? 400 + 250 * more : ppu->extraLeftRight + 8, my = ring ? 300 + 200 * more : 8;
    int nx = ring && more > 0 ? 5 : 3, ny = nx;  // no area may slip through between two of them
    for (int k = 0; k < nx * ny; k++) {
      int x = BG2HOFS_copy2 - mx + (256 + 2 * mx) * (k % nx) / (nx - 1);
      int y = BG2VOFS_copy2 - my + (224 + 2 * my) * (k / nx) / (ny - 1);
      if (!ring && g_zoomed && more > 0) {
        x = BG2HOFS_copy2 + (int)(x0 - 4 + (vw + 8) * (k % nx) / (nx - 1));
        y = BG2VOFS_copy2 + (int)(y0 - 4 + (vh + 8) * (k / nx) / (ny - 1));
      }
      if ((x | y) < 0 || x >= kWorldSize || y >= kWorldSize) continue;
      int head = GetOverworldAreaHead((y >> 9) * 8 + (x >> 9));
      if (!ring || more > 0) visible |= 1ull << head;
      // one that was left behind is as new once out of sight, as in the game
      bool reset = ring && g_areas[head].touched && !(visible >> head & 1);
      if (!(IsStale(head) || reset) || (ring && budget-- <= 0)) continue;
      LoadArea(head);
    }
  }
  if (!fallen) World_FollowFigures();
  if (!Room3D_IsOn()) FindSeen(-ppu->extraLeftRight, 0, 256 + ppu->extraLeftRight, 240, false);
  g_ppu_world_line = &DrawLine;
  g_wide = true;
  return true;
}
