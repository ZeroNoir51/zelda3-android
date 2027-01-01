// The overworld in 3d. Included by room3d.c.
//
// The drawings of the game are an oblique view: what is h high appears h
// further up. Turning that around, a point drawn at (x, y) with height h stands
// at depth y + h. Seen from the angle of the game everything falls into its
// place again, and from any other there is depth.

// The piece of the world around the camera, in tiles; more than can be seen, for the sake of
// what throws its shadow into it. It grows with what is seen from further away.
enum {
  kMaxCols = 152, kMaxRows = 132,
  kMaxTexW = kMaxCols * 8, kMaxTexH = kMaxRows * 16,  // the tiles, and below them the ground under things
};
static int g_wcols = 88, g_wrows = 96;
static int g_wabove = 50;                // of those, rows beyond the camera
static const float kWorldSun[3] = { 0.62f, -0.72f, -0.25f };
static const float kFocusWorld[2] = { 40, 190 };

static uint8 g_world_px[kMaxTexW * kMaxTexH * 4];
static bool g_world_dirty;               // the texture has to be sent again
static int g_wx, g_wy;                   // first tile of the piece
static uint16 g_wmap[kMaxRows][kMaxCols], g_wfill[kMaxRows][kMaxCols];
static uint16 g_wcliff[kMaxRows][kMaxCols];  // the cliff that goes on behind a thing, or 0
static uint8 g_wkind[kMaxRows][kMaxCols];
// Treetops cut off where two areas meet are drawn whole, over what is there.
enum { kMaxOver = 8 };
typedef struct Over { uint16 tile; int16 x, y; } Over;  // and where in the world its colors are from
static Over g_wover[kMaxRows][kMaxCols][kMaxOver];
static uint8 g_wnover[kMaxRows][kMaxCols], g_wbare[kMaxRows][kMaxCols];  // bare: there was no thing here
static int16 g_wfoot[kMaxRows][kMaxCols];    // row where the thing on this tile touches the ground
static uint8 g_wcap[kMaxRows][kMaxCols];     // how far up it goes before leaning back
// Whether what stands on this row goes on across this line between two columns.
static bool g_wjoined[kMaxRows + 1][kMaxCols + 1];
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

// Behind the pyramid the game shows a sunset, on the layer in front that it scrolls more slowly. It has no place on
// the ground: it is painted on the background, with the foot of its mountains right behind the pyramid.
enum { kSkyW = 512, kSkyH = 128, kSkyEdge = 1536 / 8, kSkyFoot = 1616 };
static uint8 g_sky_px[kSkyW * kSkyH * 4];
static bool g_sunset, g_sunset_dirty;
static float g_sunset_u;

static bool IsSky(float y) { return g_sunset && y < kSkyEdge * 8; }

static bool HasSunset(void) {
  return overworld_screen_index == 0x5b && (TS_copy | TM_copy) & 1;
}

static void PaintSunset(const uint8 (*pal)[3]) {
  const Ppu *ppu = g_zenv.ppu;
  const BgLayer *bg = &ppu->bgLayer[0];
  static uint8 before[sizeof(g_sky_px)];
  memcpy(before, g_sky_px, sizeof(before));
  for (int z = 0; z < kSkyH / 8; z++) {
    for (int x = 0; x < kSkyW / 8; x++) {
      uint16 e = ppu->vram[(bg->tilemapAdr + z * 32 + (x & 31) + (x >= 32 && bg->tilemapWider ? 0x400 : 0)) & 0x7fff];
      uint8 *px = g_sky_px + (z * 8 * kSkyW + x * 8) * 4, cell[8 * 32];
      DrawTile4bpp(cell, 32, &ppu->vram[(bg->tileAdr + (e & 0x3ff) * 16) & 0x7fff], e & 0x4000, e & 0x8000, &pal[(e >> 10 & 7) * 16]);
      for (int i = 0; i < 64; i++) {
        uint8 *d = px + ((i >> 3) * kSkyW + (i & 7)) * 4;
        memcpy(d, cell[i * 4 + 3] ? cell + i * 4 : pal[0], 3), d[3] = 255;
      }
    }
  }
  g_sunset_dirty |= memcmp(before, g_sky_px, sizeof(before)) != 0;
}

static bool ShouldDrawWorld(void) {
  const Ppu *ppu = g_zenv.ppu;
  if (!Room3D_IsOn() || player_is_indoors || ppu->forcedBlank || ppu->mode != 1 ||
      (IsDying() && !g_effects))
    return false;
  g_heights = World_Heights();
  return g_heights != NULL;
}

// How a thing rises from its foot: straight up at first, then leaning back.
static float RiseOf(int kind, int cap, float s) {
  static const float kLean[] = { 0, 0, 0.45f, 0, 0, 0, 0, 0, 0, 0 };
  if (kind == kWorldTree) return cap * (1 - expf(-s / cap));  // round, without a fold
  return s <= cap ? s : cap + fminf((s - cap) * kLean[kind], 50);
}

static bool IsSkullWoods(int x, int y) {
  return g_wx + x < 128 && g_wy + y < 128 && savegame_is_darkworld & 0x40;
}

static bool IsPlainGround(int t) {
  static const uint16 kPlain[] = { 0x1e3, 0xaa, 0xba, 0xbb, 0xab, 0x8b, 0x79, 0x7c, 0x10d, 0x11c, 0x13f, 0x10c, 0x11d, 0x105, 0x174, 0x13e };
  for (int i = 0; i < countof(kPlain); i++)
    if (kPlain[i] == t) return true;
  return false;
}

static bool IsHedge(int x, int y);

static uint16 FindFill(int x, int y) {
  static uint16 last = 0x1e3;
  static const int8 kDirs[4][2] = { {0, 1}, {-1, 0}, {1, 0}, {0, -1} };
  // first only what is right next to it, not beyond the edge of a path or a cliff
  int stopped = 0;
  const WorldArea *own = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  int head = own ? own->area : -1;
  // a hedge or a fence of the village of the dark world: what is seen around its top is the ground
  // right behind it, or else that of its garden, as it always is with a fence
  bool fence = head == 0x58 && (g_wkind[y][x] == kWorldPost || (g_wkind[y][x] == kWorldBlock && IsHedge(x, y)));
  bool open = false;
  for (int j = y - 1; j >= 0 && fence && g_wkind[y][x] == kWorldBlock; j--) {
    if (g_wmap[j][x] == 0xffff || World_AreaAt((g_wx + x) * 8, (g_wy + j) * 8) != own || (open && g_wkind[j][x])) break;
    if (g_wkind[j][x]) continue;
    open = true;
    if (IsPlainGround(g_wmap[j][x] & 0x1ff)) return last = g_wmap[j][x];
  }
  // and in the end anything: a path only if there is no grass
  for (int n = 0; n < 23 * 3; n++) {
    int r = n % 23 + 1, pass = n / 23;
    if (r == 1) stopped = 0;
    for (int k = 0; k < 4; k++) {
      int i = x + kDirs[k][0] * r, j = y + kDirs[k][1] * r;
      if (stopped >> k & 1) continue;
      if (i < 0 || j < 0 || i >= g_wcols || j >= g_wrows || g_wkind[j][i] || g_wmap[j][i] == 0xffff) continue;
      // another area may have something else with that number
      if (pass < 2 && World_AreaAt((g_wx + i) * 8, (g_wy + j) * 8) != own) continue;
      if (IsSkullWoods(i, j)) {
        int t = g_wmap[j][i] & 0x1ff;
        if (t == 0x13c || t == 0x137 || t == 0x136 || t == 0x145) return last = g_wmap[j][i];
        continue;
      }
      int t = g_wmap[j][i] & 0x1ff;
      if (pass == 1 && (t == 0xba || t == 0xbb || t == 0xab) && head != 0x30) continue;  // the desert has no other ground
      if (pass < 2 && head == 0x30 && g_wkind[y][x] == kWorldHouse && t != 0xba && t != 0xbb && t != 0xab) continue;
      if (pass < 2 && head == 0x58 && t == 0x11c && (g_wkind[y][x] == kWorldHouse || g_wkind[y][x] == kWorldSmall)) continue;  // the street behind a hedge
      if (pass < 2 && fence && (t == 0x11c || t == 0x13e)) continue;
      if (IsPlainGround(t) || (t == 0x100 && g_wx + i < 128 && g_wy + j < 128))
        return last = g_wmap[j][i];
      if (pass == 0) stopped |= 1 << k;
    }
  }
  return last;
}

// A cliff seen from the front, from the grass at its top to that at its bottom, or its rim from the back.
static bool IsCliffFace(int t) {
  return (t >= 0x40 && t < 0x80 && (t & 15) < 2) || t == 0xb0 || t == 0xb1 || t == 0x5c || t == 0x6d ||
         t == 0x4c || t == 0x7d;
}

// What is carved into the cliff over a cave in the desert is only painted on it.
static void FindCarvings(void) {
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 1, end; x < g_wcols; x = end + 1) {
      end = x;
      while (end < g_wcols && g_wkind[y][end] == kWorldBlock) end++;
      if (end == x || end - x > 8 || end == g_wcols) continue;
      if (g_wkind[y][x - 1] || g_wkind[y][end] || (!IsCliffFace(g_wmap[y][x - 1] & 0x1ff) && !IsCliffFace(g_wmap[y][end] & 0x1ff))) continue;
      const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
      if (!a || a->area != 0x30) continue;
      memset(&g_wkind[y][x], 0, end - x);
    }
  }
}

// The cliff behind a tree, if one goes on there: the tile it has in this row.
static uint16 FindCliff(int x, int y) {
  const WorldArea *own = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  uint16 found = 0;
  if (g_wkind[y][x] != kWorldTree) return 0;
  for (int d = -1; d <= 1; d += 2) {
    for (int i = x + d; abs(i - x) <= 13; i += d) {
      if (i < 0 || i >= g_wcols || World_AreaAt((g_wx + i) * 8, (g_wy + y) * 8) != own) break;
      if (g_wkind[y][i] && !g_wbare[y][i]) continue;
      if (!IsCliffFace(g_wmap[y][i] & 0x1ff)) return 0;
      // its tiles go in pairs
      int j = (i - x) & 1 ? i + d : i;
      if (j < 0 || j >= g_wcols || (g_wkind[y][j] && !g_wbare[y][j]) || !IsCliffFace(g_wmap[y][j] & 0x1ff)) j = i;
      found = g_wmap[y][j];
      break;
    }
  }
  return found;
}

// The stumps of the big trees use tiles from among those of the houses.
static void FindStumps(void) {
  static const uint8 kStump[4][4] = { {0xcb, 0xcc, 0xcc, 0xcb}, {0xdb, 0xdc, 0xdc, 0xdb}, {0xeb, 0xec, 0xec, 0xeb}, {0xfb, 0xfc, 0xfc, 0xfb} };
  for (int y = 0; y < g_wrows - 3; y++) {
    for (int x = 0; x < g_wcols - 3; x++) {
      int n = 0;
      while (n < 16 && g_wmap[y + n / 4][x + n % 4] != 0xffff && (g_wmap[y + n / 4][x + n % 4] & 0x1ff) == kStump[n / 4][n % 4]) n++;
      if (n == 16)
        for (int i = 0; i < 16; i++) g_wkind[y + i / 4][x + i % 4] = kWorldStump;
    }
  }
}

// The front of some houses is drawn with other tiles than the rest of them.
static void FindFronts(void) {
  static const uint16 kFront[] = { 0x102, 0x111, 0x120, 0x123, 0x121, 0x131 };
  for (int y = 1; y < g_wrows; y++)
    for (int x = 0; x < g_wcols; x++)
      for (int i = 0; i < countof(kFront) && g_wkind[y][x] == kWorldBlock && g_wkind[y - 1][x] == kWorldHouse; i++)
        if ((g_wmap[y][x] & 0x1ff) == kFront[i]) g_wkind[y][x] = kWorldHouse;
}

// The crates in the village stand right in front of a hedge.
static bool IsCrateTop(int x, int y) {
  int t = g_wmap[y][x] & 0x1ff;
  if (t != 0x126 && t != 0x127) return false;
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  return a && (a->area & 63) == 0x18;
}

// Whether the outline of a tree at this spot touches a cliff seen from the side.
static bool IsBesideRock(int x, int y) {
  int i = g_wmap[y][x] & 0x4000 ? x + 1 : x - 1;
  if (i < 0 || i >= g_wcols) return true;
  int t = g_wmap[y][i] & 0x1ff;
  return !g_wkind[y][i] && t >= 0x44 && t < 0x78 && (t & 15) >= 4 && (t & 15) <= 6;
}

// The walls around the Eastern Palace are low however short a piece of them is.
// The rails of its stairs are not among them.
static bool IsLowWall(int x, int y) {
  static const uint16 kWall[] = { 0x143, 0x145, 0x146, 0x147, 0x153, 0x155, 0x156, 0x157, 0x164, 0x166, 0x167, 0x174, 0x175, 0x177 };
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  if (!a || a->area != 0x1e) return false;
  for (int i = 0; i < countof(kWall); i++) if (kWall[i] == (g_wmap[y][x] & 0x1ff)) return true;
  return false;
}

// What grows in the swamp of the dark world spreads over the ground.
static bool IsSwampPlant(int x, int y) {
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  int t = g_wmap[y][x] & 0x1ff;
  if (!a || a->area != 0x70 || t < 0x100 || t > 0x131) return false;
  return (t & 15) <= (t < 0x120 ? 6 : 1);
}

static bool IsSwampTemple(int x, int y) {
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  return a && a->area == 0x70 && g_wkind[y][x] == kWorldHouse;
}

// The palace on the ice: below it there is ice, not earth.
static bool IsIcePalace(int x, int y) {
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  return a && a->area == 0x75 && g_wkind[y][x] == kWorldBlock && (g_wmap[y][x] >> 10 & 7) == 5;
}

// The rim of the pit in the village of the dark world.
static bool IsPitRim(int x, int y) {
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  int t = g_wmap[y][x] & 0x1ff;
  return a && a->area == 0x58 && (t == 0x108 || t == 0x109 || t == 0x118 || t == 0x119 || t == 0x128);
}

// The hedges of the maze before the Dark Palace and of the village, two rows high: all of them equally high.
static bool IsHedge(int x, int y) {
  static const uint16 kMaze[] = { 0x100, 0x101, 0x111, 0x116, 0x125, 0x126, 0x12c, 0x12d, 0x12e, 0x136, 0x140, 0x141, 0x142, 0x143, 0x144, 0x145, 0x14c, 0x150, 0x151, 0x152,
    0x153, 0x154, 0x15d, 0x162, 0x16d, 0x172, 0x17d, 0x17e,
    0x14a, 0x15a, 0x16a, 0x17a, 0x120, 0x121, 0x161, 0x171 };  // and the walls of the pools
  static const uint16 kVillage[] = { 0x100, 0x101, 0x160, 0x161, 0x170, 0x171, 0x172, 0x176 };
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  int t = g_wmap[y][x] & 0x1ff, maze = a && a->area == 0x5e;
  if (!a || (!maze && (a->area & 63) != 0x18)) return false;
  for (int i = 0; i < (maze ? countof(kMaze) : countof(kVillage)); i++)
    if ((maze ? kMaze : kVillage)[i] == t) return true;
  return false;
}

static void FindThings(void) {
  static const uint8 kCap[] = { 0, 72, 28, 28, 16, 32, 16, 12, 12, 34 };
  static uint8 run[kMaxRows][kMaxCols];
  FindStumps();
  FindFronts();
  FindCarvings();
  // the lower edge of the ways through a hedge, which one can step on
  for (int y = 1; y < g_wrows; y++)
    for (int x = 0; x < g_wcols; x++)
      if (((g_wmap[y][x] & 0x1ff) == 0x17d || (g_wmap[y][x] & 0x1ff) == 0x17e) && g_wkind[y - 1][x] == kWorldBlock && IsHedge(x, y))
        g_wkind[y][x] = kWorldBlock;
  // the dark between the trees at the way into the woods
  for (int y = 1; y < g_wrows; y++)
    for (int x = 0; x < g_wcols; x++)
      if (g_wmap[y][x] != 0xffff && (g_wmap[y][x] & 0x1ff) == 0xfe && (g_wmap[y - 1][x] & 0x1ff) == 0x0b) g_wkind[y][x] = kWorldTree;
  // slabs have a rim drawn with other tiles
  for (int pass = 0; pass < 3; pass++) {
    for (int y = 1; y < g_wrows - 1; y++) {
      for (int x = 1; x < g_wcols - 1; x++) {
        if (g_wkind[y][x] != kWorldBlock) continue;
        for (int i = 0; i < 9; i++)
          if (g_wkind[y + i / 3 - 1][x + i % 3 - 1] == kWorldSlab) g_wkind[y][x] = kWorldSlab;
      }
    }
  }
  // chimneys, signs and such: whatever has the same house on all four sides
  for (int x = 0; x < g_wcols; x++) {
    for (int y = 1; y < g_wrows; y++) {
      if (g_wkind[y][x] == kWorldHouse || g_wkind[y - 1][x] != kWorldHouse) continue;
      int end = y, l = x, r = x;
      while (end < g_wrows && end - y < 5 && g_wkind[end][x] != kWorldHouse) end++;
      while (l >= 0 && x - l < 7 && g_wkind[y][l] != kWorldHouse) l--;
      while (r < g_wcols && r - x < 7 && g_wkind[y][r] != kWorldHouse) r++;
      if (end >= g_wrows || l < 0 || r >= g_wcols || g_wkind[end][x] != kWorldHouse ||
          g_wkind[y][l] != kWorldHouse || g_wkind[y][r] != kWorldHouse) continue;
      // two rows of the wall next to it tell it from the path between two houses
      if (y + 1 < g_wrows && (g_wkind[y + 1][l] != kWorldHouse || g_wkind[y + 1][r] != kWorldHouse)) continue;
      while (y < end) g_wkind[y++][x] = kWorldHouse;
    }
  }
  for (int x = 0; x < g_wcols; x++) {
    int foot = 0, kind = 0;
    for (int y = g_wrows - 1; y >= 0; y--) {
      int k = g_wkind[y][x];
      if (k != kind || (k && y < g_wrows - 1 && IsCrateTop(x, y + 1))) kind = k, foot = y + 1;
      // bushes and such come one by one, two tiles each
      run[y][x] = 0;
      if (k) for (int i = y; i < foot; i++) run[i][x] = foot - y;
      g_wfoot[y][x] = !k ? 0 : k == kWorldSmall ? ((y + g_wy) | 1) + 1 - g_wy : foot;
    }
  }
  // what is round at the bottom still stands on one line
  static int16 foot[kMaxRows][kMaxCols];
  memcpy(foot, g_wfoot, sizeof(foot));
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      int k = g_wkind[y][x], reach = k == kWorldHouse ? 2 : 0, f = foot[y][x];
      for (int side = -1; side <= 1 && k == kWorldTree; side += 2)
        for (int i = x + side; abs(i - x) <= 4 && i >= 0 && i < g_wcols && g_wkind[y][i] == k; i += side)
          g_wfoot[y][x] = IntMax(g_wfoot[y][x], foot[y][i]);
      for (int i = IntMax(x - reach, 0); reach && i <= IntMin(x + reach, g_wcols - 1); i++) {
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
        while (x1 < g_wcols - 1 && x1 - x < 7 && g_wkind[y][x1 + 1] == k) x1++;
        if (x1 - x0 < 6) g_wcap[y][x] = run[y][x] <= 8 ? 64 : 16;
        if (IsLowWall(x, y) || IsHedge(x, y) || IsIcePalace(x, y)) g_wcap[y][x] = 16;
        if (IsSwampPlant(x, y) || IsPitRim(x, y)) g_wcap[y][x] = 7;
      }
    }
  }
}

// Makes one thing of a rectangle of tiles, standing on its last row, however its columns end.
static void StandAsOne(int x0, int y0, int w, int h, int foot, int kind, int cap, bool all) {
  for (int y = IntMax(y0, 0); y < IntMin(y0 + h, g_wrows); y++) {
    for (int x = IntMax(x0, 0); x < IntMin(x0 + w, g_wcols); x++) {
      if (!g_wkind[y][x] && !all) continue;
      g_wkind[y][x] = kind, g_wfoot[y][x] = IntMin(foot, g_wrows), g_wcap[y][x] = cap;
    }
  }
}

static bool IsPair(int x, int y, int t, int next) {
  return g_wmap[y][x] == (g_wmap[y][x] & ~0x4000) && (g_wmap[y][x] & 0x1ff) == t && (g_wmap[y][x + 1] & 0x1ff) == next;
}

// The two palaces of the maze in the dark world: what stands in front ends on different rows, but it all goes up
// to one roof, six rows over the ground. And the temple in the swamp, with the walls of its yard as high as itself.
enum { kPalaceCap = 48, kTempleCap = 24 };
typedef struct Palace { int16 left, right, top, bottom; } Palace;
static const Palace kPalaces[] = { {422, 447, 246, 264}, {476, 505, 192, 206} };

static const Palace *PalaceAt(int tx, int ty) {
  for (int i = !g_dark_land; i < countof(kPalaces); i++) {  // the Eastern Palace is right where the second one is
    const Palace *p = &kPalaces[i];
    if (tx >= p->left && tx <= p->right && ty >= p->top && ty < p->bottom) return p;
  }
  return NULL;
}

static bool IsPalaceRoof(int t) {
  static const uint16 kRoof[] = { 0x103, 0x112, 0x13d, 0x13e, 0x148, 0x158, 0x163, 0x173, 0x174 };
  for (int i = 0; i < countof(kRoof); i++) if (kRoof[i] == t) return true;
  return false;
}

static void FindPalaces(void) {
  if (!g_dark_land) {
    // the roof of the Eastern Palace over its door
    for (int y = IntMax(192 - g_wy, 0); y < IntMin(198 - g_wy, g_wrows); y++)
      for (int x = IntMax(490 - g_wx, 0); x <= IntMin(491 - g_wx, g_wcols - 1); x++)
        if (g_wkind[y][x] == kWorldBlock) g_wfoot[y][x] = IntMin(202 - g_wy, g_wrows), g_wcap[y][x] = 28;
    return;
  }
  for (int i = 0; i < countof(kPalaces); i++) {
    const Palace *p = &kPalaces[i];
    for (int x = IntMax(p->left - g_wx, 0); x <= IntMin(p->right - g_wx, g_wcols - 1); x++) {
      int y = IntMax(p->top - g_wy, 0), end = IntMin(p->bottom - g_wy, g_wrows), edge = -1;
      for (int j = y; j < end; j++)
        if (g_wkind[j][x] && IsPalaceRoof(g_wmap[j][x] & 0x1ff)) edge = j;
      for (; edge >= 0 && y < end && g_wkind[y][x] == kWorldBlock; y++) {
        int t = g_wmap[y][x] & 0x1ff;
        if (y > edge && (t == 0x108 || t == 0x109 || t == 0x14a || t == 0x15a || t == 0x161)) break;
        g_wfoot[y][x] = IntMin(edge + 1 + kPalaceCap / 8, g_wrows), g_wcap[y][x] = kPalaceCap;
      }
    }
  }
  for (int ty = 470; ty < 488; ty++) {
    for (int tx = 236; tx < 244; tx++) {
      int x = tx - g_wx, y = ty - g_wy;
      if (x < 0 || y < 0 || x >= g_wcols || y >= g_wrows || g_wkind[y][x] != kWorldBlock) continue;
      g_wcap[y][x] = kTempleCap;
      if (tx == 239 || tx == 240) g_wfoot[y][x] = IntMin(479 - g_wy, g_wrows);  // over the door
    }
  }
}

// Buildings and statues whose columns end on different rows, or that have parts one can walk behind.
static void FindWholes(void) {
  FindPalaces();
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols - 1; x++) {
      if (g_wmap[y][x] == 0xffff || (g_wmap[y][x] & 0x1ff) < 0x100) continue;
      const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
      if (!a) continue;
      if (y + 6 <= g_wrows && IsPair(x, y, 0x17f, 0x16f) && (g_wmap[y + 1][x] & 0x1ff) == 0x105 && (g_wmap[y + 5][x] & 0x1ff) == 0x126)
        StandAsOne(x, y, 4, 6, y + 6, kWorldBlock, 64, false);  // the old statues, also where they stand close together
      if (g_dark_land) {
        if (a->area == 0x75 && y + 5 <= g_wrows && IsPair(x, y, 0x116, 0x125) && (g_wmap[y + 3][x + 1] & 0x1ff) == 0x10b) {  // the gate on the ice
          StandAsOne(x, y, 4, 5, y + 5, kWorldBlock, 64, false);
        } else if (a->area == 0x5e && IsPair(x, y, 0x108, 0x109)) {  // the faces in the maze, one behind the other
          StandAsOne(x, y, 4, 4, y + 4, kWorldBlock, 28, false);
        } else if (a->area == 0x70 && IsPair(x, y, 0x107, 0x108)) {  // the temples in the swamp, with the flower on their roof
          StandAsOne(x, y - 1, 8, 10, y + 9, kWorldHouse, 28, false);
        } else if (a->area == 0x58 && IsPair(x, y, 0x10e, 0x10f)) {  // the gargoyle in the village, and its wings
          StandAsOne(x - 1, y, 6, 4, y + 8, kWorldBlock, 64, false);
          StandAsOne(x, y, 4, 8, y + 8, kWorldBlock, 64, true);
        } else if (a->area == 0x53 || a->area == 0x54) {  // the arms of the statues
          int t = g_wmap[y][x] & 0x1ff, flip = g_wmap[y][x] & 0x4000 ? -1 : 1;
          if (t != 0x10c && t != 0x11c && t != 0x12c) continue;
          int i = x + flip;
          if (i < 0 || i >= g_wcols || (g_wmap[y][i] & 0x1ff) != t + 1) i = x - flip;
          if (i < 0 || i >= g_wcols || (g_wmap[y][i] & 0x1ff) != t + 1) continue;
          g_wfoot[y][x] = g_wfoot[y][i], g_wcap[y][x] = g_wcap[y][i];
        }
      } else if (a->area == 0x35 && IsPair(x, y, 0x10e, 0x14b)) {  // the shop by the lake
        StandAsOne(x, y, 12, 8, y + 8, kWorldHouse, 28, true);
      }
      if (!g_dark_land && a->area == 0x1e && (g_wmap[y][x] & 0x1ff) == 0x138 && g_wkind[y][x] == kWorldBlock) {
        // the rail of the stairs ends here, also where a wall begins right below
        for (int i = y; i >= 0 && g_wkind[i][x] == kWorldBlock; i--) {
          int t = g_wmap[i][x] & 0x1ff;
          if (t != 0x138 && t != 0x140 && t != 0x150 && t != 0x160 && t != 0x170) break;
          g_wfoot[i][x] = y + 1, g_wcap[i][x] = t == 0x138 || t == 0x160 ? 64 : 28;
        }
      }
    }
  }
}

// The small trees of the lost woods that stand under a big one have its shadow for a top: they get that of the others.
static void MendSmallTrees(void) {
  if (g_dark_land) return;
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      int t = g_wmap[y][x] & 0x1ff;
      if (g_wkind[y][x] == kWorldRock && g_wx + x < 128 && g_wy + y < 128 && (t == 0x142 || t == 0x143))
        g_wmap[y][x] += t == 0x142 ? 0x106 - 0x142 : 0x144 - 0x143;
    }
  }
}

// The shadow that is drawn beside a house: in here it has one of its own.
static void MendShadows(void) {
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 1; x < g_wcols - 1; x++) {
      int t = g_wmap[y][x] & 0x1ff;
      if ((t == 0xae || t == 0xbd) && !g_wkind[y][x] && g_wkind[y][x - 1] == kWorldHouse && !g_wkind[y][x + 1] && (g_wmap[y][x + 1] & 0x1ff) == 0xaa)
        g_wmap[y][x] = g_wmap[y][x + 1];
    }
  }
}

// A house stands on the row in the middle of all those its columns end on. What comes out further, like the steps
// of a door, does so only below that row; what ends a bit higher is a rounded corner.
static void LevelHouses(void) {
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      if (g_wkind[y][x] != kWorldHouse) continue;
      int end = x, main = 0;
      while (end < g_wcols && g_wkind[y][end] == kWorldHouse) end++;
      static uint8 count[kMaxRows + 1];
      memset(count, 0, sizeof(count));
      for (int i = x; i < end; i++) count[g_wfoot[y][i]]++;
      for (int n = count[0]; n * 2 < end - x; n += count[main]) main++;
      for (int i = x; i < end; i++)
        if (abs(g_wfoot[y][i] - main) <= 4) g_wfoot[y][i] = main;
      x = end;
    }
  }
}

static void JoinThings(void) {
  memset(g_wjoined, 0, sizeof(g_wjoined));
  for (int y = 0; y < g_wrows; y++)
    for (int x = 1; x < g_wcols; x++)
      if (g_wkind[y][x] && g_wkind[y][x] == g_wkind[y][x - 1] && g_wfoot[y][x] == g_wfoot[y][x - 1])
        g_wjoined[g_wfoot[y][x]][x] = true;
}

// Row and column of a tile within a treetop of 5 x 6 tiles, or false.
static bool TreetopTile(uint16 e, int *row, int *col) {
  int t = e & 0x1ff, c = t & 15, r = t >> 4;
  if (t >= 0x40) return false;
  if (r == 0 && c >= 3) r = 4, c -= 3;
  if (c > 2) return false;
  *row = r, *col = e & 0x4000 ? 5 - c : c;
  return true;
}

// How many tiles there are of the treetop with its corner at (cx, cy), from one row to another.
static int TreetopAt(int cx, int cy, int from, int to) {
  int n = 0, r, c;
  for (int i = from * 6; i < to * 6; i++) {
    int x = cx + i % 6, y = cy + i / 6;
    if (x < 0 || y < 0 || x >= g_wcols || y >= g_wrows || g_wmap[y][x] == 0xffff) continue;
    n += TreetopTile(g_wmap[y][x], &r, &c) && r == i / 6 && c == i % 6;
  }
  return n;
}

static void PutOver(int x, int y, int tile, bool flip, const WorldArea *a, uint16 bits) {
  int n = g_wnover[y][x];
  int row, col;
  if (TreetopTile(tile, &row, &col) || (tile >= 0x13 && tile <= 0x15)) n = 0;  // nothing of what is below can be seen
  if (n == kMaxOver) return;
  if (g_wkind[y][x] != kWorldTree) g_wbare[y][x] = !g_wkind[y][x], g_wkind[y][x] = kWorldTree;
  int x0 = a->org_x / 8, y0 = a->org_y / 8, x1 = x0 + a->tiles - 1, y1 = y0 + a->tiles - 1;
  g_wover[y][x][n] = (Over){ tile | bits | (flip ? 0x4000 : 0), IntMin(IntMax(g_wx + x, x0), x1), IntMin(IntMax(g_wy + y, y0), y1) };
  g_wnover[y][x] = n + 1;
}

// The trees at the edge of an area don't go on in the next one: each area is
// drawn for itself. Every treetop with a part missing gets it back, and as in the
// drawings those further down are before those further up.
static void MendTreetops(void) {
  enum { kPad = 8, kRowsAll = 11 };
  static uint8 seen[kMaxRows + kPad * 2][kMaxCols + kPad * 2];  // 1: here is the corner of a treetop
  static const uint8 *attr;
  attr = GetMap8toTileAttr();
  memset(g_wnover, 0, sizeof(g_wnover));
  memset(g_wbare, 0, sizeof(g_wbare));
  memset(seen, 0, sizeof(seen));
  // the first row of an area can be joined to trees that aren't there
  for (int y = 1; y < g_wrows; y++) {
    if ((g_wy + y) & 63) continue;
    for (int x = 0; x < g_wcols; x++) {
      int t = g_wmap[y][x] & 0x1ff, up = g_wmap[y - 1][x] & 0x1ff;
      if (g_wmap[y][x] != 0xffff && t >= 0x13 && t <= 0x15 && (up >= 0x40 || g_wkind[y - 1][x] != kWorldTree))
        g_wmap[y][x] += 0x3c - 0x13;
    }
  }
  // the outline of a treetop before a cliff: the cliff in its corner isn't part of the tree
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      int t = g_wmap[y][x] & 0x1ff;
      if (g_wmap[y][x] != 0xffff && (t == 0x16 || t == 0x33 || t == 0x34 || t == 0x38))
        g_wmap[y][x] += t == 0x34 ? 0x3d - 0x34 : t == 0x38 ? 0x0e - 0x38 : 0x3c - t;
    }
  }
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      int r, c;
      // only those close to a border can touch one that is cut
      int bx = (g_wx + x) & 63, by = (g_wy + y) & 63;
      if (bx > 14 && bx < 49 && by > 20 && by < 43) continue;
      if (g_wmap[y][x] != 0xffff && TreetopTile(g_wmap[y][x], &r, &c)) seen[y - r + kPad][x - c + kPad] = 1;
    }
  }
  // two halves that almost fit are one tree, not two: the lower one stays
  for (int cy = -kPad; cy < g_wrows; cy++) {
    for (int cx = -kPad; cx < g_wcols; cx++) {
      if (!seen[cy + kPad][cx + kPad]) continue;
      for (int i = 0; i < 10; i++) {
        int x = cx + kPad + (i < 5 ? i - 2 : i - 7), y = cy + kPad + (i >= 5);
        if ((i == 2) || x < 0 || x >= g_wcols + kPad * 2 || y >= g_wrows + kPad * 2 || !seen[y][x]) continue;
        int border = ((g_wy + cy) >> 6) != ((g_wy + cy + 4) >> 6) ? ((g_wy + cy + 4) & ~63) - g_wy - cy : 0;
        // of those side by side, the one that has more of itself below the border
        if (i >= 5 || TreetopAt(cx, cy, border, 5) < TreetopAt(x - kPad, cy, border, 5) ||
            (TreetopAt(cx, cy, border, 5) == TreetopAt(x - kPad, cy, border, 5) && i > 2)) {
          seen[cy + kPad][cx + kPad] = 0;
          if (i < 5) seen[y][x] = 2;
          break;
        }
      }
    }
  }
  for (int cy = -kPad; cy < g_wrows; cy++) {
    for (int cx = -kPad; cx < g_wcols; cx++) {
      if (!seen[cy + kPad][cx + kPad]) continue;
      const WorldArea *own = NULL;
      uint16 bits = 0;
      int there = 0, inside = 0, open = 0, r, c;
      for (int i = 0; i < 30; i++) {
        int x = cx + i % 6, y = cy + i / 6;
        if (x < 0 || y < 0 || x >= g_wcols || y >= g_wrows) continue;
        inside++;
        if (g_wmap[y][x] == 0xffff || !TreetopTile(g_wmap[y][x], &r, &c) || r != i / 6 || c != i % 6) continue;
        there++, bits = g_wmap[y][x] & 0x1c00;
        own = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
      }
      if (!own) continue;
      for (int i = 0; i < 30; i++) {
        int x = cx + i % 6, y = cy + i / 6;
        if (x < 0 || y < 0 || x >= g_wcols || y >= g_wrows || g_wmap[y][x] == 0xffff) continue;
        // (nobody gets to the top of the hills by the desert)
        open += !g_wkind[y][x] && !attr[g_wmap[y][x] & 0x1ff] && (g_wmap[y][x] & 0x1ff) != 0xba;
      }
      if (open) continue;  // somebody could be there
      bool cut = there < inside, left = cx >= 6 - kPad && seen[cy + kPad][cx + kPad - 6];
      bool right = cx + 6 < g_wcols && seen[cy + kPad][cx + kPad + 6];
      // from the outline above it to the roots
      for (int i = 0; i < 8 * (kRowsAll - 2); i++) {
        static const uint8 kTile[9][4] = {  // by row: beyond the side, and three from there to the middle
          { 0, 0x3c, 0x3d, 0x3e }, { 0x0e, 0x00, 0x01, 0x02 }, { 0x0f, 0x10, 0x11, 0x12 }, { 0x1f, 0x20, 0x21, 0x22 },
          { 0x2f, 0x30, 0x31, 0x32 }, { 0x3f, 0x03, 0x04, 0x05 }, { 0x1d, 0x08, 0x09, 0x0a }, { 0x1e, 0x18, 0x19, 0x1a }, { 0, 0x28, 0x29, 0x2a } };
        int row = i / 8 - 1, col = i % 8 - 1, x = cx + col, y = cy + row;
        if (x < 0 || y < 0 || x >= g_wcols || y >= g_wrows || g_wmap[y][x] == 0xffff) continue;
        bool flip = col > 2, side = col < 0 || col > 5, body = row >= 0 && row < 5 && !side;
        int tile = kTile[row + 1][side ? 0 : flip ? 6 - col : col + 1], t = g_wmap[y][x] & 0x1ff;
        if ((side && !tile) || (col < 0 && left) || (col > 5 && right)) continue;
        // it took the place of another one: so does its outline, on the trees behind
        if (row < 0 && !side && seen[cy + kPad][cx + kPad] == 2 && t >= 0x13 && t <= 0x15) tile += 0x13 - 0x3c;
        bool mouth = t == 0x25 || t == 0x26 || t == 0x27 || t == 0x0b || t == 0x1b || t == 0x2b || t == 0x36 || t == 0x37 || t == 0x06;
        if (mouth) continue;  // of a way through the trees
        if (World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8) == own) {
          // here the drawing is right, unless another one came over it
          if (!g_wnover[y][x] || row > 5) continue;
          if (body && (!TreetopTile(g_wmap[y][x], &r, &c) || r != row || c != col)) continue;
        } else if (!body) {
          if (!attr[t] && !g_wkind[y][x] && t != 0xba) continue;
          if ((!cut || row > 5) && (g_wkind[y][x] == kWorldTree)) continue;
        }
        PutOver(x, y, tile, flip, own, bits);
      }
    }
  }
}

// Height of the ground at the left or right end of a column that stands on row |foot|.
// Neighbors have to agree, or the ground shows between them.
static float BaseAt(int x, int side, int foot) {
  float y = (g_wy + foot) * 8 + 2, h = WorldHeight((g_wx + x) * 8 + 4, y);
  return g_wjoined[foot][x + side] ? (h + WorldHeight((g_wx + x) * 8 + (side ? 12 : -4), y)) * 0.5f : h;
}

// Height of a house that stands on row |foot|, at a corner between its tiles.
static float HouseAt(int cx, int cy, int foot) {
  float sum = 0;
  int n = 0;
  for (int i = 0; i < 4; i++) {
    int x = cx - (i & 1), y = cy - (i >> 1);
    if (x < 0 || y < 0 || x >= g_wcols || y >= g_wrows || g_wkind[y][x] != kWorldHouse) continue;
    int f = g_wfoot[y][x];
    if (abs(f - foot) <= 4)
      sum += BaseAt(x, i & 1, f) + RiseOf(kWorldHouse, g_wcap[y][x], (f - cy) * 8), n++;
  }
  return n ? sum / n : 0;
}

static WorldSeam g_wseam[8];  // those in the piece
static int g_wnseam;

// A river that touches a cliff of the next area with no bank in between gets one like that on its other side.
static void MendBanks(void) {
  for (int x = -g_wx & 63; x < g_wcols; x += 64) {
    bool bank = false;  // on the row above
    for (int y = 0; x >= 6 && y < g_wrows - 1; y++) {
      uint16 *e = &g_wmap[y][x], below = g_wmap[y + 1][x];
      int t = e[0] & 0x41ff;
      bool open = (e[-1] & 0x1ff) == 0x1fe && (e[-2] & 0x1ff) == 0x1fe;
      if (bank && open && (below & 0x41ff) == 0x41c2) {  // and from here on along the one that is there
        e[-1] = below, e[-2] = below + 0x10;
      } else if (bank && open && t == 0x41c2) {
        e[-1] = e[0] + 0x10, e[-2] = e[0] + 0x11;
      } else if (bank && t == 0x41d2) {
        e[-1] = e[0] + 1, bank = false;
      } else if (open && (bank ? t >= 0x4040 && t < 0x4080 : t == 0x4064 || t == 0x4065 || t == 0x4074 || t == 0x4075) &&
                 (e[-5] & 0x41ff) == 0x1f2 && (e[-4] & 0x41ff) == 0x1c1) {
        // where the river gets narrow all at once there is one across, too
        if (!bank && y >= 3 && !((g_wy + y) & 63) && (e[-kMaxCols] & 0x1ff) == 0x1fe)
          for (int i = 0; i < 4 && x + i < g_wcols; i++)
            for (int k = 0; k < 3; k++)
              e[i - (k + 1) * kMaxCols] = (uint16[]){ 0x9e0, 0x1dc0, 0x1dd0 }[k] | (i & 1) << 14;
        e[-1] = e[-5] ^ 0x4000, e[-2] = e[-4] ^ 0x4000, bank = true;
      } else {
        bank = false;
      }
    }
  }
}

static void MendEdges(bool behind) {
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      int fx, fy, head = 0;
      if (!World_MendedFrom((savegame_is_darkworld & 0x40) != 0, g_wx + x, g_wy + y, &fx, &fy) || g_wmap[y][x] == 0xffff) continue;
      uint16 e = World_Tile(fx, fy, &head);
      if (e == 0xffff) continue;
      if (!behind && !g_wkind[y][x]) g_wmap[y][x] = e, g_wkind[y][x] = World_ObjectKind(e, head);
      if (behind && g_wkind[y][x] == kWorldTree) g_wcliff[y][x] = e;
    }
  }
}

static void FindSeams(void) {
  int n;
  const WorldSeam *s = World_Seams(&n);
  g_wnseam = 0;
  for (; n > 0 && g_wnseam < countof(g_wseam); n--, s++) {
    int x0 = s->across ? s->from : s->line, x1 = s->across ? s->to : s->line;
    int y0 = s->across ? s->line : s->from, y1 = s->across ? s->line : s->to;
    if (x1 > g_wx - 8 && x0 < g_wx + g_wcols + 8 && y1 > g_wy - 8 && y0 < g_wy + g_wrows + 8) g_wseam[g_wnseam++] = *s;
  }
}

// Height at the edge of a tile beside a line between two areas, from this side only.
static float SideHeight(bool across, int tile, float at) {
  int k = (int)floorf(at - 0.5f), over = across ? kWorldTiles : 1, along = across ? 1 : kWorldTiles;
  float f = at - 0.5f - k;
  k = IntMax(IntMin(k, kWorldTiles - 2), 0);
  return g_heights[tile * over + k * along] * (1 - f) + g_heights[tile * over + (k + 1) * along] * f;
}

// Where two areas don't draw a river or a cliff in the same place, each bends half the way to the other.
static float BendCorner(int x, int y, int cx, int cy, float *px, float *py, float h) {
  for (int i = 0; i < g_wnseam; i++) {
    const WorldSeam *s = &g_wseam[i];
    int c = s->across ? cy : cx, k = s->across ? cx : cy, own = s->across ? y : x;
    bool after = own >= s->line;
    float far = abs(c - s->line) / (4.0f + 2 * abs(s->shift)), out = IntMax(IntMax(s->from - k, k - s->to), 0) / (2.0f + 2 * abs(s->shift));
    if (s->held && k <= s->from) out = (s->from + 1 - k) * 0.5f;
    if (far >= 1 || out >= 1 || k >> 6 != s->from >> 6) continue;
    float power = (1 - far) * (1 - far) * (1 + 2 * far) * (1 - out);
    *(s->across ? px : py) += s->shift * (after ? -4 : 4) * power;
    if (c == s->line)
      h = (SideHeight(s->across, after ? c : c - 1, k) + SideHeight(s->across, after ? c - 1 : c, k + s->shift * (after ? -power : power))) * 0.5f;
  }
  return h;
}

static void EmitGround(int x, int y) {
  float p[4][3];
  static const uint8 kCorner[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  float u = x * 8, v = (y + g_wrows) * 8;
  for (int i = 0; i < 4; i++) {
    int tx = g_wx + x + kCorner[i][0], ty = g_wy + y + kCorner[i][1];
    float h = CornerHeight(tx, ty), px = tx * 8, py = ty * 8;
    if (g_wnseam) h = BendCorner(g_wx + x, g_wy + y, tx, ty, &px, &py, h);
    p[i][0] = px, p[i][1] = h * kHeightScale, p[i][2] = (py + h) * kDepthScale;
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

// Treetops grow together, but each column finds its own foot. For them to be one
// surface, without tears, the corners are shared: each takes the height the tiles
// around it agree on, and what is left of a step is spread over its neighbors.
static float g_wtop[kMaxRows + 1][kMaxCols + 1];
// For the light they are as round as one tree alone, whatever the spreading did:
// how much each corner faces up.
static float g_wup[kMaxRows + 1][kMaxCols + 1];

static void JoinTrees(void) {
  static uint8 fixed[kMaxRows + 1][kMaxCols + 1];  // 0: no tree here; 1: may move; 2: stands on the ground
  static float next[kMaxRows + 1][kMaxCols + 1], most[kMaxRows + 1][kMaxCols + 1];
  const uint8 *attr = GetMap8toTileAttr();
  for (int i = 0; i < (kMaxRows + 1) * (kMaxCols + 1); i++) most[0][i] = 1e6f;
  // Link can walk right below this one: it leans back from there, to stay behind him
  for (int y = 0; y < g_wrows - 2; y++) {
    for (int x = 0; x < g_wcols; x++) {
      if (g_wkind[y][x] != kWorldTree || g_wkind[y + 1][x] || g_wmap[y + 1][x] == 0xffff || attr[g_wmap[y + 1][x] & 0x1ff]) continue;
      // where two areas meet the drawings are just cut off
      if (World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8) != World_AreaAt((g_wx + x) * 8, (g_wy + y + 1) * 8)) continue;
      float ground = WorldHeight((g_wx + x) * 8 + 4, (g_wy + y + 1) * 8 + 2);
      for (int d = 0; d < 6 && y + 1 - d >= 0; d++)
        for (int i = 0; i < 2; i++)
          most[y + 1 - d][x + i] = fminf(most[y + 1 - d][x + i], ground + d * 8);
    }
  }
  for (int y = 0; y <= g_wrows; y++) {
    for (int x = 0; x <= g_wcols; x++) {
      float sum = 0, up = 0;
      int n = 0, stands = 0;
      for (int i = 0; i < 4; i++) {
        int tx = x - (i & 1), ty = y - (i >> 1);
        if (tx < 0 || ty < 0 || tx >= g_wcols || ty >= g_wrows || g_wkind[ty][tx] != kWorldTree) continue;
        int foot = g_wfoot[ty][tx];
        sum += WorldHeight((g_wx + tx) * 8 + 4, (g_wy + foot) * 8 + 2) + RiseOf(kWorldTree, g_wcap[ty][tx], (foot - y) * 8);
        float rise = 8 * expf(-(foot - y) * 8.0f / g_wcap[ty][tx]), back = (8 - rise) * kDepthScale;
        up += back / sqrtf(back * back + rise * rise * kHeightScale * kHeightScale);
        n++, stands += foot == y;
      }
      fixed[y][x] = !n ? 0 : stands == n ? 2 : 1;
      g_wup[y][x] = n ? up / n : 0;
      g_wtop[y][x] = n ? fminf(sum / n, most[y][x]) : 0;
    }
  }
  for (int pass = 0; pass < 10; pass++) {
    memcpy(next, g_wup, sizeof(next));
    for (int y = 0; y <= g_wrows; y++)
      for (int x = 1; x < g_wcols; x++)
        if (fixed[y][x] == 1 && fixed[y][x - 1] && fixed[y][x + 1])
          next[y][x] = g_wup[y][x] * 0.5f + (g_wup[y][x - 1] + g_wup[y][x + 1]) * 0.25f;
    memcpy(g_wup, next, sizeof(next));
    memcpy(next, g_wtop, sizeof(next));
    for (int y = 0; y <= g_wrows; y++) {
      for (int x = 1; x < g_wcols; x++) {
        if (fixed[y][x] != 1 || !fixed[y][x - 1] || !fixed[y][x + 1]) continue;
        next[y][x] = fminf(g_wtop[y][x] * 0.5f + (g_wtop[y][x - 1] + g_wtop[y][x + 1]) * 0.25f, most[y][x]);
      }
    }
    memcpy(g_wtop, next, sizeof(next));
  }
}

static void EmitTree(int x, int y) {
  static const uint8 kCorner[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  float p[4][3], t[4][2], up[4];
  for (int i = 0; i < 4; i++) {
    int cx = kCorner[i][0], cy = kCorner[i][1];
    float h = g_wtop[y + cy][x + cx];
    p[i][0] = (g_wx + x + cx) * 8, p[i][1] = h * kHeightScale, p[i][2] = ((g_wy + y + cy) * 8 + h) * kDepthScale;
    t[i][0] = x * 8 + (cx ? 7.96f : 0.04f), t[i][1] = y * 8 + (cy ? 7.96f : 0.04f);
    up[i] = 2 + g_wup[y + cy][x + cx];  // above 2: see the shader
  }
  Quad(p, t, up);
}

// The big rocks that take gloves to lift: 4x4 tiles. Tells which of them this
// one is, or -1.
static int BoulderTile(int x, int y) {
  static const uint8 kRow[4] = { 0, 0x10, 0x10, 0 }, kCol[4] = { 0, 1, 1, 0 };
  int t = g_wmap[y][x] & 0x1ff, first = t >= 0x1a8 ? 0x1a8 : 0x186;
  if (g_wkind[y][x] != kWorldRock) return -1;
  for (int i = 0; i < 16; i++) {
    int x0 = x - (i & 3), y0 = y - (i >> 2), n = 0;
    if (t != first + kRow[i >> 2] + kCol[i & 3] || x0 < 0 || y0 < 0 || x0 + 4 > g_wcols || y0 + 4 > g_wrows) continue;
    // the mirrored half tells a rock from the next one beside it
    while (n < 16 && (g_wmap[y0 + (n >> 2)][x0 + (n & 3)] & 0x1ff) == first + kRow[n >> 2] + kCol[n & 3] &&
           !(g_wmap[y0 + (n >> 2)][x0 + (n & 3)] & 0x4000) == !(n & 2)) n++;
    if (n == 16) return i;
  }
  return -1;
}

// A round stone that shows this drawing when seen at the angle of the game: the
// spot at (x, y) from its middle, both from -1 to 1, is on the near side of it.
static void BoulderSpot(float x, float y, float *h) {
  *h = 8 - 8 * y + 16 * sqrtf(fmaxf(1 - x * x - y * y, 0));
}

static void EmitBoulder(int x, int y, int tile) {
  enum { kParts = 4 };
  int x0 = x - (tile & 3), y0 = y - (tile >> 2);
  float base = WorldHeight((g_wx + x0) * 8 + 16, (g_wy + y0) * 8 + 28);
  for (int i = 0; i < kParts * kParts; i++) {
    float p[4][3], t[4][2];
    for (int k = 0; k < 4; k++) {
      float cx = (i % kParts + (k == 1 || k == 2)) * 8.0f / kParts, cy = (i / kParts + (k >= 2)) * 8.0f / kParts, h;
      BoulderSpot(((tile & 3) * 8 + cx) / 16 - 1, ((tile >> 2) * 8 + cy) / 16 - 1, &h);
      p[k][0] = (g_wx + x) * 8 + cx, p[k][1] = (base + h) * kHeightScale, p[k][2] = ((g_wy + y) * 8 + cy + base + h) * kDepthScale;
      t[k][0] = x * 8 + fminf(fmaxf(cx, 0.04f), 7.96f), t[k][1] = y * 8 + fminf(fmaxf(cy, 0.04f), 7.96f);
    }
    Quad(p, t, (float[4]){ 1, 1, 1, 1 });
  }
}

static uint32 Scramble(uint32 v);

// The flat rocks, several tiles wide and of any outline. Rows each of them covers.
static uint8 g_wrock[kMaxRows][kMaxCols][2];

static void FindRocks(void) {
  static int stack[kMaxRows * kMaxCols];
  memset(g_wrock, 0, sizeof(g_wrock));
  for (int i = 0; i < g_wrows * g_wcols; i++) {
    int y = i / g_wcols, x = i % g_wcols, n = 1, top = y, foot = y + 1;
    if (g_wkind[y][x] != kWorldSlab || g_wrock[y][x][1]) continue;
    stack[0] = i, g_wrock[y][x][1] = 1;
    for (int k = 0; k < n; k++) {
      int ty = stack[k] / g_wcols, tx = stack[k] % g_wcols;
      foot = IntMax(foot, ty + 1);
      for (int j = 0; j < 4; j++) {
        int ny = ty + (j == 0) - (j == 1), nx = tx + (j == 2) - (j == 3);
        if (nx < 0 || ny < 0 || nx >= g_wcols || ny >= g_wrows || g_wkind[ny][nx] != kWorldSlab || g_wrock[ny][nx][1]) continue;
        g_wrock[ny][nx][1] = 1, stack[n++] = ny * g_wcols + nx;
      }
    }
    for (int k = 0; k < n; k++) g_wrock[stack[k] / g_wcols][stack[k] % g_wcols][0] = top, g_wrock[stack[k] / g_wcols][stack[k] % g_wcols][1] = foot;
  }
}

// How high a rock is at a spot of its drawing, in pixels: round at the rim and
// uneven on top, so that the light finds its faces.
static float RockSpot(float x, float y, int top, int foot) {
  enum { kRound = 24, kFace = 12 };
  int tx = (int)floorf(x / 8), ty = (int)floorf(y / 8);
  float e = kRound * kRound;
  for (int j = ty - 4; j <= ty + 4; j++) {
    for (int i = tx - 4; i <= tx + 4; i++) {
      if (i >= 0 && j >= 0 && i < g_wcols && j < g_wrows && g_wkind[j][i] == kWorldSlab) continue;
      float dx = fmaxf(fmaxf(i * 8 - x, x - i * 8 - 8), 0), dy = fmaxf(fmaxf(j * 8 - y, y - j * 8 - 8), 0);
      e = fminf(e, dx * dx + dy * dy);
    }
  }
  float in = 1 - sqrtf(e) / kRound, round = sqrtf(fmaxf(1 - in * in, 0));
  float deep = (foot - top) * 8, lean = fminf(deep * 0.3f, 16) * (foot * 8 - y) / deep;
  // it breaks into flat faces: every other square is split the other way
  float wx = (g_wx * 8 + x) / kFace, wy = (g_wy * 8 + y) / kFace, at[4];
  int cx = (int)wx, cy = (int)wy, odd = cx + cy & 1;
  for (int i = 0; i < 4; i++)
    at[i] = (Scramble((cx + ((i & 1) ^ odd)) * 7919 + (cy + (i >> 1)) * 104729) & 255) / 255.0f;
  float u = wx - cx, v = wy - cy;
  if (odd) u = 1 - u;
  float bump = u > v ? at[0] + (at[1] - at[0]) * u + (at[3] - at[1]) * v : at[0] + (at[2] - at[0]) * v + (at[3] - at[2]) * u;
  return lean + round * (12 + 11 * bump);
}

static void EmitRock(int x, int y) {
  enum { kParts = 2 };
  int top = g_wrock[y][x][0], foot = g_wrock[y][x][1];
  for (int i = 0; i < kParts * kParts; i++) {
    float p[4][3], t[4][2], shade[4];
    for (int k = 0; k < 4; k++) {
      float cx = (i % kParts + (k == 1 || k == 2)) * 8.0f / kParts, cy = (i / kParts + (k >= 2)) * 8.0f / kParts;
      float h = RockSpot(x * 8 + cx, y * 8 + cy, top, foot), wx = (g_wx + x) * 8 + cx, wy = (g_wy + y) * 8 + cy;
      float all = WorldHeight(wx, wy + h) + h;
      p[k][0] = wx, p[k][1] = all * kHeightScale, p[k][2] = (wy + all) * kDepthScale;
      t[k][0] = x * 8 + fminf(fmaxf(cx, 0.04f), 7.96f), t[k][1] = y * 8 + fminf(fmaxf(cy, 0.04f), 7.96f);
      shade[k] = 0.72f + 0.36f * fminf(h / 24, 1);
    }
    Quad(p, t, shade);
  }
}

// In the garden of the castle there are rows of round stones, three tiles wide and
// one stone every two tiles. Tells which column of a row this is, or -1.
static int MoundTile(int x, int y) {
  if (x < 0 || y < 0 || x >= g_wcols || y >= g_wrows || g_wkind[y][x] != kWorldBlock || g_dark_land) return -1;
  int e = g_wmap[y][x], t = e & 0x1ff;
  const WorldArea *area = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  if (!area || area->area != 0x1b) return -1;
  if (t >= 0x137 && t <= 0x139) return 1;
  return t == 0x106 || t == 0x116 || t == 0x126 || t == 0x136 ? e & 0x4000 ? 2 : 0 : -1;
}

static void EmitMound(int x, int y, int col) {
  enum { kParts = 4 };
  int left = IntMax(x - col, 0), row = g_wmap[y][left] & 0x1ff, top = y, foot = y;
  // another row may follow right below
  while (top > 0 && (g_wmap[top][left] & 0x1ff) != 0x106 && MoundTile(left, top - 1) == 0) top--;
  while (foot < g_wrows - 1 && (g_wmap[foot][left] & 0x1ff) != 0x136 && MoundTile(left, foot + 1) == 0) foot++;
  float phase = row == 0x116 || row == 0x136 ? 8 : 0;
  for (int i = 0; i < kParts * kParts; i++) {
    float p[4][3], t[4][2], shade[4];
    for (int k = 0; k < 4; k++) {
      float cx = (i % kParts + (k == 1 || k == 2)) * 8.0f / kParts, cy = (i / kParts + (k >= 2)) * 8.0f / kParts;
      float a = (col * 8 + cx - 12) / 10, b = fmodf(phase + cy + 2, 16) / 8 - 1, past = (y - top) * 8 + cy, s = (foot + 1 - y) * 8 - cy;
      // round across, with a dent between each two, and round at the far end
      float h = 1 + fmaxf(1 - a * a, 0) * (11 + 7 * (1 - b * b));
      if (past < 6) h *= 0.55f + 0.45f * sqrtf(1 - (1 - past / 6) * (1 - past / 6));
      h = fminf(h, s);
      float wx = (g_wx + x) * 8 + cx, wy = (g_wy + y) * 8 + cy, all = WorldHeight(wx, wy + h) + h;
      p[k][0] = wx, p[k][1] = all * kHeightScale, p[k][2] = (wy + all) * kDepthScale;
      t[k][0] = x * 8 + fminf(fmaxf(cx, 0.04f), 7.96f), t[k][1] = y * 8 + fminf(fmaxf(cy, 0.04f), 7.96f);
      shade[k] = 0.70f + 0.36f * fminf(h / 18, 1);
    }
    Quad(p, t, shade);
  }
}

// A rib cage, six tiles across and open below: an arch over the way.
static void EmitRibs(int x, int y) {
  enum { kParts = 2 };
  int t = g_wmap[y][x] & 0x1ff;
  int col = t == 0x150 || t == 0x160 || t == 0x100 ? 0 : t == 0x13f || t == 0x10e || t == 0x11e ? 1 : 2;
  if (g_wmap[y][x] & 0x4000) col = 5 - col;
  float x0 = (g_wx + x) * 8, mid = x0 - col * 8 + 24;
  for (int i = 0; i < kParts; i++) {
    float p[4][3], uv[4][2], up[4];
    for (int k = 0; k < 4; k++) {
      float cx = (i + (k == 1 || k == 2)) * 8.0f / kParts, wy = (g_wy + y + (k >= 2)) * 8, a = (x0 + cx - mid) / 24;
      float round = 1 - powf(fabsf(a), 2.5f);
      float h = fmaxf(WorldHeight(mid, wy) + g_wcap[y][x] * round, WorldHeight(x0 + cx, wy));
      p[k][0] = x0 + cx, p[k][1] = h * kHeightScale, p[k][2] = (wy + h) * kDepthScale;
      uv[k][0] = x * 8 + fminf(fmaxf(cx, 0.04f), 7.96f), uv[k][1] = y * 8 + (k >= 2 ? 7.96f : 0.04f);
      up[k] = 2.35f + 0.6f * round;
    }
    Quad(p, uv, up);
  }
}

// The tower on top of the mountain goes up in steps, each with a terrace around it.
// Tells on which step a tile is, from 1, or 0 if it's no part of the tower.
enum { kTowerLeft = 272, kTowerRight = 301, kTowerFoot = 24 };
static int TowerStep(int x, int y) {
  int tx = g_wx + x, ty = g_wy + y;
  if (x < 0 || x >= g_wcols || tx < kTowerLeft || tx > kTowerRight || ty < 0 || ty >= kTowerFoot) return 0;
  if (g_wkind[y][x] != kWorldBlock && g_wkind[y][x] != kWorldHouse) return 0;
  const WorldArea *a = World_AreaAt(tx * 8, ty * 8);
  if (!a || a->area != 3) return 0;
  int in = IntMin(tx - kTowerLeft, kTowerRight - tx);
  return in < 2 ? 1 : IntMin(in, 5);
}

// How high the upper edge of row |ty| is there: the walls are upright, the terraces level.
static float TowerRise(int step, int ty) {
  float h = 0;
  for (int i = 0, foot = kTowerFoot; i < step; i++, foot -= 5)
    h += 8 * IntMax(IntMin(foot - (i ? 1 : 0) - ty, i ? 3 : 4), 0);
  return h;
}

static void EmitTower(int x, int y, int step) {
  float x0 = (g_wx + x) * 8, u = x * 8, v = y * 8, t[2][2], z[2][2], base[2];
  for (int i = 0; i < 2; i++) {
    base[i] = WorldHeight(x0 + i * 8, kTowerFoot * 8 + 2);
    for (int j = 0; j < 2; j++) {
      float h = base[i] + TowerRise(step, g_wy + y + j);
      t[j][i] = h * kHeightScale, z[j][i] = ((g_wy + y + j) * 8 + h) * kDepthScale;
    }
  }
  float rise = TowerRise(step, g_wy + y) - TowerRise(step, g_wy + y + 1), up = rise > 0 ? 2 : 3;
  Quad((float[4][3]){ {x0, t[0][0], z[0][0]}, {x0 + 8, t[0][1], z[0][1]}, {x0 + 8, t[1][1], z[1][1]}, {x0, t[1][0], z[1][0]} },
       (float[4][2]){ {u + 0.04f, v + 0.04f}, {u + 7.96f, v + 0.04f}, {u + 7.96f, v + 7.96f}, {u + 0.04f, v + 7.96f} }, (float[4]){ up, up, up, up });
  if (rise > 0) return;
  // its side, down to the terrace next to it or to the ground
  for (int i = 0; i < 2; i++) {
    int next = TowerStep(i ? x + 1 : x - 1, y);
    float low = next ? TowerRise(next, 0) : 0;
    if (low >= TowerRise(step, g_wy + y)) continue;
    float sx = x0 + i * 8, su = i ? u + 3.5f : u + 4.5f;
    low = (base[i] + low) * kHeightScale;
    Quad((float[4][3]){ {sx, t[0][i], z[0][i]}, {sx, t[1][i], z[1][i]}, {sx, low, z[1][i]}, {sx, low, z[0][i]} },
         (float[4][2]){ {su, v + 0.5f}, {su, v + 7.5f}, {su, v + 7.5f}, {su, v + 0.5f} }, (float[4]){ 0.75f, 0.75f, 0.5f, 0.5f });
  }
}

// What the drawing of a palace leaves out: the wall over its door and the feet of the columns behind other things.
static void EmitPalaceGap(int x, int y, int foot, const float base[2]) {
  const Palace *p = PalaceAt(g_wx + x, g_wy + y);
  if (!p) return;
  int h = (foot - y - 1) * 8, b = 0, v = y - 1;
  if (g_wkind[y][x] == kWorldHouse) {
    if (g_wkind[y - 1][x] != kWorldBlock) return;
    b = h + 8, h = g_wcap[y - 1][x], v = y;
  } else if (g_wcap[y][x] != kPalaceCap || h >= kPalaceCap || (y + 1 < g_wrows && g_wkind[y + 1][x] == kWorldBlock && g_wfoot[y + 1][x] == foot)) {
    return;
  }
  float x0 = (g_wx + x) * 8, z = (g_wy + foot) * 8, u = x * 8;
  for (; b < h; b += 8) {
    float p[4][3];
    for (int i = 0; i < 4; i++) {
      int side = i == 1 || i == 2;
      p[i][0] = x0 + side * 8, p[i][1] = (base[side] + (i < 2 ? IntMin(b + 8, h) : b)) * kHeightScale, p[i][2] = (z + base[side]) * kDepthScale;
    }
    Quad(p, (float[4][2]){ {u + 0.04f, v * 8 + 0.04f}, {u + 7.96f, v * 8 + 0.04f}, {u + 7.96f, v * 8 + 7.96f}, {u + 0.04f, v * 8 + 7.96f} }, (float[4]){ 2, 2, 2, 2 });
  }
}

// What has one level top, however its columns end.
static bool IsLevel(int x, int y) {
  return g_wcap[y][x] == kPalaceCap || g_wcap[y][x] == kTempleCap || (g_wcap[y][x] == 16 && (IsHedge(x, y) || IsIcePalace(x, y)));
}

static bool IsTall(int x, int y) {
  int k = y < g_wrows ? g_wkind[y][x] : 0;
  return k == kWorldBlock || k == kWorldHouse || k == kWorldTree;
}

// The side of a hedge or wall under one tile of its top, with what its front shows.
static void EmitBlockSide(int x, int y, int side, float h, float z1, float z0, float b1, float b0) {
  // the top lies further down than its tile: what matters is what stands next to it there
  int nx = side ? x + 1 : x - 1, at = y + (int)(h / 8), foot = g_wfoot[y][x];
  // under the roof over the stairs of the second palace there is nothing
  bool stairs = g_wcap[y][x] == kPalaceCap && (g_wx + nx == 490 || g_wx + nx == 491) && (g_wx + x == 489 || g_wx + x == 492);
  if (!stairs && IsTall(nx, y) && g_wfoot[y][nx] >= foot) return;
  if (IsTall(nx, at) && (at + 1 >= foot || ((int)h & 7) == 0 || IsTall(nx, at + 1))) return;
  float sx = (g_wx + x + side) * 8, u0 = x * 8 + (side ? 3.96f : 4.04f), u1 = x * 8 + (side ? 0.04f : 7.96f);
  // four pixels of the front, there and back
  if (y & 1) { float u = u0; u0 = u1, u1 = u; }
  int row = IntMin(foot, g_wrows) - 1;
  while (row > y && (g_wkind[row][x] != kWorldBlock || g_wfoot[row][x] != foot)) row--;  // its foot may be hidden
  // nor does a statue in front of the pyramid go on around the corner
  const WorldArea *area = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  while (row > y && area && area->area == 0x5b && (g_wmap[row][x] ^ g_wmap[y][x]) & 0x1c00) row--;
  for (int k = 0; k * 8 < h; k++) {
    float a = k * 8, b = fminf(a + 8, h), v = row * 8 + 7.96f, w = row * 8 + 8.04f - (b - a);
    float low = 0.55f + 0.25f * a / h, top = 0.55f + 0.25f * b / h;
    Quad((float[4][3]){ {sx, (b1 + b) * kHeightScale, z1}, {sx, (b0 + b) * kHeightScale, z0}, {sx, (b0 + a) * kHeightScale, z0}, {sx, (b1 + a) * kHeightScale, z1} },
         (float[4][2]){ {u0, w}, {u1, w}, {u1, v}, {u0, v} }, (float[4]){ top, top, low, low });
    if (row > 0 && g_wkind[row - 1][x] == kWorldBlock && g_wfoot[row - 1][x] == foot &&
        !(g_wcap[y][x] == kPalaceCap && IsPalaceRoof(g_wmap[row - 1][x] & 0x1ff))) row--;
  }
}

// The stones of the maze are small pyramids seen from above, in four tiles.
static bool IsPyramidStone(int x, int y) {
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  int t = g_wmap[y][x] & 0x1ff;
  return a && a->area == 0x5e && g_wkind[y][x] && (t == 0x14e || t == 0x15e);
}

static void EmitPyramidStone(int x, int y) {
  static const uint8 kAt[4][2] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
  // the corner in the middle of the stone, and the one across from it, where the quad is folded
  bool right = g_wmap[y][x] & 0x4000, low = (g_wmap[y][x] & 0x1ff) == 0x15e;
  int top = low ? (right ? 0 : 1) : (right ? 3 : 2), first = top & 1;
  float p[4][3], uv[4][2];
  for (int i = 0; i < 4; i++) {
    int k = (i + first) & 3;
    float wx = (g_wx + x + kAt[k][0]) * 8, wy = (g_wy + y + kAt[k][1]) * 8, h = WorldHeight(wx, wy) + (k == top ? 9 : 0.3f);
    p[i][0] = wx, p[i][1] = h * kHeightScale, p[i][2] = (wy + h) * kDepthScale;
    uv[i][0] = (x + kAt[k][0]) * 8, uv[i][1] = (y + kAt[k][1]) * 8;
  }
  Quad(p, uv, (float[4]){ 1, 1, 1, 1 });
}

// The short rail at the back of a gap between two terraces of the pyramid is as tall as they are.
// Gives the height of their tops next to it, or -1000.
static float PyramidRail(int x, int y) {
  const WorldArea *a = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  int t = g_wmap[y][x] & 0x1ff, foot = g_wfoot[y][x];
  if (!a || a->area != 0x5b || g_wkind[y][x] != kWorldBlock || (t != 0x164 && t != 0x174) || foot - y != (t == 0x164 ? 2 : 1)) return -1000;
  float best = -1000;
  int sides = 0, wide = 0;
  for (int i = -1; i <= 1; i += 2) {
    for (int n = x + i, k = 0; k < 3 && n >= 0 && n < g_wcols && g_wkind[y][n] == kWorldBlock; n += i, k++) {
      if (g_wfoot[y][n] <= foot + 1) {
        wide++;
        continue;
      }
      sides++;
      best = fmaxf(best, BaseAt(n, i < 0, g_wfoot[y][n]) + RiseOf(kWorldBlock, g_wcap[y][n], (g_wfoot[y][n] - y) * 8));
      break;
    }
  }
  return sides == 2 && wide < 3 ? best : -1000;  // the rail around the top is a low one
}

static void EmitPyramidRail(int x, int y, float h) {
  float x0 = (g_wx + x) * 8, u0 = x * 8 + 0.04f, u1 = x * 8 + 7.96f, v0 = y * 8 + 0.04f, v1 = y * 8 + 7.96f;
  float back = (g_wy + y) * 8 + h, top = h * kHeightScale;
  if ((g_wmap[y][x] & 0x1ff) == 0x164) {
    float z0 = back * kDepthScale, z1 = (back + 8) * kDepthScale;
    Quad((float[4][3]){ {x0, top, z0}, {x0 + 8, top, z0}, {x0 + 8, top, z1}, {x0, top, z1} },
         (float[4][2]){ {u0, v0}, {u1, v0}, {u1, v1}, {u0, v1} }, (float[4]){ 1, 1, 1, 1 });
    return;
  }
  float ground = WorldHeight(x0 + 4, back), z = back * kDepthScale;
  for (float a = h; a > ground; a -= 8) {
    float b = fmaxf(a - 8, ground);
    Quad((float[4][3]){ {x0, a * kHeightScale, z}, {x0 + 8, a * kHeightScale, z}, {x0 + 8, b * kHeightScale, z}, {x0, b * kHeightScale, z} },
         (float[4][2]){ {u0, v0}, {u1, v0}, {u1, v0 + a - b - 0.08f}, {u0, v0 + a - b - 0.08f} }, (float[4]){ 1, 1, 1, 1 });
  }
}

static void EmitThing(int x, int y) {
  float rail = PyramidRail(x, y);
  if (rail > -1000) {
    EmitPyramidRail(x, y, rail);
    return;
  }
  if (IsPyramidStone(x, y)) {
    EmitPyramidStone(x, y);
    return;
  }
  if (g_wkind[y][x] == kWorldRibs) {
    EmitRibs(x, y);
    return;
  }
  int boulder = BoulderTile(x, y);
  if (boulder >= 0) {
    EmitBoulder(x, y, boulder);
    return;
  }
  if (g_wkind[y][x] == kWorldSlab) {
    EmitRock(x, y);
    return;
  }
  int mound = MoundTile(x, y);
  if (mound >= 0) {
    EmitMound(x, y, mound);
    return;
  }
  int step = TowerStep(x, y);
  if (step) {
    EmitTower(x, y, step);
    return;
  }
  int kind = g_wkind[y][x], foot = g_wfoot[y][x];
  if (kind == kWorldTree) {
    EmitTree(x, y);
    return;
  }
  float s1 = (foot - y) * 8, s0 = s1 - 8, h1 = RiseOf(kind, g_wcap[y][x], s1), h0 = RiseOf(kind, g_wcap[y][x], s0);
  float x0 = (g_wx + x) * 8, x1 = x0 + 8, u = x * 8, v = y * 8;
  float base[2], t1[2], t0[2], z1[2], z0[2];
  bool level = kind == kWorldBlock && IsLevel(x, y);
  for (int i = 0; i < 2; i++) {
    base[i] = BaseAt(x, i, foot);
    float a = base[i] + h1, b = base[i] + h0;
    // one top over columns that end on different rows: each corner goes by the ground below it
    if (level) {
      a = h1 + WorldHeight(x0 + i * 8, IntMin((g_wy + foot) * 8, (g_wy + y) * 8 + g_wcap[y][x]));
      b = h0 + WorldHeight(x0 + i * 8, IntMin((g_wy + foot) * 8, (g_wy + y + 1) * 8 + g_wcap[y][x]));
    }
    if (kind == kWorldHouse) a = HouseAt(x + i, y, foot), b = HouseAt(x + i, y + 1, foot);
    z1[i] = ((g_wy + y) * 8 + a) * kDepthScale, z0[i] = ((g_wy + y + 1) * 8 + b) * kDepthScale;
    t1[i] = a * kHeightScale, t0[i] = b * kHeightScale;
  }
  // the light takes it for level, whatever the ground does: above 2, see the shader
  float rise = h1 - h0, back = (8 - rise) * kDepthScale;
  float up = 2 + back / sqrtf(back * back + rise * rise * kHeightScale * kHeightScale);
  Quad((float[4][3]){ {x0, t1[0], z1[0]}, {x1, t1[1], z1[1]}, {x1, t0[1], z0[1]}, {x0, t0[0], z0[0]} },
       (float[4][2]){ {u + 0.04f, v + 0.04f}, {u + 7.96f, v + 0.04f}, {u + 7.96f, v + 7.96f}, {u + 0.04f, v + 7.96f} }, (float[4]){ up, up, up, up });
  EmitPalaceGap(x, y, foot, base);
  // the sides of what is more than a front
  if (kind != kWorldHouse && kind != kWorldBlock) return;
  if (back < 0.5f) return;
  if (kind == kWorldBlock && g_wcap[y][x] != 28 && !IsLevel(x, y)) return;  // narrow: a statue
  const WorldArea *area = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  if (area && area->area == 0x30 && (g_wmap[y][x] & 0x1ff) >= 0x100) return;  // the stone faces are round
  for (int i = 0; i < 2; i++) {
    int nx = i ? x + 1 : x - 1;
    if (nx < 0 || nx >= g_wcols) continue;
    if (kind == kWorldBlock) {
      EmitBlockSide(x, y, i, h1, z1[i], z0[i], t1[i] / kHeightScale - h1, t0[i] / kHeightScale - h0);
      continue;
    }
    if (IsTall(nx, y)) continue;  // a bush doesn't hide it
    float sx = i ? x1 : x0, su = i ? u + 3.5f : u + 4.5f, low = base[i] * kHeightScale;
    Quad((float[4][3]){ {sx, t1[i], z1[i]}, {sx, t0[i], z0[i]}, {sx, low, z0[i]}, {sx, low, z1[i]} },
         (float[4][2]){ {su, v + 0.5f}, {su, v + 7.5f}, {su, v + 7.5f}, {su, v + 0.5f} }, (float[4]){ 0.75f, 0.75f, 0.5f, 0.5f });
  }
}

// What has the color of the ground is cut out of a thing only where it is open to
// the outside. Those pixels come in with alpha 1.
static void CutOutside(void) {
  static int stack[kMaxTexW * kMaxRows * 8];
  const int kW = g_wcols * 8, kH = g_wrows * 8;
  int n = 0;
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      if (!g_wkind[y][x]) continue;
      bool open[4] = { y == 0 || !g_wkind[y - 1][x] || (g_wkind[y][x] == kWorldRock && g_wkind[y - 1][x] == kWorldTree), y == g_wrows - 1 || !g_wkind[y + 1][x],
                       x == 0 || !g_wkind[y][x - 1], x == g_wcols - 1 || !g_wkind[y][x + 1] };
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
  const int kStride = g_wcols * 32;
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      uint8 *px = g_world_px + y * 8 * kStride + x * 32;
      World_DrawTile(px, kStride, g_wx + x, g_wy + y, g_wmap[y][x], lut);
      uint8 *under = px + g_wrows * 8 * kStride;
      if (!g_wkind[y][x]) {
        for (int i = 0; i < 8; i++) memcpy(under + i * kStride, px + i * kStride, 32);
        continue;
      }
      World_DrawTile(under, kStride, g_wx + x, g_wy + y, g_wfill[y][x], lut);
      // the ground around the thing isn't part of it
      uint8 ground[3];
      memcpy(ground, under + 3 * kStride + 12, 3);
      if (g_wcliff[y][x]) World_DrawTile(under, kStride, g_wx + x, g_wy + y, g_wcliff[y][x], lut);
      int t = g_wmap[y][x] & 0x1ff;
      bool solid = IsHedge(x, y) && ((t >= 0x12c && t <= 0x12e) || t == 0x153);  // the middle of its top
      for (int i = 0; i < 64; i++) {
        uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4;
        if (solid && d[3] == 254) memcpy(d, i & 7 ? d - 4 : d + 4, 3), d[3] = 255;  // no holes in it
        if (!solid && (d[3] == 254 || !memcmp(d, ground, 3))) memcpy(d, ground, 3), d[3] = 1;
      }
      if (g_wkind[y][x] == kWorldRibs) {
        // all but the bones is the ground in their shadow
        for (int i = 0; i < 64; i++) {
          uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4, *u = d + g_wrows * 8 * kStride;
          bool open = d[3] == 1 || (d[1] > d[2] * 5 / 4 && d[0] + d[1] > 130);
          if (open && d[3] != 1) memcpy(u, d, 3);
          if (open) d[3] = 0;
        }
        continue;
      }
      if (g_wkind[y][x] != kWorldStump) continue;
      // nor is the shadow around the roots, the only green there is
      uint8 plain[3][32], raw[8 * 32];
      for (int i = 0; i < 96; i++) plain[i / 32][i % 32] = i % 32;
      World_DrawTile(raw, 32, g_wx + x, g_wy + y, g_wmap[y][x], plain);
      for (int i = 0; i < 64; i++) {
        uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4;
        if (d[3] == 1 || raw[i * 4 + 1] <= raw[i * 4]) continue;
        memcpy(d + g_wrows * 8 * kStride, d, 3), d[3] = 1;
      }
    }
  }
  for (int i = g_wrows * 8 * (g_wcols * 8); i < 2 * g_wrows * 8 * (g_wcols * 8) && g_sunset; i++)
    if (g_world_px[i * 4 + 3] == 254) g_world_px[i * 4 + 3] = 0;  // the sky is seen there
  for (int y = 0; y < g_wrows; y++) {
    for (int x = 0; x < g_wcols; x++) {
      if (!g_wnover[y][x]) continue;
      uint8 *px = g_world_px + y * 8 * kStride + x * 32, *under = px + g_wrows * 8 * kStride;
      uint8 top[8 * 32], ground[8 * 32];
      if (g_wbare[y][x]) {
        World_DrawTile(under, kStride, g_wx + x, g_wy + y, g_wmap[y][x], lut);
        for (int i = 0; i < 64; i++) px[(i >> 3) * kStride + (i & 7) * 4 + 3] = 0;
      }
      for (int k = 0; k < g_wnover[y][x]; k++) {
        const Over *o = &g_wover[y][x][k];
        World_DrawTile(top, 32, o->x, o->y, o->tile, lut);
        World_DrawTile(ground, 32, o->x, o->y, 0x3c | (o->tile & 0x1c00), lut);  // its corner is ground
        for (int i = 0; i < 64; i++) {
          uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4;
          if (memcmp(top + i * 4, ground, 3)) memcpy(d, top + i * 4, 3), d[3] = 255;
        }
      }
    }
  }
  CutOutside();
  g_world_dirty = true;
}

// The game draws the top of the gates of the castle over whoever goes through them.
static bool IsGate(int x, int y) {
  int tx = (x >> 3) - g_wx, ty = (y >> 3) - g_wy;
  if (tx < 0 || ty < 0 || tx >= g_wcols || ty >= g_wrows || g_wkind[ty][tx]) return false;
  return g_wmap[ty][tx] != 0xffff && g_wmap[ty][tx] & 0x2000 && World_IsCastle(x >> 3, y >> 3);
}

// (x, y): the upper left corner of the piece in the drawing of the game.
static void HideByGate(uint8 *cell, int size, int x, int y) {
  for (int i = 0; i < size * size; i++)
    if (IsGate(x + i % size, y + i / size)) cell[(i / size * kAtlasW + i % size) * 4 + 3] = 0;
}

// Height of whoever stands there, which may be on the stairs of the tower.
static float StandHeight(float x, float y) {
  int ty = (int)floorf(y / 8), step = TowerStep((int)floorf(x / 8) - g_wx, ty - g_wy);
  if (!step) return WorldHeight(x, y);
  float f = y / 8 - ty;
  return WorldHeight(x, kTowerFoot * 8 + 2) + TowerRise(step, ty) * (1 - f) + TowerRise(step, ty + 1) * f;
}

static float WorldFootZ(float x, float foot, float air) {
  float z = foot + StandHeight(x, foot);
  // clear of the cliff he jumps from, or whose face he is at
  for (float y = foot - air; y < foot + 2; y += 4)
    z = fmaxf(z, y + StandHeight(x, y) + 2);
  // in the door of a house: not behind its front
  int tx = (int)(x / 8) - g_wx, ty = (int)((foot - 4) / 8) - g_wy;
  if (tx >= 0 && ty >= 0 && tx < g_wcols && ty < g_wrows && g_wkind[ty][tx] == kWorldHouse &&
      GetMap8toTileAttr()[g_wmap[ty][tx] & 0x1ff] == 0) {
    int f = g_wfoot[ty][tx] + g_wy;
    z = fmaxf(z, f * 8 + WorldHeight(x, f * 8 + 2) + 1);
  }
  return z * kDepthScale;
}

// How high Link is above the spot his shadow is on.
static int LinkAir(void) {
  // after a blow the game keeps the one below the ground as 0xff
  int z = (int16)link_z_coord;
  return z > 0 && z < 0xe0 ? z : 0;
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

static bool IsWater(float x, float y) {
  int tx = ((int)floorf(x) >> 3) - g_wx, ty = ((int)floorf(y) >> 3) - g_wy;
  if (tx < 0 || ty < 0 || tx >= g_wcols || ty >= g_wrows || g_wmap[ty][tx] == 0xffff || g_wkind[ty][tx]) return false;
  int t = g_wmap[ty][tx] & 0x1ff, a = GetMap8toTileAttr()[t];
  return a == 8 || a == 9;
}

// Where in the world the |n|th drop |i| lands, somewhere in sight of the camera.
static void DropSpot(uint32 i, uint32 n, float *x, float *y, float *z, float *power) {
  int far = g_wcols > 88 ? 2 : 1;  // seen from further away there is more of it
  const int kAcross = 620 * far, kDeep = 520 * far;
  uint32 r = Scramble(n * 7919 + i * 104729 + 17);
  float x0 = g_cam_x - kAcross / 2, z0 = g_cam_z - 330 * far;
  // the same place whatever the camera does
  *x = (r & 0xfff) * (kAcross / 4096.0f), *z = (r >> 12 & 0xfff) * (kDeep / 4096.0f);
  *x += ceilf((x0 - *x) / kAcross) * kAcross, *z += ceilf((z0 - *z) / kDeep) * kDeep;
  *y = *z / kDepthScale;
  for (int k = 0; k < 2; k++) *y = *z / kDepthScale - WorldHeight(*x, *y);
  *power = 0.6f + (r >> 24) / 640.0f;
}

static void BuildRain(void) {
  enum { kDrops = 950, kFall = 25, kLife = 34, kWaves = 32 };  // frames in the air, until the next one, and on water
  static const float kTop = 230, kWind = 0.16f;
  int drops = kDrops * g_rain * (g_wcols > 88 ? 2 : 1);
  for (int i = 0; i < drops; i++) {
    uint32 t = g_ticks + Scramble(i) % kLife, n = t / kLife;
    float age = t % kLife, x, y, z, power;
    // on water waves go out from where it fell, for longer than until the next one
    bool last = age < kFall + kWaves - kLife;
    DropSpot(i, last ? n - 1 : n, &x, &y, &z, &power);
    if ((last || age >= kFall) && IsWater(x, y)) {
      float p = (age + (last ? kLife : 0) - kFall + 1) / (kWaves + 1), w = 2 + 11 * sqrtf(p);
      FlatQuad(x - w, x + w, z - w, z + w, WorldHeight(x, y) * kHeightScale + 0.8f, -1, 1, -1, 1, -60 - 0.9f * power * (1 - p) * (1 - p));
      if (!last) continue;
    }
    if (last) DropSpot(i, n, &x, &y, &z, &power);
    float ground = WorldHeight(x, y) * kHeightScale;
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

// How far away the camera is, 1 as always. The right stick moves it, and pressing that goes back or out.
// Returns whether the piece of the world has another size.
static bool UpdateZoom(bool restart) {
  if (main_module_index == 9 && !submodule_index) {
    if (g_zoom_press) g_zoom_want = fabsf(g_zoom_want - 1) > 0.02f ? 1 : kZoomMax;
    g_zoom_want = fminf(fmaxf(g_zoom_want * (1 + 0.022f * g_zoom_stick), kZoomMin), kZoomMax);
  }
  g_zoom_press = false;
  // the letters of the game over and the journeys have their own distance
  float to = HasFallen() || main_module_index == 21 ? 1 : g_zoom_want;
  g_zoom = restart || fabsf(to - g_zoom) < 0.002f ? to : g_zoom + (to - g_zoom) * 0.16f;
  int more = (int)ceilf((fmaxf(fmaxf(g_zoom, to), 1) - 1) * 4 / (kZoomMax - 1) - 0.01f);  // in four steps
  int cols = 88 + more * 16, rows = 96 + more * 9 / 4 * 4;
  bool sized = cols != g_wcols || rows != g_wrows;
  g_wcols = cols, g_wrows = rows, g_wabove = 50 + (rows - 96) * 5 / 8;
  return sized;
}

static void CaptureWorld(int width, int height, uint32 render_flags, bool was_world) {
  static uint32 last_sum;
  static float ref;
  Ppu *ppu = g_zenv.ppu;
  g_dark_land = savegame_is_darkworld & 0x40;
  GlideLink(!was_world);
  float x = link_x_coord + g_glide_x + 8, y = link_y_coord + g_glide_y + 20 - LinkAir();  // where he is seen
  float here = WorldHeight(x, y);
  bool restart = !was_world || fabsf(x - g_cam_x) > 400 || fabsf((y + here) * kDepthScale - g_cam_z) > 500;
  float k = restart ? 1 : g_end > 0 ? 0.045f : 0.12f;
  bool sized = UpdateZoom(!was_world);
  float side = 30 + 170 * g_zoom, top = 10 + 90 * g_zoom, end = 30 + 80 * g_zoom;
  float tx = fminf(fmaxf(x, side), kWorldTiles * 8 - side), tz = (fminf(fmaxf(y - 6, top), kWorldTiles * 8 - end) + here) * kDepthScale;
  if (HasFallen() && submodule_index < 13) tx = x, tz = (y + here) * kDepthScale - kEndAhead;  // he lies below the letters
  g_cam_x += (tx - g_cam_x) * k;
  g_cam_z += (tz - g_cam_z) * k;
  g_cam_y += (here * kHeightScale - g_cam_y) * k;
  ref = restart ? here : ref + (here - ref) * k;
  g_focus_z = g_cam_z + kEndAhead * g_end;

  int step = g_wcols > 88 ? 8 : 4;  // a larger piece takes longer to build: less often, then
  int wx = ((int)g_cam_x / 8 - g_wcols / 2) & -step, wy = ((int)(g_cam_z / kDepthScale - ref) / 8 - g_wabove) & -step;
  g_sunset = HasSunset();
  uint32 sum = wx * 1009 + wy * 9176 + (uint32)(uintptr_t)g_heights + g_sunset;
  bool moved = restart || sized || wx != g_wx || wy != g_wy;
  g_wx = wx, g_wy = wy;
  // as the game has them: what is mended below has to last until something changes
  static uint16 map[kMaxRows][kMaxCols];
  static uint8 kind[kMaxRows][kMaxCols];
  for (int j = 0; j < g_wrows; j++) {
    for (int i = 0; i < g_wcols; i++) {
      int head = 0;
      uint16 e = World_Tile(wx + i, wy + j, &head);
      sum = (sum ^ e) * 16777619u;
      map[j][i] = e;
      kind[j][i] = e == 0xffff ? 0 : World_ObjectKind(e, head);
    }
  }
  bool changed = moved || sum != last_sum;
  last_sum = sum;
  if (changed) {
    memcpy(g_wmap, map, sizeof(map));
    memcpy(g_wkind, kind, sizeof(kind));
    MendTreetops();
    MendSmallTrees();
    MendShadows();
    MendEdges(false);
    MendBanks();
    FindThings();
    FindSeams();
    JoinTrees();
    FindWholes();
  LevelHouses();
    FindRocks();
    JoinThings();
    for (int j = 0; j < g_wrows; j++)
      for (int i = 0; i < g_wcols; i++)
        if (g_wkind[j][i]) g_wfill[j][i] = g_wkind[j][i] == kWorldRibs ? 0x1d3c : IsSwampPlant(i, j) || IsSwampTemple(i, j) ? 0x1db4 : IsIcePalace(i, j) ? 0x154b : FindFill(i, j), g_wcliff[j][i] = FindCliff(i, j);
    MendEdges(true);
    // the outline beside a treetop, as above: here with the foot of the cliff
    for (int j = 0; j < g_wrows; j++)
      for (int i = 0; i < g_wcols; i++)
        if (g_wkind[j][i] && (g_wmap[j][i] & 0x1ff) == 0x2e && (g_wcliff[j][i] || !IsBesideRock(i, j))) g_wmap[j][i] += 0x0e - 0x2e;
    g_nvtx = 0;
    for (int j = 0; j < g_wrows; j++)
      for (int i = 0; i < g_wcols; i++)
        if (g_wmap[j][i] != 0xffff && !(g_sunset && wy + j < kSkyEdge)) EmitGround(i, j);
    for (int j = 0; j < g_wrows; j++) {
      g_wthings[j] = g_nvtx;
      for (int i = 0; i < g_wcols; i++)
        if (g_wkind[j][i] && !(g_sunset && wy + j < kSkyEdge)) EmitThing(i, j);
    }
    g_wthings[g_wrows] = g_nvtx;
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
  if (HasFallen()) {
    // the game has painted everything red: keep to the colors from before
    if (changed) {
      uint16 now[128];
      memcpy(now, ppu->cgram, sizeof(now));
      memcpy(ppu->cgram, last_colors, sizeof(now));
      World_NewColors();
      PaintWorld(last_lut);
      memcpy(ppu->cgram, now, sizeof(now));
      World_NewColors();
    }
  } else if (changed || memcmp(lut, last_lut, sizeof(lut)) || memcmp(last_colors, ppu->cgram, sizeof(last_colors)) ||
      last_frame != animated_tile_data_src || submodule_index) {
    memcpy(last_lut, lut, sizeof(lut));
    memcpy(last_colors, ppu->cgram, sizeof(last_colors));
    last_frame = animated_tile_data_src;
    PaintWorld(lut);
  }

  if (g_sunset) PaintSunset(pal), g_sunset_u = BG1HOFS_copy2 + 128 + (g_cam_x - (BG2HOFS_copy2 + 128)) * 0.5f;

  g_num_spots = 0;
  g_fire_power = g_sun_power = g_lamp_power = g_dark = 0;
  g_fade = 1;
  g_glow_level = ppu->brightness / 15.0f;
  bool night = sram_progress_indicator < 2, dark = savegame_is_darkworld & 0x40;
  static const float kHaze[3][3] = { {0.72f, 0.82f, 0.86f}, {0.10f, 0.14f, 0.20f}, {0.30f, 0.24f, 0.30f} };
  for (int i = 0; i < 3; i++)
    g_clear[i] = kHaze[night ? 1 : dark ? 2 : 0][i] * g_glow_level;

  g_nvtx = g_water_end = g_rail_end = g_room_end;
  UpdateWeather(!was_world);
  UpdateCharge(!was_world);
  UpdateDeaths(!was_world);
  KeepFallen(true);
  BuildSprites(pal, -1);
  KeepFallen(false);
  UpdateShines(!was_world);
  BuildShines();
  BuildDeaths();
  BuildCharge();
  BuildRain();
  BuildMagicShadows();
  g_ticks++;
  CaptureOverlay(width, height, render_flags);
  g_active = true;
}

// Whether a spot is within a wall, or in what is as good as one.
static bool IsWallAt(float x, float h, float z) {
  if (!g_world) {
    int tx = (int)floorf(x / 8), tz = (int)floorf(z / 8);
    if (CellAt(tx, tz) == kCellVoid) return false;
    return CellAt(tx, tz) == kCellWall || h < GroundAt(x, z);
  }
  float y = z / kDepthScale;
  for (int k = 0; k < 2; k++) y = z / kDepthScale - WorldHeight(x, y);
  int tx = ((int)floorf(x) >> 3) - g_wx, ty = ((int)floorf(y) >> 3) - g_wy;
  if (tx < 0 || ty < 0 || tx >= g_wcols || ty >= g_wrows) return false;
  int kind = g_wkind[ty][tx];
  return kind == kWorldHouse || kind == kWorldTree || kind == kWorldBlock || h < WorldHeight(x, y) * kHeightScale;
}
