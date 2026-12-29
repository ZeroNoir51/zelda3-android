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
static uint16 g_wcliff[kWRows][kWCols];  // the cliff that goes on behind a thing, or 0
static uint8 g_wkind[kWRows][kWCols];
// Treetops cut off where two areas meet are drawn whole, over what is there.
enum { kMaxOver = 8 };
typedef struct Over { uint16 tile; int16 x, y; } Over;  // and where in the world its colors are from
static Over g_wover[kWRows][kWCols][kMaxOver];
static uint8 g_wnover[kWRows][kWCols], g_wbare[kWRows][kWCols];  // bare: there was no thing here
static int16 g_wfoot[kWRows][kWCols];    // row where the thing on this tile touches the ground
static uint8 g_wcap[kWRows][kWCols];     // how far up it goes before leaning back
// Whether what stands on this row goes on across this line between two columns.
static bool g_wjoined[kWRows + 1][kWCols + 1];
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

static uint16 FindFill(int x, int y) {
  static uint16 last = 0x1e3;
  static const int8 kDirs[4][2] = { {0, 1}, {-1, 0}, {1, 0}, {0, -1} };
  // first only what is right next to it, not beyond the edge of a path or a cliff
  int stopped = 0;
  const WorldArea *own = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  int head = own ? own->area : -1;
  // and in the end anything: a path only if there is no grass
  for (int n = 0; n < 23 * 3; n++) {
    int r = n % 23 + 1, pass = n / 23;
    if (r == 1) stopped = 0;
    for (int k = 0; k < 4; k++) {
      int i = x + kDirs[k][0] * r, j = y + kDirs[k][1] * r;
      if (stopped >> k & 1) continue;
      if (i < 0 || j < 0 || i >= kWCols || j >= kWRows || g_wkind[j][i] || g_wmap[j][i] == 0xffff) continue;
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
  for (int y = 0; y < kWRows; y++) {
    for (int x = 1, end; x < kWCols; x = end + 1) {
      end = x;
      while (end < kWCols && g_wkind[y][end] == kWorldBlock) end++;
      if (end == x || end - x > 8 || end == kWCols) continue;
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
      if (i < 0 || i >= kWCols || World_AreaAt((g_wx + i) * 8, (g_wy + y) * 8) != own) break;
      if (g_wkind[y][i] && !g_wbare[y][i]) continue;
      if (!IsCliffFace(g_wmap[y][i] & 0x1ff)) return 0;
      // its tiles go in pairs
      int j = (i - x) & 1 ? i + d : i;
      if (j < 0 || j >= kWCols || (g_wkind[y][j] && !g_wbare[y][j]) || !IsCliffFace(g_wmap[y][j] & 0x1ff)) j = i;
      found = g_wmap[y][j];
      break;
    }
  }
  return found;
}

// The stumps of the big trees use tiles from among those of the houses.
static void FindStumps(void) {
  static const uint8 kStump[4][4] = { {0xcb, 0xcc, 0xcc, 0xcb}, {0xdb, 0xdc, 0xdc, 0xdb}, {0xeb, 0xec, 0xec, 0xeb}, {0xfb, 0xfc, 0xfc, 0xfb} };
  for (int y = 0; y < kWRows - 3; y++) {
    for (int x = 0; x < kWCols - 3; x++) {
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
  for (int y = 1; y < kWRows; y++)
    for (int x = 0; x < kWCols; x++)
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
  if (i < 0 || i >= kWCols) return true;
  int t = g_wmap[y][i] & 0x1ff;
  return !g_wkind[y][i] && t >= 0x44 && t < 0x78 && (t & 15) >= 4 && (t & 15) <= 6;
}

static void FindThings(void) {
  static const uint8 kCap[] = { 0, 72, 28, 28, 16, 32, 16, 12, 12, 34 };
  static uint8 run[kWRows][kWCols];
  FindStumps();
  FindFronts();
  FindCarvings();
  // the dark between the trees at the way into the woods
  for (int y = 1; y < kWRows; y++)
    for (int x = 0; x < kWCols; x++)
      if (g_wmap[y][x] != 0xffff && (g_wmap[y][x] & 0x1ff) == 0xfe && (g_wmap[y - 1][x] & 0x1ff) == 0x0b) g_wkind[y][x] = kWorldTree;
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
      if (k != kind || (k && y < kWRows - 1 && IsCrateTop(x, y + 1))) kind = k, foot = y + 1;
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

// A house stands on the row in the middle of all those its columns end on. What comes out further, like the steps
// of a door, does so only below that row; what ends a bit higher is a rounded corner.
static void LevelHouses(void) {
  for (int y = 0; y < kWRows; y++) {
    for (int x = 0; x < kWCols; x++) {
      if (g_wkind[y][x] != kWorldHouse) continue;
      int end = x, main = 0;
      while (end < kWCols && g_wkind[y][end] == kWorldHouse) end++;
      static uint8 count[kWRows + 1];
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
  for (int y = 0; y < kWRows; y++)
    for (int x = 1; x < kWCols; x++)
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
    if (x < 0 || y < 0 || x >= kWCols || y >= kWRows || g_wmap[y][x] == 0xffff) continue;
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
  static uint8 seen[kWRows + kPad * 2][kWCols + kPad * 2];  // 1: here is the corner of a treetop
  static const uint8 *attr;
  attr = GetMap8toTileAttr();
  memset(g_wnover, 0, sizeof(g_wnover));
  memset(g_wbare, 0, sizeof(g_wbare));
  memset(seen, 0, sizeof(seen));
  // the first row of an area can be joined to trees that aren't there
  for (int y = 1; y < kWRows; y++) {
    if ((g_wy + y) & 63) continue;
    for (int x = 0; x < kWCols; x++) {
      int t = g_wmap[y][x] & 0x1ff, up = g_wmap[y - 1][x] & 0x1ff;
      if (g_wmap[y][x] != 0xffff && t >= 0x13 && t <= 0x15 && (up >= 0x40 || g_wkind[y - 1][x] != kWorldTree))
        g_wmap[y][x] += 0x3c - 0x13;
    }
  }
  // the outline of a treetop before a cliff: the cliff in its corner isn't part of the tree
  for (int y = 0; y < kWRows; y++) {
    for (int x = 0; x < kWCols; x++) {
      int t = g_wmap[y][x] & 0x1ff;
      if (g_wmap[y][x] != 0xffff && (t == 0x16 || t == 0x33 || t == 0x34 || t == 0x38))
        g_wmap[y][x] += t == 0x34 ? 0x3d - 0x34 : t == 0x38 ? 0x0e - 0x38 : 0x3c - t;
    }
  }
  for (int y = 0; y < kWRows; y++) {
    for (int x = 0; x < kWCols; x++) {
      int r, c;
      // only those close to a border can touch one that is cut
      int bx = (g_wx + x) & 63, by = (g_wy + y) & 63;
      if (bx > 14 && bx < 49 && by > 20 && by < 43) continue;
      if (g_wmap[y][x] != 0xffff && TreetopTile(g_wmap[y][x], &r, &c)) seen[y - r + kPad][x - c + kPad] = 1;
    }
  }
  // two halves that almost fit are one tree, not two: the lower one stays
  for (int cy = -kPad; cy < kWRows; cy++) {
    for (int cx = -kPad; cx < kWCols; cx++) {
      if (!seen[cy + kPad][cx + kPad]) continue;
      for (int i = 0; i < 10; i++) {
        int x = cx + kPad + (i < 5 ? i - 2 : i - 7), y = cy + kPad + (i >= 5);
        if ((i == 2) || x < 0 || x >= kWCols + kPad * 2 || y >= kWRows + kPad * 2 || !seen[y][x]) continue;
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
  for (int cy = -kPad; cy < kWRows; cy++) {
    for (int cx = -kPad; cx < kWCols; cx++) {
      if (!seen[cy + kPad][cx + kPad]) continue;
      const WorldArea *own = NULL;
      uint16 bits = 0;
      int there = 0, inside = 0, open = 0, r, c;
      for (int i = 0; i < 30; i++) {
        int x = cx + i % 6, y = cy + i / 6;
        if (x < 0 || y < 0 || x >= kWCols || y >= kWRows) continue;
        inside++;
        if (g_wmap[y][x] == 0xffff || !TreetopTile(g_wmap[y][x], &r, &c) || r != i / 6 || c != i % 6) continue;
        there++, bits = g_wmap[y][x] & 0x1c00;
        own = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
      }
      if (!own) continue;
      for (int i = 0; i < 30; i++) {
        int x = cx + i % 6, y = cy + i / 6;
        if (x < 0 || y < 0 || x >= kWCols || y >= kWRows || g_wmap[y][x] == 0xffff) continue;
        // (nobody gets to the top of the hills by the desert)
        open += !g_wkind[y][x] && !attr[g_wmap[y][x] & 0x1ff] && (g_wmap[y][x] & 0x1ff) != 0xba;
      }
      if (open) continue;  // somebody could be there
      bool cut = there < inside, left = cx >= 6 - kPad && seen[cy + kPad][cx + kPad - 6];
      bool right = cx + 6 < kWCols && seen[cy + kPad][cx + kPad + 6];
      // from the outline above it to the roots
      for (int i = 0; i < 8 * (kRowsAll - 2); i++) {
        static const uint8 kTile[9][4] = {  // by row: beyond the side, and three from there to the middle
          { 0, 0x3c, 0x3d, 0x3e }, { 0x0e, 0x00, 0x01, 0x02 }, { 0x0f, 0x10, 0x11, 0x12 }, { 0x1f, 0x20, 0x21, 0x22 },
          { 0x2f, 0x30, 0x31, 0x32 }, { 0x3f, 0x03, 0x04, 0x05 }, { 0x1d, 0x08, 0x09, 0x0a }, { 0x1e, 0x18, 0x19, 0x1a }, { 0, 0x28, 0x29, 0x2a } };
        int row = i / 8 - 1, col = i % 8 - 1, x = cx + col, y = cy + row;
        if (x < 0 || y < 0 || x >= kWCols || y >= kWRows || g_wmap[y][x] == 0xffff) continue;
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
    if (x < 0 || y < 0 || x >= kWCols || y >= kWRows || g_wkind[y][x] != kWorldHouse) continue;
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
  for (int x = -g_wx & 63; x < kWCols; x += 64) {
    bool bank = false;  // on the row above
    for (int y = 0; x >= 6 && y < kWRows - 1; y++) {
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
        if (!bank && y >= 3 && !((g_wy + y) & 63) && (e[-kWCols] & 0x1ff) == 0x1fe)
          for (int i = 0; i < 4 && x + i < kWCols; i++)
            for (int k = 0; k < 3; k++)
              e[i - (k + 1) * kWCols] = (uint16[]){ 0x9e0, 0x1dc0, 0x1dd0 }[k] | (i & 1) << 14;
        e[-1] = e[-5] ^ 0x4000, e[-2] = e[-4] ^ 0x4000, bank = true;
      } else {
        bank = false;
      }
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
    if (x1 > g_wx - 8 && x0 < g_wx + kWCols + 8 && y1 > g_wy - 8 && y0 < g_wy + kWRows + 8) g_wseam[g_wnseam++] = *s;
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
  float u = x * 8, v = (y + kWRows) * 8;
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
static float g_wtop[kWRows + 1][kWCols + 1];
// For the light they are as round as one tree alone, whatever the spreading did:
// how much each corner faces up.
static float g_wup[kWRows + 1][kWCols + 1];

static void JoinTrees(void) {
  static uint8 fixed[kWRows + 1][kWCols + 1];  // 0: no tree here; 1: may move; 2: stands on the ground
  static float next[kWRows + 1][kWCols + 1], most[kWRows + 1][kWCols + 1];
  const uint8 *attr = GetMap8toTileAttr();
  for (int i = 0; i < (kWRows + 1) * (kWCols + 1); i++) most[0][i] = 1e6f;
  // Link can walk right below this one: it leans back from there, to stay behind him
  for (int y = 0; y < kWRows - 2; y++) {
    for (int x = 0; x < kWCols; x++) {
      if (g_wkind[y][x] != kWorldTree || g_wkind[y + 1][x] || g_wmap[y + 1][x] == 0xffff || attr[g_wmap[y + 1][x] & 0x1ff]) continue;
      // where two areas meet the drawings are just cut off
      if (World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8) != World_AreaAt((g_wx + x) * 8, (g_wy + y + 1) * 8)) continue;
      float ground = WorldHeight((g_wx + x) * 8 + 4, (g_wy + y + 1) * 8 + 2);
      for (int d = 0; d < 6 && y + 1 - d >= 0; d++)
        for (int i = 0; i < 2; i++)
          most[y + 1 - d][x + i] = fminf(most[y + 1 - d][x + i], ground + d * 8);
    }
  }
  for (int y = 0; y <= kWRows; y++) {
    for (int x = 0; x <= kWCols; x++) {
      float sum = 0, up = 0;
      int n = 0, stands = 0;
      for (int i = 0; i < 4; i++) {
        int tx = x - (i & 1), ty = y - (i >> 1);
        if (tx < 0 || ty < 0 || tx >= kWCols || ty >= kWRows || g_wkind[ty][tx] != kWorldTree) continue;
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
    for (int y = 0; y <= kWRows; y++)
      for (int x = 1; x < kWCols; x++)
        if (fixed[y][x] == 1 && fixed[y][x - 1] && fixed[y][x + 1])
          next[y][x] = g_wup[y][x] * 0.5f + (g_wup[y][x - 1] + g_wup[y][x + 1]) * 0.25f;
    memcpy(g_wup, next, sizeof(next));
    memcpy(next, g_wtop, sizeof(next));
    for (int y = 0; y <= kWRows; y++) {
      for (int x = 1; x < kWCols; x++) {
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
    if (t != first + kRow[i >> 2] + kCol[i & 3] || x0 < 0 || y0 < 0 || x0 + 4 > kWCols || y0 + 4 > kWRows) continue;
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

static void EmitThing(int x, int y) {
  if (g_wkind[y][x] == kWorldRibs) {
    EmitRibs(x, y);
    return;
  }
  int boulder = BoulderTile(x, y);
  if (boulder >= 0) {
    EmitBoulder(x, y, boulder);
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
  for (int i = 0; i < 2; i++) {
    base[i] = BaseAt(x, i, foot);
    float a = base[i] + h1, b = base[i] + h0;
    if (kind == kWorldHouse) a = HouseAt(x + i, y, foot), b = HouseAt(x + i, y + 1, foot);
    z1[i] = ((g_wy + y) * 8 + a) * kDepthScale, z0[i] = ((g_wy + y + 1) * 8 + b) * kDepthScale;
    t1[i] = a * kHeightScale, t0[i] = b * kHeightScale;
  }
  // the light takes it for level, whatever the ground does: above 2, see the shader
  float rise = h1 - h0, back = (8 - rise) * kDepthScale;
  float up = 2 + back / sqrtf(back * back + rise * rise * kHeightScale * kHeightScale);
  Quad((float[4][3]){ {x0, t1[0], z1[0]}, {x1, t1[1], z1[1]}, {x1, t0[1], z0[1]}, {x0, t0[0], z0[0]} },
       (float[4][2]){ {u + 0.04f, v + 0.04f}, {u + 7.96f, v + 0.04f}, {u + 7.96f, v + 7.96f}, {u + 0.04f, v + 7.96f} }, (float[4]){ up, up, up, up });
  // the sides of what is more than a front
  if (kind != kWorldHouse && kind != kWorldBlock && kind != kWorldSlab) return;
  if (back < 0.5f) return;
  if (kind == kWorldBlock && g_wcap[y][x] != 28) return;  // narrow: a statue
  const WorldArea *area = World_AreaAt((g_wx + x) * 8, (g_wy + y) * 8);
  if (area && area->area == 0x30 && (g_wmap[y][x] & 0x1ff) >= 0x100) return;  // the stone faces are round
  for (int i = 0; i < 2; i++) {
    int nx = i ? x + 1 : x - 1;
    if (nx < 0 || nx >= kWCols || g_wkind[y][nx]) continue;
    float sx = i ? x1 : x0, su = i ? u + 3.5f : u + 4.5f, low = base[i] * kHeightScale;
    Quad((float[4][3]){ {sx, t1[i], z1[i]}, {sx, t0[i], z0[i]}, {sx, low, z0[i]}, {sx, low, z1[i]} },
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
      if (g_wcliff[y][x]) World_DrawTile(under, kStride, g_wx + x, g_wy + y, g_wcliff[y][x], lut);
      for (int i = 0; i < 64; i++) {
        uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4;
        if (d[3] == 254 || !memcmp(d, ground, 3)) memcpy(d, ground, 3), d[3] = 1;
      }
      if (g_wkind[y][x] == kWorldRibs) {
        // all but the bones is the ground in their shadow
        for (int i = 0; i < 64; i++) {
          uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4, *u = d + kWRows * 8 * kStride;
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
        memcpy(d + kWRows * 8 * kStride, d, 3), d[3] = 1;
      }
    }
  }
  for (int y = 0; y < kWRows; y++) {
    for (int x = 0; x < kWCols; x++) {
      if (!g_wnover[y][x]) continue;
      uint8 *px = g_world_px + y * 8 * kStride + x * 32, *under = px + kWRows * 8 * kStride;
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

static bool IsWater(float x, float y) {
  int tx = ((int)floorf(x) >> 3) - g_wx, ty = ((int)floorf(y) >> 3) - g_wy;
  if (tx < 0 || ty < 0 || tx >= kWCols || ty >= kWRows || g_wmap[ty][tx] == 0xffff || g_wkind[ty][tx]) return false;
  int t = g_wmap[ty][tx] & 0x1ff, a = GetMap8toTileAttr()[t];
  const WorldArea *area = World_AreaAt((int)x, (int)y);
  return a == 8 || a == 9 || (t == 0x10f && area && area->area == 0x1b);  // the moat of the castle is only for looking at
}

// Where in the world the |n|th drop |i| lands, somewhere in sight of the camera.
static void DropSpot(uint32 i, uint32 n, float *x, float *y, float *z, float *power) {
  enum { kAcross = 620, kDeep = 520 };
  uint32 r = Scramble(n * 7919 + i * 104729 + 17);
  float x0 = g_cam_x - kAcross / 2, z0 = g_cam_z - 330;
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
  int drops = kDrops * g_rain;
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

static void CaptureWorld(int width, int height, uint32 render_flags, bool was_world) {
  static uint32 last_sum;
  static float ref;
  Ppu *ppu = g_zenv.ppu;
  GlideLink(!was_world);
  float x = link_x_coord + g_glide_x + 8, y = link_y_coord + g_glide_y + 20 - LinkAir();  // where he is seen
  float here = WorldHeight(x, y);
  bool restart = !was_world || fabsf(x - g_cam_x) > 400 || fabsf((y + here) * kDepthScale - g_cam_z) > 500;
  float k = restart ? 1 : g_end > 0 ? 0.045f : 0.12f;
  float tx = fminf(fmaxf(x, 200), kWorldTiles * 8 - 200), tz = (fminf(fmaxf(y - 6, 100), kWorldTiles * 8 - 110) + here) * kDepthScale;
  if (HasFallen() && submodule_index < 13) tx = x, tz = (y + here) * kDepthScale - kEndAhead;  // he lies below the letters
  g_cam_x += (tx - g_cam_x) * k;
  g_cam_z += (tz - g_cam_z) * k;
  g_cam_y += (here * kHeightScale - g_cam_y) * k;
  ref = restart ? here : ref + (here - ref) * k;
  g_focus_z = g_cam_z + kEndAhead * g_end;

  int wx = ((int)g_cam_x / 8 - kWCols / 2) & ~3, wy = ((int)(g_cam_z / kDepthScale - ref) / 8 - kWAbove) & ~3;
  uint32 sum = wx * 1009 + wy * 9176 + (uint32)(uintptr_t)g_heights;
  bool moved = restart || wx != g_wx || wy != g_wy;
  g_wx = wx, g_wy = wy;
  // as the game has them: what is mended below has to last until something changes
  static uint16 map[kWRows][kWCols];
  static uint8 kind[kWRows][kWCols];
  for (int j = 0; j < kWRows; j++) {
    for (int i = 0; i < kWCols; i++) {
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
    MendBanks();
    FindThings();
    FindSeams();
    JoinTrees();
    LevelHouses();
    JoinThings();
    for (int j = 0; j < kWRows; j++)
      for (int i = 0; i < kWCols; i++)
        if (g_wkind[j][i]) g_wfill[j][i] = g_wkind[j][i] == kWorldRibs ? 0x1d3c : FindFill(i, j), g_wcliff[j][i] = FindCliff(i, j);
    // the outline beside a treetop, as above: here with the foot of the cliff
    for (int j = 0; j < kWRows; j++)
      for (int i = 0; i < kWCols; i++)
        if (g_wkind[j][i] && (g_wmap[j][i] & 0x1ff) == 0x2e && (g_wcliff[j][i] || !IsBesideRock(i, j))) g_wmap[j][i] += 0x0e - 0x2e;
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
  KeepFallen(true);
  BuildSprites(pal, -1);
  KeepFallen(false);
  BuildCharge();
  BuildRain();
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
  if (tx < 0 || ty < 0 || tx >= kWCols || ty >= kWRows) return false;
  int kind = g_wkind[ty][tx];
  return kind == kWorldHouse || kind == kWorldTree || kind == kWorldBlock || h < WorldHeight(x, y) * kHeightScale;
}
