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
  if (!Room3D_IsOn() || player_is_indoors || ppu->forcedBlank || ppu->mode != 1)
    return false;
  g_heights = World_Heights();
  return g_heights != NULL;
}

// How a thing rises from its foot: straight up at first, then leaning back.
static float RiseOf(int kind, int cap, float s) {
  static const float kLean[] = { 0, 0, 0.45f, 0, 0, 0, 0, 0, 0 };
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

static void FindThings(void) {
  static const uint8 kCap[] = { 0, 72, 28, 28, 16, 32, 16, 12, 12 };
  static uint8 run[kWRows][kWCols];
  FindStumps();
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

static void EmitThing(int x, int y) {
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
      for (int i = 0; i < 64; i++) {
        uint8 *d = px + (i >> 3) * kStride + (i & 7) * 4;
        if (d[3] == 254 || !memcmp(d, ground, 3)) memcpy(d, ground, 3), d[3] = 1;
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
    JoinTrees();
    LevelHouses();
    JoinThings();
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
