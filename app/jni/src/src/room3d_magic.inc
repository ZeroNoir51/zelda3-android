// The light of Link's magic: rods, medallions, canes, powder and cape. Included from room3d.c.
// Only drawn: it follows the pieces that the game puts on the screen, and lives on a little
// after them. Its lights come last in the list, so that a torch never loses its place.
#include "load_gfx.h"

enum { kMagic_None, kMagic_Fire, kMagic_Ice, kMagic_Bombos, kMagic_Ether, kMagic_Quake, kMagic_Somaria, kMagic_Byrna, kMagic_Powder, kMagic_Cape, kMagic_Count };
enum { kMaxMotes = 192, kMagicLights = 6, kMagicPieces = 96 };
typedef struct MagicLook {
  float color[3];
  float code;             // how the glow shader tells its color
  float radius, glow;     // of the glow around each piece
  float power, reach;     // of a light, and how far apart two of them are
  int lights;             // at most
  float scene;            // light that falls on all around
} MagicLook;
static const MagicLook kMagicLook[kMagic_Count] = {
  [kMagic_Fire] = { {1.0f, 0.52f, 0.20f}, -20, 30, 0.10f, 0.75f, 60, 2, 0 },
  [kMagic_Ice] = { {0.34f, 0.64f, 1.0f}, -5040, 20, 0.16f, 1.10f, 60, 2, 0 },
  [kMagic_Bombos] = { {1.0f, 0.50f, 0.18f}, -20, 26, 0.12f, 1.00f, 40, 4, 1.6f },
  [kMagic_Ether] = { {0.62f, 0.80f, 1.10f}, -80, 24, 0.16f, 0.85f, 44, 4, 2.0f },
  [kMagic_Quake] = { {0.78f, 0.52f, 0.95f}, -5010, 20, 0.17f, 0.80f, 48, 4, 1.2f },
  [kMagic_Somaria] = { {1.0f, 0.30f, 0.22f}, -5030, 22, 0.07f, 0.45f, 60, 2, 0 },
  [kMagic_Byrna] = { {0.34f, 0.60f, 1.15f}, -5020, 11, 0.34f, 1.00f, 90, 1, 0 },
  [kMagic_Powder] = { {1.0f, 0.82f, 0.60f}, -4000, 13, 0.16f, 0.60f, 60, 1, 0 },
  [kMagic_Cape] = { {0.62f, 0.50f, 0.95f}, -5010, 18, 0.05f, 0.30f, 60, 1, 0 },
};

typedef struct Mote { float x, h, z, vx, vh, vz, r, grow, power, way, floor; int kind, age, life, seed; bool dust; } Mote;
static Mote g_motes[kMaxMotes];
static int g_num_motes;
static struct { float x, h, z, base, weight; int kind, who; } g_mpiece[kMagicPieces];
static int g_num_mpieces;
// |want| goes up at once and comes down in steps, |level| follows it softly
typedef struct Fading { float want, level; int wait; } Fading;
static struct { float x, h, z; Fading f; int kind; bool here; } g_mlight[kMagicLights];
static struct { float x, h, z; Fading f; int kind; } g_mscene;
static uint32 g_mseed;

static int MagicOf(int type) {
  switch (type) {
  case 0x02: return kMagic_Fire;
  case 0x0b: case 0x11: case 0x13: return kMagic_Ice;
  case 0x18: return kMagic_Ether;
  case 0x19: return kMagic_Bombos;
  case 0x1a: return kMagic_Powder;
  case 0x1c: return kMagic_Quake;
  case 0x23: return kMagic_Cape;
  case 0x01: case 0x2c: case 0x2d: case 0x2e: return kMagic_Somaria;
  case 0x30: case 0x31: return kMagic_Byrna;
  }
  return kMagic_None;
}

// Called by BuildSprites for every piece of a weapon, with the middle of it.
static void MagicPiece(int k, float x, float h, float z, float base) {
  int kind = k >= 0 && k < 10 ? MagicOf(ancilla_type[k]) : kMagic_None;
  if (!kind || g_num_mpieces == kMagicPieces) return;
  g_mpiece[g_num_mpieces].x = x, g_mpiece[g_num_mpieces].h = h, g_mpiece[g_num_mpieces].z = z, g_mpiece[g_num_mpieces].base = base;
  // the light of the ice is where the newest sparks are
  g_mpiece[g_num_mpieces].weight = kind == kMagic_Ice ? 1 + ancilla_timer[k] * ancilla_timer[k] : 1;
  g_mpiece[g_num_mpieces].kind = kind, g_mpiece[g_num_mpieces++].who = k;
}

static float MagicRand(void) { return Rand01(++g_mseed * 7919); }

static void FadeTo(Fading *f, float want) {
  if (want >= f->want) f->want = want, f->wait = 7;
  else if (--f->wait < 0) f->want = fmaxf(fmaxf(f->want - 0.25f, 0), want), f->wait = 7;
  f->level += (f->want - f->level) * (f->want > f->level ? 0.22f : 0.16f);
  if (f->want <= 0 && f->level < 0.01f) f->level = 0;
}

static Mote *AddMote(int kind, float x, float h, float z, float r, float power, int life) {
  static Mote none;
  if (g_num_motes == kMaxMotes) return &none;
  Mote *m = &g_motes[g_num_motes++];
  *m = (Mote){ .x = x, .h = h, .z = z, .r = r, .power = power, .kind = kind, .life = life, .seed = g_mseed % 199, .way = fmaxf(FreeWay(x, h, z), 4), .floor = -1000 };
  return m;
}

static void AddSpark(int kind, float x, float h, float z, float speed, float rise, float fall) {
  float a = MagicRand() * 6.2832f, v = speed * (0.4f + 0.6f * MagicRand());
  Mote *m = AddMote(kind, x, h, z, 1.5f + 1.1f * MagicRand(), 1.1f + 0.7f * MagicRand(), 18 + 22 * MagicRand());
  m->vx = cosf(a) * v, m->vz = sinf(a) * v * 0.7f, m->vh = rise * (0.5f + 0.7f * MagicRand()), m->grow = fall;
}

static void AddVapor(int kind, float x, float h, float z, float r, float power, int life) {
  Mote *m = AddMote(kind, x + (MagicRand() - 0.5f) * 8, h + (MagicRand() - 0.5f) * 6, z + 1, r * (0.8f + 0.5f * MagicRand()), power, life * (0.8f + 0.4f * MagicRand()));
  m->vx = (MagicRand() - 0.5f) * 0.22f, m->vh = 0.10f + 0.12f * MagicRand();
}

static void AddDust(float x, float z, float base, float r, float speed) {
  float a = MagicRand() * 6.2832f;
  Mote *m = AddMote(kMagic_Quake, x, base + r, z, r, 0.8f, 26 + 16 * MagicRand());
  m->dust = true, m->floor = base;
  m->vx = cosf(a) * speed, m->vz = sinf(a) * speed * 0.7f, m->vh = 0.12f + 0.14f * MagicRand();
}

// Fine dust that hangs over the floor.
static void AddHaze(float x, float z, float base, float r) {
  AddVapor(kMagic_Powder, x, base + 7, z, r, 0.07f, 60);
}

// The next light in the list casts shadows, if there is a square left for it. |own|: it is around Link.
static void CastFrom(bool own) {
  int used = (g_world ? 0 : g_num_spots) + g_cast.num;
  if (used < kMaxTorches && g_cast.num < countof(g_cast.own) && g_cast.first + g_cast.num == g_num_spots + g_num_flash)
    g_cast.own[g_cast.num++] = own;
}

// After UpdateShines: takes what is left of the lights.
static void UpdateMagic(bool restart) {
  static uint8 was[10], was_step[10];
  g_cast.first = g_num_spots + g_num_flash, g_cast.num = 0;
  bool runs = (main_module_index == 7 || main_module_index == 9) && submodule_index == 0;
  if (restart || !g_effects || HasFallen() || g_maiden) {
    g_num_motes = g_num_mpieces = 0;
    memset(g_mlight, 0, sizeof(g_mlight)), memset(&g_mscene, 0, sizeof(g_mscene)), memset(was, 0, sizeof(was));
    return;
  }
  // gather the pieces around as few places as there can be lights
  struct { float x, h, z, base, n; int kind, who; } at[kMagicLights];
  int num = 0, count[kMagic_Count] = { 0 }, scene = 0;
  float mid[3] = { 0 }, mid_n = 0;
  for (int i = 0; i < g_num_mpieces; i++) {
    float x = g_mpiece[i].x, h = g_mpiece[i].h, z = g_mpiece[i].z, w = g_mpiece[i].weight, best = 1e9f;
    int kind = g_mpiece[i].kind, to = -1;
    const MagicLook *look = &kMagicLook[kind];
    if (look->scene) scene = kind;
    if (h > g_mpiece[i].base + 48) continue;  // the top of a bolt
    if (look->scene) mid[0] += x, mid[1] += g_mpiece[i].base, mid[2] += z, mid_n++;
    for (int j = 0; j < num; j++) {
      float dx = at[j].x / at[j].n - x, dz = at[j].z / at[j].n - z, d = dx * dx + dz * dz;
      if (at[j].kind == kind && d < best) best = d, to = j;
    }
    if ((to < 0 || best > look->reach * look->reach) && num < kMagicLights && count[kind] < look->lights) {
      to = num++, count[kind]++;
      memset(&at[to], 0, sizeof(at[0]));
      at[to].kind = kind, at[to].who = g_mpiece[i].who;
    }
    if (to >= 0 && (best < 90 * 90 || !at[to].n)) at[to].x += x * w, at[to].h += h * w, at[to].z += z * w, at[to].base = g_mpiece[i].base, at[to].n += w;
  }
  for (int j = 0; j < kMagicLights; j++) g_mlight[j].here = false;
  for (int i = 0; i < num; i++) {
    float x = at[i].x / at[i].n, h = at[i].h / at[i].n, z = at[i].z / at[i].n, best = 50 * 50;
    int to = -1, free = -1;
    for (int j = 0; j < kMagicLights; j++) {
      if (g_mlight[j].f.level <= 0 && !g_mlight[j].here) { free = j; continue; }
      float dx = g_mlight[j].x - x, dz = g_mlight[j].z - z, d = dx * dx + dz * dz;
      if (!g_mlight[j].here && g_mlight[j].kind == at[i].kind && d < best) best = d, to = j;
    }
    bool fresh = to < 0;
    if (fresh) to = free;
    if (to < 0) continue;
    float k = fresh ? 1 : 0.6f;
    g_mlight[to].x += (x - g_mlight[to].x) * k, g_mlight[to].h += (h - g_mlight[to].h) * k, g_mlight[to].z += (z - g_mlight[to].z) * k;
    g_mlight[to].kind = at[i].kind, g_mlight[to].here = true;
  }
  float dim = enhanced_features0 & kFeatures0_DimFlashes ? 0.5f : 1, day = g_world ? 0.45f : 1;  // the sun leaves less room for it
  for (int j = 0; j < kMagicLights; j++) {
    if (!g_mlight[j].here && g_mlight[j].f.level <= 0) continue;
    if (runs) FadeTo(&g_mlight[j].f, g_mlight[j].here);
    if (g_num_spots + g_num_flash >= kMaxSpots) continue;
    const MagicLook *look = &kMagicLook[g_mlight[j].kind];
    CastFrom(g_mlight[j].kind == kMagic_Byrna || g_mlight[j].kind == kMagic_Cape);
    float *p = g_spot[g_num_spots + g_num_flash], *c = g_spot_color[g_num_spots + g_num_flash++];
    bool fire = g_mlight[j].kind == kMagic_Fire || g_mlight[j].kind == kMagic_Bombos;
    p[0] = g_mlight[j].x, p[1] = g_mlight[j].h + 4, p[2] = g_mlight[j].z + 4;
    p[3] = look->power * g_mlight[j].f.level * (look->scene ? dim : 1) * day * (1 + (fire ? 0.10f * sinf(g_ticks * 0.47f + j * 2.1f) : 0.05f * sinf(g_ticks * 0.13f + j)));
    for (int i = 0; i < 3; i++) c[i] = look->color[i];
  }
  // from high above, so that it reaches the whole room about the same
  if (mid_n > 0) {
    float k = g_mscene.f.level > 0 ? 0.08f : 1;
    for (int i = 0; i < 3; i++) (&g_mscene.x)[i] += (mid[i] / mid_n - (&g_mscene.x)[i]) * k;
  }
  if (scene) g_mscene.kind = scene;
  if (runs && (scene || g_mscene.f.level > 0)) {
    FadeTo(&g_mscene.f, scene && (mid_n > 0 || g_mscene.f.level > 0));
  }
  if (g_mscene.f.level > 0 && g_num_spots + g_num_flash < kMaxSpots) {
    const MagicLook *look = &kMagicLook[g_mscene.kind];
    CastFrom(false);
    float *p = g_spot[g_num_spots + g_num_flash], *c = g_spot_color[g_num_spots + g_num_flash++];
    p[0] = g_mscene.x, p[1] = g_mscene.h + 105, p[2] = g_mscene.z + 20, p[3] = look->scene * g_mscene.f.level * dim * day;
    for (int i = 0; i < 3; i++) c[i] = look->color[i];
  }
  if (!runs) return;

  for (int i = g_num_motes - 1; i >= 0; i--) {
    Mote *m = &g_motes[i];
    if (++m->age >= m->life) { *m = g_motes[--g_num_motes]; continue; }
    m->x += m->vx, m->h += m->vh, m->z += m->vz;
    m->vx *= 0.95f, m->vz *= 0.95f, m->vh -= m->grow;
    if (m->h < m->floor + 1) m->h = m->floor + 1;
  }
  // the ice around whoever is frozen sparkles
  for (int k = 0; k < 16; k++)
    if (sprite_state[k] == 11 && sprite_unk5[k] && g_shine[k].here && (g_ticks + k * 7) % 20 == 0)
      AddSpark(kMagic_Ice, g_shine[k].x + (MagicRand() - 0.5f) * 14, g_shine[k].h + (MagicRand() - 0.3f) * 12, g_shine[k].z + 2, 0.06f, 0.08f, 0);
  // what each of them leaves behind
  for (int i = 0; i < num; i++) {
    int k = at[i].who, step = g_ticks + i * 3;
    float x = at[i].x / at[i].n, h = at[i].h / at[i].n, z = at[i].z / at[i].n, base = at[i].base;
    bool first = was[k] != ancilla_type[k], hit = !first && was_step[k] != ancilla_step[k];
    switch (ancilla_type[k]) {
    case 0x02:
      if (hit) for (int n = 0; n < 12; n++) AddSpark(kMagic_Fire, x, h, z, 1.5f, 1.0f, 0.055f);
      else if (!ancilla_step[k] && step % 2 == 0) AddSpark(kMagic_Fire, x, h, z, 0.28f, 0.25f, 0.006f);
      else if (ancilla_step[k] && step % 3 == 0) AddSpark(kMagic_Fire, x, h, z, 0.35f, 0.7f, 0);
      break;
    case 0x11:
      if (first) {
        for (int n = 0; n < 12; n++) AddSpark(kMagic_Ice, x, h, z, 1.3f, 0.7f, 0.035f);
        for (int n = 0; n < 6; n++) AddVapor(kMagic_Ice, x + cosf(n * 1.05f) * 7, h, z + 2, 13, 0.20f, 54);
      }
      break;
    case 0x13:
      if (step % 4 == 0) AddVapor(kMagic_Ice, x, h, z, 10, 0.13f, 40);
      if (step % 3 == 0) AddSpark(kMagic_Ice, x, h, z, 0.35f, 0.15f, 0.012f);
      break;
    case 0x2c:
      if (step % 16 == 0) AddSpark(kMagic_Somaria, x, h, z, 0.25f, 0.35f, 0);
      break;
    case 0x2d: case 0x2e:
      if (first) for (int n = 0; n < 9; n++) AddSpark(kMagic_Somaria, x, h, z, 1.1f, 0.6f, 0.03f);
      break;
    case 0x1a:
      for (int n = 0; n < 2; n++) AddSpark(kMagic_Powder, x + (MagicRand() - 0.5f) * 14, h + (MagicRand() - 0.5f) * 10, z, 0.20f, 0.05f, 0.014f);
      break;
    case 0x23:
      if (first) for (int n = 0; n < 6; n++) AddVapor(kMagic_Cape, x + cosf(n * 1.05f) * 5, h + sinf(n * 1.05f) * 6, z + 2, 12, 0.17f, 44);
      break;
    }
  }
  for (int i = 0; i < g_num_mpieces; i++) {
    float x = g_mpiece[i].x, h = g_mpiece[i].h, z = g_mpiece[i].z, r = MagicRand();
    switch (g_mpiece[i].kind) {
    case kMagic_Bombos:
      if (r < 0.06f) AddSpark(kMagic_Bombos, x + (MagicRand() - 0.5f) * 12, h, z, 0.5f, 0.9f, 0.006f);
      break;
    case kMagic_Ether:
      if (r < 0.05f) AddSpark(kMagic_Ether, x + (MagicRand() - 0.5f) * 8, h, z, 0.4f, 0.2f, 0.01f);
      break;
    case kMagic_Quake:
      if (r < 0.12f) AddHaze(x, z, g_mpiece[i].base, 11);
      break;
    case kMagic_Byrna: {
      Mote *m = AddMote(kMagic_Byrna, x, h, z, 6, 0.42f, 13);
      m->seed = 0;
      break;
    }
    }
  }
  for (int k = 0; k < 10; k++) {
    if (ancilla_type[k] == 0x1c && was[k] != 0x1c)  // he comes down
      for (int n = 0; n < 10; n++) {
        float x = g_link_at[0] + cosf(n * 0.628f) * 10, z = g_link_at[2] + sinf(n * 0.628f) * 7, base = g_world ? StandHeight(x, LinkZ() + 20) * kHeightScale : GroundAt(x, z);
        AddDust(x, z, base, 2.5f + 2 * MagicRand(), 1.1f), AddHaze(x, z, base, 15);
      }
    was[k] = ancilla_type[k], was_step[k] = ancilla_step[k];
  }
  if (link_cape_mode && g_ticks % 7 == 0)
    AddVapor(kMagic_Cape, g_link_at[0], g_link_at[1], g_link_at[2], 9, 0.09f, 34);
}

// The ether makes the whole room white every few pictures. Here its light does that, and
// steadily: while the room is drawn it has its usual colors. Returns whether they were changed.
static bool CalmColors(uint16 was[128]) {
  uint16 *now = g_zenv.ppu->cgram;
  bool ether = false;
  for (int k = 0; k < 10; k++) ether |= ancilla_type[k] == 0x18;
  if (!ether || !g_effects) return false;
  for (int i = 32; i < 128; i++)
    if (now[i] != Filter_Majorly_Whiten_Color(aux_palette_buffer[i])) return false;
  memcpy(was, now, 128 * sizeof(uint16));
  memcpy(now + 32, aux_palette_buffer + 32, 96 * sizeof(uint16));
  now[0] = now[32];
  return true;
}

static void MagicGlow(float x, float h, float z, float r, float code, float way) {
  float up = 1.0f / cosf(kPitch);
  int first = g_nvtx;
  FrontQuad(x - r, x + r, z + 1, h - r * up, h + r * up, -1, 1, -1, 1, code, code);
  for (int i = first; i < g_nvtx; i++) BringNearer(&g_vtx[i], way);  // or the floor cuts it off
}

static void BuildMagic(void) {
  float up = 1.0f / cosf(kPitch);
  for (int i = 0; i < g_num_motes; i++) {
    const Mote *m = &g_motes[i];
    float p = m->age / (float)m->life;
    if (m->dust) {
      float r = m->r * (0.6f + 0.8f * sqrtf(p)) * 1.3f, code = -3000 - m->seed * 2 - fmaxf(0.62f * (1 - p), 0.01f);
      int first = g_nvtx;
      FrontQuad(m->x - r, m->x + r, m->z, m->h - r * up, m->h + r * up, -1.3f, 1.3f, -1.3f, 1.3f, code, code);
      for (int j = first; j < g_nvtx; j++) BringNearer(&g_vtx[j], m->way * 0.4f);
      continue;
    }
    bool vapor = m->r > 3;
    // sparks twinkle; the rest swells and thins out
    float power = m->power * (vapor ? sinf(fminf(p * 1.25f + 0.12f, 1) * 3.1416f) : (1 - p * p) * (0.75f + 0.25f * sinf(m->age * 0.9f + m->seed)));
    if (m->kind == kMagic_Byrna) power = m->power * (1 - p) * (1 - p);
    if (power > 0.005f) MagicGlow(m->x, m->h, m->z, m->r * (vapor && m->kind != kMagic_Byrna ? 1 + p : 1), kMagicLook[m->kind].code - fminf(power, 8), m->way);
  }
  for (int i = 0; i < g_num_mpieces; i++) {
    const MagicLook *look = &kMagicLook[g_mpiece[i].kind];
    float x = g_mpiece[i].x, h = g_mpiece[i].h, z = g_mpiece[i].z;
    // where they lie close together each one gives less, or they would hide the drawing
    float crowd = 0;
    for (int j = 0; j < g_num_mpieces; j++) {
      float dx = g_mpiece[j].x - x, dh = g_mpiece[j].h - h;
      crowd += fmaxf(1 - (dx * dx + dh * dh) / 900, 0);
    }
    MagicGlow(x, h, z, look->radius, look->code - look->glow * (g_world ? 0.6f : 1) / powf(crowd, 0.8f) * (1 + 0.15f * sinf(g_ticks * 0.3f + i)), fmaxf(FreeWay(x, h, z), 6));
  }
  g_num_mpieces = 0;
}
