#include "oam_owner.h"
#include <string.h>
#include "variables.h"

OamOwners g_oam_owners;
static OamOwners g_next;
static OamEnt g_before[128];
static int g_who;

void OamOwner_Begin(int who) {
  g_who = who;
  memcpy(g_before, oam_buf, sizeof(g_before));
  uint16 x = link_x_coord, y = link_y_coord;
  uint8 z = 0, type = 0, state = 0;
  if (who >= kOwner_Ancilla) {
    int k = who - kOwner_Ancilla;
    x = ancilla_x_lo[k] | ancilla_x_hi[k] << 8, y = ancilla_y_lo[k] | ancilla_y_hi[k] << 8;
    z = ancilla_z[k], type = ancilla_type[k];
  } else if (who >= kOwner_Cached) {
    int k = who - kOwner_Cached;
    x = alt_sprite_x_lo[k] | alt_sprite_x_hi[k] << 8, y = alt_sprite_y_lo[k] | alt_sprite_y_hi[k] << 8;
    z = alt_sprite_height_above_shadow[k], type = alt_sprite_type[k], state = alt_sprite_state[k];
  } else if (who >= kOwner_Sprite) {
    int k = who - kOwner_Sprite;
    x = sprite_x_lo[k] | sprite_x_hi[k] << 8, y = sprite_y_lo[k] | sprite_y_hi[k] << 8;
    z = sprite_z[k], type = sprite_type[k], state = sprite_state[k];
  }
  g_next.at[who].x = x, g_next.at[who].y = y;
  g_next.at[who].z = z, g_next.at[who].type = type, g_next.at[who].state = state;
}

void OamOwner_End(void) {
  for (int i = 0; i < 128; i++)
    if (memcmp(&g_before[i], &oam_buf[i], sizeof(OamEnt)))
      g_next.who[i] = g_who;
}

void OamOwner_NewFrame(void) {
  memset(g_next.who, 0, sizeof(g_next.who));
}

void OamOwner_Show(void) {
  g_oam_owners = g_next;
}

void OamOwner_Forget(void) {
  memset(&g_next, 0, sizeof(g_next));
  memset(&g_oam_owners, 0, sizeof(g_oam_owners));
}
