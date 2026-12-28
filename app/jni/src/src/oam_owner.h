#ifndef ZELDA3_OAM_OWNER_H_
#define ZELDA3_OAM_OWNER_H_

#include "types.h"

// Remembers which figure drew each piece on screen, and where it stood, for the
// 3d view. Kept outside the memory of the game, which never looks at it.
enum {
  kOwner_None,
  kOwner_Link,
  kOwner_Follower,
  kOwner_Sprite,                      // by slot
  kOwner_Cached = kOwner_Sprite + 16,  // of the room Link comes from
  kOwner_Ancilla = kOwner_Cached + 16,
  kOwner_Count = kOwner_Ancilla + 10,
};

typedef struct OamOwners {
  uint8 who[128];
  struct { uint16 x, y; uint8 z, type, state; } at[kOwner_Count];
} OamOwners;

// Those of the picture on screen.
extern OamOwners g_oam_owners;

// Around the code that draws one figure. They don't nest.
void OamOwner_Begin(int who);
void OamOwner_End(void);
void OamOwner_NewFrame(void);
// The pieces go to the screen.
void OamOwner_Show(void);
void OamOwner_Forget(void);

#endif  // ZELDA3_OAM_OWNER_H_
