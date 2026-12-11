/*
 * Forwarding header to canonical tools/noble-pack/include/noble_npkg.h.
 * Ensures both `-I tools/noble-pack/include` and `-I tools/noble-crypto-so/include`
 * resolve to the exact same zero-copy multi-ISA C99 .npkg loader without drift.
 */
#ifndef NOBLE_CRYPTO_SO_NOBLE_NPKG_FWD_H
#define NOBLE_CRYPTO_SO_NOBLE_NPKG_FWD_H

#include "../../noble-pack/include/noble_npkg.h"

#endif /* NOBLE_CRYPTO_SO_NOBLE_NPKG_FWD_H */
