// Compile-time pins injected from pins/verifier-toolchain.json by crates/noble-pcc/build.rs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEFAULT_LEAN_BIN: &'static str = env!("NOBLE_PIN_DEFAULT_LEAN_BIN");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN_435_BINARY_PATH: &'static str = DEFAULT_LEAN_BIN;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN_435_STORE_PREFIX: &'static str = env!("NOBLE_PIN_LEAN_435_STORE_PREFIX");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN_435_BINARY_BLAKE3: &'static str = env!("NOBLE_PIN_LEAN_435_BINARY_BLAKE3");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN_435_BINARY_SHA256: &'static str = env!("NOBLE_PIN_LEAN_435_BINARY_SHA256");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LIBLEANSHARED_435_BLAKE3: &'static str =
    env!("NOBLE_PIN_LIBLEANSHARED_435_BLAKE3");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LIBLEANSHARED_435_SHA256: &'static str =
    env!("NOBLE_PIN_LIBLEANSHARED_435_SHA256");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LIBINIT_SHARED_435_BLAKE3: &'static str =
    env!("NOBLE_PIN_LIBINIT_SHARED_435_BLAKE3");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LIBINIT_SHARED_435_SHA256: &'static str =
    env!("NOBLE_PIN_LIBINIT_SHARED_435_SHA256");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEANEXPORT_435_BLAKE3: &'static str = env!("NOBLE_PIN_LEANEXPORT_435_BLAKE3");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEANEXPORT_435_SHA256: &'static str = env!("NOBLE_PIN_LEANEXPORT_435_SHA256");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NANODA_435_BLAKE3: &'static str = env!("NOBLE_PIN_NANODA_435_BLAKE3");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NANODA_435_SHA256: &'static str = env!("NOBLE_PIN_NANODA_435_SHA256");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_CON_RON_435_BLAKE3: &'static str = env!("NOBLE_PIN_CON_RON_435_BLAKE3");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_CON_RON_435_SHA256: &'static str = env!("NOBLE_PIN_CON_RON_435_SHA256");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEANCHECKER_PARANOID_435_BLAKE3: &'static str =
    env!("NOBLE_PIN_LEANCHECKER_PARANOID_435_BLAKE3");
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEANCHECKER_PARANOID_435_SHA256: &'static str =
    env!("NOBLE_PIN_LEANCHECKER_PARANOID_435_SHA256");
