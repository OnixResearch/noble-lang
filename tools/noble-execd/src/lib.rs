#![forbid(unsafe_code)]
//! Portable `.npkg` Execution Admission Daemon (`noble-execd`) and `binfmt_misc` Handler (`noble-exec`).
//!
//! Architecture (zero kernel patch):
//! - Stock Linux `binfmt_misc` (`:npkg:M::NPKG\x01\x00\x00\x00::.../bin/noble-exec:OC`)
//!   invokes `noble-exec`, which queries `noble-execd` over a Unix domain socket (`ExecAdmit`).
//! - `noble-execd` opens the `.npkg` once (`O_NOFOLLOW | O_NONBLOCK`, regular files only,
//!   bounded `<= 256 MiB`), verifies it in-process via `noble-witness-check::verify_npkg_bytes`,
//!   and atomically caches the verified ELF64 payload at `<cache-dir>/<artifact_blake3>.elf`
//!   with `0o500` read-only permissions and optional `fs-verity` sealing.
//! - `noble-exec` replaces itself directly via `CommandExt::exec` on the cached immutable ELF
//!   (zero `memfd` copy on warm exec, zero `unsafe`).
//! - Library / zero-copy `mmap` callers issue `LibraryAdmit` to obtain verified `exec_text`
//!   bounds, BLAKE3 digests, `header_blake3`, `payload_cache_path`, and `symtab_json`.

pub mod admit;
pub mod cache;
pub mod daemon;
pub mod error;
pub mod io;
pub mod rpc;

pub use rpc::client;
pub use rpc::protocol;

pub const DEFAULT_SOCKET_PATH: &str = "/run/noble-execd/execd.sock";
pub const DEFAULT_CACHE_DIR: &str = "/var/cache/noble-exec";
pub const SOCKET_ENV_VAR: &str = "NOBLE_EXECD_SOCKET";
pub const DAEMON_SCHEMA: &str = "noble-execd-rpc/v1";
