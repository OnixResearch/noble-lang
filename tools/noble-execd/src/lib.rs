#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "posix-host"), no_std)]
//! Portable `.npkg` Execution Admission Daemon (`noble-execd`) and `binfmt_misc` Handler (`noble-exec`).
//!
//! FCIS Hexagonal Architecture:
//! - Pure `#![no_std] + alloc` core (`error`, `ports`, `rpc::protocol`) compiles offline for
//!   bare-metal targets (`x86_64-unknown-none`, `aarch64-unknown-none`) with ZERO POSIX/std deps.
//! - POSIX host imperative shell (`admit`, `cache`, `daemon`, `io`, `rpc::client`, `bin/*`) is
//!   gated behind `#[cfg(feature = "posix-host")]` (enabled by default for Linux/NixOS/OnixOS).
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

extern crate alloc;
#[cfg(all(test, not(feature = "posix-host")))]
extern crate std;

#[cfg(feature = "posix-host")]
pub mod admit;
#[cfg(feature = "posix-host")]
pub mod agent_eval;
#[cfg(feature = "posix-host")]
pub mod cache;
#[cfg(feature = "posix-host")]
pub mod daemon;
pub mod error;
pub mod fabric_runner;
#[cfg(feature = "posix-host")]
pub mod io;
#[cfg(feature = "posix-host")]
pub mod mcp_eval_server;
#[cfg(feature = "posix-host")]
pub mod microvm_bench;
#[cfg(feature = "posix-host")]
pub mod pku_sip_sandbox;
pub mod ports;
pub mod rpc;
#[cfg(feature = "posix-host")]
pub mod rsi_eval_runner;
#[cfg(feature = "posix-host")]
pub mod snapshot_clone;

#[cfg(feature = "posix-host")]
pub use rpc::client;
pub use rpc::protocol;

pub const DEFAULT_SOCKET_PATH: &str = "/run/noble-execd/execd.sock";
pub const DEFAULT_CACHE_DIR: &str = "/var/cache/noble-exec";
pub const SOCKET_ENV_VAR: &str = "NOBLE_EXECD_SOCKET";
pub const DAEMON_SCHEMA: &str = "noble-execd-rpc/v2";

pub mod cap_trampoline;
#[cfg(feature = "posix-host")]
pub mod cap_trampoline_npkg;
#[cfg(feature = "posix-host")]
pub mod stage1_admit_gate;
