#![forbid(unsafe_code)]
//! Length-delimited JSON RPC protocol (`#![no_std]`) and Unix socket client (`posix-host`).

#[cfg(feature = "posix-host")]
pub mod client;
pub mod protocol;
