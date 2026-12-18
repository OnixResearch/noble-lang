# `tools/noble-nld1-export` — Direct Lean 4.35 → `NLD1` Binary Merkle-Delta Exporter

Standalone **untrusted** producer tool (0 LOC in `crates/noble-pcc` / `crates/noble-verify-core`) that loads compiled Lean 4.35 `.olean` modules directly via `Lean.importModules (loadExts := false)`, walks the transitive declaration cone in topological order, computes pure-Lean BLAKE3-256 `base_closure_blake3` and `delta_payload_blake3`, and emits canonical `NLD1` (`noble-lean-delta/v1`) binary wire bytes directly without invoking `leanexport` NDJSON.

## Files
- `DirectNld1Export.lean` — Pure Lean 4.35 direct `NLD1` binary emitter + built-in official BLAKE3-256 KAT self-test (`--self-test-blake3`). Runnable via `lean --run` or compiled to native machine code via `lean -c` + `leanc -O3`.
- `Cargo.toml` & `src/main.rs` — Standalone `#![forbid(unsafe_code)]` Rust parity, `BaseProfileAllowlist`, `NoStdLeanKernel` CIC replay, 1-bit tamper, and Zen 5 speedup benchmark runner.

## Usage
```bash
# Pure-Lean BLAKE3 KAT check
lean --run tools/noble-nld1-export/DirectNld1Export.lean --self-test-blake3

# Direct NLD1 delta export (no leanexport NDJSON!)
LEAN_PATH=/path/to/oleans lean --run tools/noble-nld1-export/DirectNld1Export.lean \
  TargetModule -o /tmp/target.nld1 \
  --base-module BaseModule --base-roots baseThm1,baseThm2 -- targetThm

# Run full 4-module parity, CIC replay & Zen 5 speedup benchmark
cargo --offline run --manifest-path tools/noble-nld1-export/Cargo.toml --release -- \
  --scratch-dir /path/to/scratch --iters 5
```
