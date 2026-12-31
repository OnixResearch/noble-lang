# Noble C99 & Rust Consumer Demo (`examples/ff-consumer-demo`)

This directory demonstrates both **first-class admitted `.npkg` v3 loading** and **legacy read-only container inspection** with **zero raw C executable mappings** and **zero `dlopen` / `-ldl` in the standalone C99 build**.

## 1. First-Class Admitted `.npkg` v3 Loading (Recommended)

- **Canonical Drop-In Packs (`noble-crypto.npkg`, `noble-parse.npkg`, `noble-db-kernels.npkg`):**
  Every drop-in pack ships a keyless BLAKE3-pinned `pins/pinned-spec-manifest.json` (`noble-pinned-spec-manifest/v2`), a code-binding `pins/admission-policy.json` (`noble-npkg-v3-admission-policy/v1`), O(1) `ByteArrayRef` digest-binding reflexivity witnesses (`<500` CIC steps, `evidence_tier: "CODE_DIGEST_BOUND_ONLY"`), and C/Rust/Go/Bun bindings targeting `noble_npkg_open_admitted_v3`. Because `Eq c c` reflexivity deltas prove code-digest binding only (not semantic refinement), verifying a drop-in pack ALWAYS reports `admitted: false, spec_verified: false` and requires an explicit out-of-band `--base-closure-blake3 <64-hex>` pin (or `verify_dropin_pack_suite_with_out_of_band_pins` for out-of-band consumer pins/policy). Production `admitted: true, spec_verified: true` verification requires explicit out-of-band CLI trust anchors (`--require-admitted` with `--pubkey`/`--keyless-pins` + `--crypto-policy` + `--parse-policy`) over semantic refinement proofs — never silent in-bundle self-attestation.
- **C99 (`demo.c` -> `noble_npkg_open_admitted()`):**
  Routes exclusively through `libnoble_verify_abi` (`noble_npkg_open_admitted_v3`), which executes:
  1. Unconditional `#![no_std]` `NoStdLeanKernel` CIC replay of 100% of embedded `NLD1` proofs,
  2. Mandatory consumer-owned expected theorem statements + exact per-symbol code-byte bindings + meaning-closure pins,
  3. Production NIST SP 800-208 LMS/HSS authentication with unconditional `DEV_CI_LMS_PUBKEY_BLAKE3` rejection, and
  4. OS W^X RX sealing through the single Rust `SealPermit` + `OsExecMemoryPort` choke point (with irreversible RX revocation on `noble_npkg_admitted_close_v3`).
  Any unadmitted, legacy v1/v2, keyless, tampered, or dev-key package fails closed before any executable page is mapped.
- **Rust (`rust_embed_npkg_example.rs`):**
  Shows the 5-line `open_admitted_npkg_v3_lms()` workflow calling `noble_embed::npkg_v3::verify_npkg_v3_and_seal_rx` (and two-step `verify_npkg_v3_embed_admitted` + `seal_admitted_npkg_v3_rx`) over `NpkgV3Auth` + `NpkgV3AdmissionPolicy`.

## 2. Legacy Read-Only Inspection (`--run-unadmitted`)

Legacy v1/v2 bundles (`libnoble_crypto.npkg`, `libnoble_parse.npkg`, `libnoble_crypto_fat.npkg`) authenticate exact executable bytes (`admitted=false`, `verified=false`, no proof replay). `noble_npkg_inspect()` performs read-only container & multi-ISA symbol inspection, while `noble_npkg_open_unadmitted()` fails closed with `E_EXEC_PORT_REQUIRED`.

## Build & Run

```sh
# Standalone zero-dependency C99 build (zero -ldl, zero Rust/Lean runtime)
make -C examples/ff-consumer-demo demo
./examples/ff-consumer-demo/demo --admitted-check

# Link against libnoble_verify_abi for live `.npkg` v3 admitted loading
cargo build --offline --manifest-path tools/noble-verify-abi/Cargo.toml --lib
make -C examples/ff-consumer-demo admitted-check
```
