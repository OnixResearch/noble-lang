# `libnoble_crypto.npkg` / `libnoble_crypto.so` — Drop-In Proof-Carrying Cryptography Container

> **Trust Boundary Disclosure:** `build-so.mjs`, `verify-and-smoke.mjs`, `npkg_zero_copy_kats.c`, `zen5_prot_none_fuzz.c`, `iroh-bundle-hotswap.mjs`, and `noble-iroh-store` distribution are **untrusted** build/transport/test tooling outside Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`).
> Before loading `libnoble_crypto.npkg` (default single-file verified container) or `libnoble_crypto.so` (retained for C/FFI compatibility), verify it statically/live via `noble-witness-check verify-npkg` (or `verify-package-so` for standalone `.so`, zero `dlopen`, zero `unsafe`).

## Exported Symbols (`include/noble_crypto.h`)

All 9 x86-64 System V AMD64 kernels (**13,864 B** total executable bytes — down `-67.3%` from Wave 14's `42,354 B`; max stack **256 B** — down `-89.6%` from `2,456 B`; **0** unverified RX bytes, **0** inter-symbol padding, **0** trailing padding) are extracted verbatim from Noble's triple-kernel-verified Lean 4.35 proofs (`verification/gpu-lower/proofs/`), with exact static stack bounds parsed directly from each proof:

| Exported Symbol | Standard | ISA Required | Size (B) | Proved Stack (B) | Lean 4.35 Proof Source |
|---|---|---|---:|---:|---|
| `noble_rfc8439_ct_verify` | RFC 8439 CT 128-bit tag verify & wipe | `x86_64` | 167 | 16 | `NobleCryptoRegAllocByteProof.lean` (`aeadCtVerifyRegAllocChunks`) |
| `noble_chacha20_block` | RFC 8439 §2.3.2 / §2.4.2 128-bit SIMD ChaCha20 | `x86_64+avx2+avx512f+avx512vl` | 534 | 72 | `NobleChaCha20SimdByteProof.lean` (`chacha20SimdChunks`) |
| `noble_poly1305_mac` | RFC 8439 §2.5 RegAlloc Poly1305 MAC & CT verify | `x86_64` | 3,198 | 256 | `NobleCryptoRegAllocByteProof.lean` (`poly1305RegAllocChunks`) |
| `noble_mlkem1024_ntt` | NIST FIPS 203 ML-KEM-1024 RegAlloc + Cached-Zeta (`op=10..13`) NTT/INTT/Mul | `x86_64` | 3,182 | 176 | `NobleNttFastRegAllocByteProof.lean` (`mlkem1024NttFastChunks`) |
| `noble_mldsa87_ntt` | NIST FIPS 204 ML-DSA-87 RegAlloc + Cached-Zeta (`op=10..13`) NTT/INTT/Mul | `x86_64` | 3,303 | 176 | `NobleNttFastRegAllocByteProof.lean` (`mlDsa87NttFastChunks`) |
| `noble_keccak_f1600` | NIST FIPS 202 Fused `rol`+BMI1 `andn` Keccak-f[1600] / SHA3 / SHAKE256 | `x86_64+avx2+bmi1` | 2,232 | 56 | `NobleSha3KeccakFastByteProof.lean` (`keccakF1600FastChunks`) |
| `noble_mlkem1024_fo_select_verify` | NIST FIPS 203 Alg. 18 RegAlloc CT FO implicit-reject select | `x86_64` | 399 | 80 | `NobleCryptoRegAllocByteProof.lean` (`mlkemCtSelectRegAllocChunks`) |
| `noble_mldsa87_verify_gate` | NIST FIPS 204 Alg. 8 RegAlloc CT norm/hint/c_tilde gate | `x86_64` | 603 | 80 | `NobleCryptoRegAllocByteProof.lean` (`mlDsa87VerifyGateRegAllocChunks`) |
| `noble_sha3_sponge_absorb_pad` | NIST FIPS 202 AVX2 SHA3-256 / SHAKE256 sponge rate-absorb XOR & `pad10*1` | `x86_64+avx2` | 246 | 8 | `NobleSha3KeccakFastByteProof.lean` (`sha3AbsorbPadFastChunks`) |

## ELF64 Security Invariants

`build-so.mjs` emits a freestanding, minimal `ET_DYN` shared object with:
- Zero `DT_NEEDED`, zero `PT_INTERP`, zero `PT_TLS`, zero `STT_GNU_IFUNC`, zero `DT_INIT`/`DT_FINI`/`DT_RELA`/`DT_JMPREL`/`DF_TEXTREL`
- Exactly 1 `PF_R | PF_X` `PT_LOAD` segment (W^X clean, **0 unverified executable bytes**, **0** padding)
- Minimal valid 3-entry section header table (`NULL`, `.text`, `.shstrtab`) inside the non-executable RO page so `.dynsym` `st_shndx=1` references a real `.text` section
- Non-executable `PT_GNU_STACK` (`PF_X == 0`)
- Exact `PT_DYNAMIC` file-to-`PT_LOAD` mapped-byte equality (TCB Invariant #9)

## Quick Start & Verification

```bash
# 1. Build 9-kernel libnoble_crypto.npkg (default) + libnoble_crypto.so + noble-crypto-manifest.json
#    (pass --no-npkg only to opt out of .npkg emission)
bun tools/noble-crypto-so/build-so.mjs --out-dir ./dist

# 2. Verify a self-contained .npkg container via trusted noble-witness-check
./scripts/noble verify-npkg --npkg ./dist/libnoble_crypto.npkg --pubkey-json ./lms-pubkey.json --require-replayed

# 3. Run full 6-gate E2E suite (including live 9-symbol Option B independent-kernel replay):
#    build libnoble_crypto.npkg -> noble-witness-check verify-npkg + verify-package-so
#    (static + 9-symbol LIVE Option B --require-replayed via pinned nanoda_bin 8 MiB + con-ron --verified --jobs=1
#    + leanchecker-paranoid --fresh -> status="verified_live_replayed", live_replayed=true,
#    independent_kernel_verified=true + all fail-closed tamper controls)
#    -> live Zen 5 zero-copy mmap (noble_npkg.h, ZERO dlopen) 9-kernel KATs + pre-mmap tamper controls
#    -> >= 9,500-call PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack ABI fuzzing
#    -> live noble-iroh-store QUIC serve/pull (default --verify-mode npkg) + atomic .npkg hot-swap
bun tools/noble-crypto-so/verify-and-smoke.mjs --live-replay

# 4. Validate and run the typed Lattice Nickel release DAG
nickel typecheck workflows/noble-crypto-so-release.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-crypto-so-release.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-crypto-so-release
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-crypto-so-release --allow-local-effects --output json
```

## Zero-Copy `.npkg` Execution & C / Rust FFI Integration

- **Preferred (Zero-Copy `.npkg`, zero `dlopen` / zero `ld-linux.so`):** Include [`tools/noble-pack/include/noble_npkg.h`](../noble-pack/include/noble_npkg.h) alongside [`include/noble_crypto.h`](include/noble_crypto.h) and call `noble_npkg_open("libnoble_crypto.npkg", &pkg, &err)` + `noble_npkg_lookup(&pkg, "noble_chacha20_block")` + `noble_npkg_close(&pkg)`. Every byte of the container (header, 6 sections, and zero-padding gaps) is BLAKE3-verified BEFORE any `PROT_READ | PROT_EXEC` mapping is created.
- **Standalone `.so` Compatibility:** Include [`include/noble_crypto.h`](include/noble_crypto.h) and link or `dlopen("libnoble_crypto.so")` after verifying it statically with `noble-witness-check verify-package-so`. See `include/noble_crypto.h` for exact non-NULL, `restrict`/disjointness, alignment, operation-code, and Lean-proved stack-headroom preconditions.

## Iroh `abi_id` Distribution & Atomic Hot-Swap

Packages are distributed as `.npkg` containers by default in `noble-iroh-store` (`--verify-mode npkg`) under the canonical 4-layer BLAKE3 key `impl/<abi_id>/<npkg_blake3>`. Run `bun tools/noble-crypto-so/iroh-bundle-hotswap.mjs` to exercise live `noble-iroh-store publish`/`inspect-slot`/`serve`/`pull` over `iroh 1.5.0` QUIC in default `npkg` mode and `verify-npkg`-gated atomic hot-swapping between verified `.npkg` revisions with fail-closed 1-bit tamper rejection and zero-copy `mmap` verification.
