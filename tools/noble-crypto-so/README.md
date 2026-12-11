# `libnoble_crypto.npkg` / `libnoble_crypto.so` — Drop-In Proof-Carrying Cryptography Container

> **Trust Boundary Disclosure:** `build-so.mjs`, `verify-and-smoke.mjs`, `npkg_zero_copy_kats.c`, `zen5_prot_none_fuzz.c`, `iroh-bundle-hotswap.mjs`, and `noble-iroh-store` distribution are **untrusted** build/transport/test tooling outside Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`).
> Before loading `libnoble_crypto.npkg` (default single-file verified container) or `libnoble_crypto.so` (retained for C/FFI compatibility), verify it statically/live via `noble-witness-check verify-npkg` (or `verify-package-so` for standalone `.so`, zero `dlopen`, zero `unsafe`).

## Exported Symbols (`include/noble_crypto.h`)

All 14 x86-64 System V AMD64 kernels (10 primitives + 4 hash-linked whole-protocol compositions; **12,967 B** total executable bytes, **264 B** max static stack, **0** unverified RX bytes, **0** inter-symbol padding, **0** trailing padding) are extracted verbatim from Noble's triple-kernel-verified Lean 4.35 proofs (`verification/gpu-lower/proofs/`), with exact static stack bounds parsed directly from each proof:

| Exported Symbol | Standard | ISA Required | Size (B) | Proved Stack (B) | Lean 4.35 Proof Source |
|---|---|---|---:|---:|---|
| `noble_rfc8439_ct_verify` | RFC 8439 CT 128-bit tag verify & wipe | `x86_64` | 167 | 16 | `NobleCryptoRegAllocByteProof.lean` (`aeadCtVerifyRegAllocChunks`) |
| `noble_chacha20_block` | RFC 8439 §2.3.2 / §2.4.2 128-bit SIMD ChaCha20 | `x86_64+avx2+avx512f+avx512vl` | 534 | 72 | `NobleChaCha20SimdByteProof.lean` (`chacha20SimdChunks`) |
| `noble_mlkem1024_ntt` | NIST FIPS 203 ML-KEM-1024 16×i16 AVX2 Seiler-Montgomery NTT/INTT/Mul (`op=1..5,10..13`) | `x86_64+avx2` | 1,846 | 8 | `NobleNttAvx2SimdByteProof.lean` (`mlkem1024NttAvx2Chunks`) |
| `noble_mldsa87_ntt` | NIST FIPS 204 ML-DSA-87 8×i32 AVX2 Montgomery NTT/INTT/Mul (`op=1..5,10..13`) | `x86_64+avx2` | 2,021 | 8 | `NobleNttAvx2SimdByteProof.lean` (`mlDsa87NttAvx2Chunks`) |
| `noble_mlkem1024_fo_select_verify` | NIST FIPS 203 Alg. 18 RegAlloc CT FO implicit-reject select | `x86_64` | 399 | 80 | `NobleCryptoRegAllocByteProof.lean` (`mlkemCtSelectRegAllocChunks`) |
| `noble_mldsa87_verify_gate` | NIST FIPS 204 Alg. 8 RegAlloc CT norm/hint/c_tilde gate | `x86_64` | 603 | 80 | `NobleCryptoRegAllocByteProof.lean` (`mlDsa87VerifyGateRegAllocChunks`) |
| `noble_aead_chacha20_poly1305_seal` | RFC 8439 §2.8 Arbitrary-length streaming AEAD Seal | `x86_64+avx2+avx512f+avx512vl` | 1,673 | 264 | `NobleWholeProtocolCryptoByteProof.lean` (`aeadSealComposedChunks`) |
| `noble_aead_chacha20_poly1305_open` | RFC 8439 §2.8 Arbitrary-length streaming AEAD Open + zero-wipe | `x86_64+avx2+avx512f+avx512vl` | 1,829 | 264 | `NobleWholeProtocolCryptoByteProof.lean` (`aeadOpenComposedChunks`) |
| `noble_mlkem1024_core_pipeline` | NIST FIPS 203 ML-KEM-1024 NTT + poly add + CT compare + FO select | `x86_64+avx2` | 292 | 176 | `NobleWholeProtocolCryptoByteProof.lean` (`mlkemCorePipelineChunks`) |
| `noble_mldsa87_verify_pipeline` | NIST FIPS 204 ML-DSA-87 NTT + poly sub + Alg. 8 verify gate | `x86_64+avx2` | 244 | 176 | `NobleWholeProtocolCryptoByteProof.lean` (`mldsaVerifyPipelineChunks`) |
| `noble_poly1305_mac` | RFC 8439 §2.5 Radix-$2^{64}$ (`mul`/`add`/`adc`) Poly1305 MAC & CT verify | `x86_64` | 454 | 72 | `NoblePoly1305FastByteProof.lean` (`poly1305FastChunks`) |
| `noble_keccak_f1600` | NIST FIPS 202 Fused `rol`+BMI1 `andn` Keccak-f[1600] / SHA3 / SHAKE256 | `x86_64+avx2+bmi1` | 2,232 | 56 | `NobleSha3KeccakFastByteProof.lean` (`keccakF1600FastChunks`) |
| `noble_sha3_sponge_absorb_pad` | NIST FIPS 202 AVX2 SHA3-256 / SHAKE256 sponge rate-absorb XOR & `pad10*1` | `x86_64+avx2` | 246 | 8 | `NobleSha3KeccakFastByteProof.lean` (`sha3AbsorbPadFastChunks`) |
| `noble_blake3_compress` | Official BLAKE3 7-round EVEX `vprord` SIMD compression (`op=1` 64 B / `op=2` 32 B) | `x86_64+avx2+avx512f+avx512vl` | 427 | 8 | `NobleBlake3FastByteProof.lean` (`blake3CompressFastChunks`) |

## Live AMD Zen 5 Interleaved Performance Receipts (`tools/noble-compiler-lab-bench`)

Measured on pinned CPU 2 (`aspen3`, 40 interleaved samples, 5 warmups, 72/72 bit-for-bit equivalence checks, `0` mismatches, `0` unverified RX bytes) against `clang 21.1.8 -O3 -march=native`:

| Kernel | Wave 15 Baseline | Wave 17 Upgraded | `clang 21.1.8 -O3 -march=native` | Speedup vs Wave 15 / vs Clang `-O3 native` |
|---|---:|---:|---:|---|
| `noble_poly1305_mac` (1,024 B) | `1,741.89 ns` | **`224.09 ns`** (`4,358 MiB/s`) | `657.80 ns` | **`7.77x` / `2.94x` faster** |
| `noble_mlkem1024_ntt` (`op=11` cached) | `2,426.00 ns` | **`92.09 ns`** (`5,302 MiB/s`) | `763.51 ns` | **`26.34x` / `8.29x` faster** |
| `noble_mldsa87_ntt` (`op=11` cached) | `4,275.46 ns` | **`237.04 ns`** (`4,120 MiB/s`) | `876.71 ns` | **`18.04x` / `3.70x` faster** |
| `noble_keccak_f1600` (200 B) | `228.97 ns` | **`238.79 ns`** | `486.74 ns` | **`2.04x` faster than Clang** |
| `noble_sha3_sponge_absorb_pad` (136 B) | `5.25 ns` | **`5.52 ns`** | `9.32 ns` | **`1.69x` faster than Clang** |
| `noble_chacha20_block` (64 B) | `93.20 ns` | **`94.52 ns`** | `114.61 ns` | **`1.21x` faster than Clang** |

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
