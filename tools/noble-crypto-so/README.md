# `libnoble_crypto.so` — Drop-In Proof-Carrying Cryptography Shared Library

> **Trust Boundary Disclosure:** `build-so.mjs`, `verify-and-smoke.mjs`, `zen5_prot_none_fuzz.c`, `iroh-bundle-hotswap.mjs`, and `noble-iroh-store` distribution are **untrusted** build/transport/test tooling outside Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`).
> Before loading `libnoble_crypto.so` in any consumer, verify it statically with `noble-witness-check verify-package-so` (zero `dlopen`, zero `unsafe`).

## Exported Symbols (`include/noble_crypto.h`)

All 9 x86-64 System V AMD64 kernels (42,354 B total executable bytes, **0** unverified RX bytes, **0** inter-symbol padding, **0** trailing padding) are extracted verbatim from Noble's triple-kernel-verified Lean 4.35 proofs (`verification/gpu-lower/proofs/`), with exact `swStaticStackBound` values parsed directly from each proof:

| Exported Symbol | Standard | Size (B) | Proved Stack (B) | Lean 4.35 Proof Source |
|---|---|---:|---:|---|
| `noble_rfc8439_ct_verify` | RFC 8439 CT 128-bit tag verify & wipe | 436 | 136 | `NobleChaCha20Poly1305E2E.lean` (`aeadCtVerifyChunks`) |
| `noble_chacha20_block` | RFC 8439 §2.3.2 / §2.4.2 ChaCha20 | 4,226 | 1,032 | `NobleRfc8439LoopByteProof.lean` (`chacha20BlockChunks`) |
| `noble_poly1305_mac` | RFC 8439 §2.5 Poly1305 MAC & CT verify | 6,257 | 1,624 | `NoblePoly1305FullByteProof.lean` (`poly1305Chunks`) |
| `noble_mlkem1024_ntt` | NIST FIPS 203 ML-KEM-1024 NTT/INTT/Mul | 7,171 | 1,864 | `NobleMlKem1024FullByteProof.lean` (`mlkem1024NttChunks`) |
| `noble_mldsa87_ntt` | NIST FIPS 204 ML-DSA-87 NTT/INTT/Mul | 6,390 | 1,688 | `NobleMlDsa87FullByteProof.lean` (`mlDsa87NttChunks`) |
| `noble_keccak_f1600` | NIST FIPS 202 Keccak-f[1600] / SHA3 / SHAKE256 | 14,509 | 2,456 | `NobleKeccakF1600FullByteProof.lean` (`keccakF1600Chunks`) |
| `noble_mlkem1024_fo_select_verify` | NIST FIPS 203 Alg. 18 CT FO implicit-reject select | 922 | 280 | `NobleMlKem1024E2E.lean` (`mlkemCtSelectChunks`) |
| `noble_mldsa87_verify_gate` | NIST FIPS 204 Alg. 8 CT norm/hint/c_tilde gate | 1,536 | 520 | `NobleMlDsa87E2E.lean` (`mlDsa87VerifyGateChunks`) |
| `noble_sha3_sponge_absorb_pad` | NIST FIPS 202 SHA3-256 / SHAKE256 sponge rate-absorb XOR & `pad10*1` | 907 | 248 | `NobleSha3ShakeE2E.lean` (`sha3AbsorbPadChunks`) |

## ELF64 Security Invariants

`build-so.mjs` emits a freestanding, minimal `ET_DYN` shared object with:
- Zero `DT_NEEDED`, zero `PT_INTERP`, zero `PT_TLS`, zero `STT_GNU_IFUNC`, zero `DT_INIT`/`DT_FINI`/`DT_RELA`/`DT_JMPREL`/`DF_TEXTREL`
- Exactly 1 `PF_R | PF_X` `PT_LOAD` segment (W^X clean, **0 unverified executable bytes**, **0** padding)
- Minimal valid 3-entry section header table (`NULL`, `.text`, `.shstrtab`) inside the non-executable RO page so `.dynsym` `st_shndx=1` references a real `.text` section
- Non-executable `PT_GNU_STACK` (`PF_X == 0`)
- Exact `PT_DYNAMIC` file-to-`PT_LOAD` mapped-byte equality (TCB Invariant #9)

## Quick Start & Verification

```bash
# 1. Build 9-kernel libnoble_crypto.so + noble-crypto-manifest.json
bun tools/noble-crypto-so/build-so.mjs --out-dir ./dist

# 2. Run full 6-gate E2E suite (including live 9-symbol Option B independent-kernel replay):
#    build -> noble-witness-check verify-package-so (detached + 9-symbol offline --symbol-receipts
#    + 9-symbol LIVE Option B --require-replayed via pinned nanoda_bin 8 MiB + con-ron --verified --jobs=1
#    + leanchecker-paranoid --fresh -> status="verified_live_replayed", live_replayed=true,
#    independent_kernel_verified=true + all fail-closed tamper controls)
#    -> live Zen 5 9-kernel KATs -> >= 9,500-call PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack
#    ABI fuzzing -> live noble-iroh-store QUIC serve/pull + atomic hot-swap
bun tools/noble-crypto-so/verify-and-smoke.mjs --live-replay

# 3. Validate and run the typed Lattice Nickel release DAG
nickel typecheck workflows/noble-crypto-so-release.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-crypto-so-release.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-crypto-so-release
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-crypto-so-release --allow-local-effects --output json
```

## C / Rust FFI Integration

Include [`include/noble_crypto.h`](include/noble_crypto.h) and link or `dlopen("libnoble_crypto.so")` after verifying it statically with `noble-witness-check verify-package-so`. See `include/noble_crypto.h` for exact non-NULL, `restrict`/disjointness, alignment, operation-code, and Lean-proved stack-headroom preconditions.

## Iroh `abi_id` Distribution & Atomic Hot-Swap

Packages are addressed in `noble-iroh-store` under the canonical 4-layer BLAKE3 key `impl/<abi_id>/<artifact_blake3>`. Run `bun tools/noble-crypto-so/iroh-bundle-hotswap.mjs` to exercise live `noble-iroh-store publish`/`inspect-slot`/`serve`/`pull` over `iroh 1.5.0` QUIC and `verify-package-so`-gated atomic hot-swapping between verified revisions with fail-closed 1-bit tamper rejection.
