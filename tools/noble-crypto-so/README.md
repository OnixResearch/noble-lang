# `libnoble_crypto.so` — Drop-In Proof-Carrying Cryptography Shared Library

> **Trust Boundary Disclosure:** `build-so.mjs`, `verify-and-smoke.mjs`, and `noble-iroh-store` distribution are **untrusted** build/transport tooling outside Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`).
> Before loading `libnoble_crypto.so` in any consumer, verify it statically with `noble-witness-check verify-package-so` (zero `dlopen`, zero `unsafe`).

## Exported Symbols (`include/noble_crypto.h`)

All 6 x86-64 System V AMD64 kernels are extracted verbatim from Noble's triple-kernel-verified Lean 4.35 proofs (`verification/gpu-lower/proofs/`):

| Exported Symbol | Standard | Lean 4.35 Proof Source |
|---|---|---|
| `noble_rfc8439_ct_verify` | RFC 8439 CT 128-bit tag verify | `NobleChaCha20Poly1305E2E.lean` (`aeadCtVerifyChunks`) |
| `noble_chacha20_block` | RFC 8439 §2.3.2 / §2.4.2 ChaCha20 | `NobleRfc8439LoopByteProof.lean` (`chacha20BlockChunks`) |
| `noble_poly1305_mac` | RFC 8439 §2.5 Poly1305 MAC & CT verify | `NoblePoly1305FullByteProof.lean` (`poly1305Chunks`) |
| `noble_mlkem1024_ntt` | NIST FIPS 203 ML-KEM-1024 NTT/INTT | `NobleMlKem1024FullByteProof.lean` (`mlkem1024NttChunks`) |
| `noble_mldsa87_ntt` | NIST FIPS 204 ML-DSA-87 NTT/INTT | `NobleMlDsa87FullByteProof.lean` (`mlDsa87NttChunks`) |
| `noble_keccak_f1600` | NIST FIPS 202 Keccak-f[1600] / SHA3 / SHAKE256 | `NobleKeccakF1600FullByteProof.lean` (`keccakF1600Chunks`) |

## ELF64 Security Invariants

`build-so.mjs` emits a freestanding, minimal `ET_DYN` shared object with:
- Zero `DT_NEEDED`, zero `PT_INTERP`, zero `PT_TLS`, zero `DT_INIT`/`DT_FINI`/`DT_RELA`/`DT_JMPREL`/`DF_TEXTREL`
- Exactly 1 `PF_R | PF_X` `PT_LOAD` segment (W^X clean, 0 unverified executable bytes)
- Non-executable `PT_GNU_STACK` (`PF_X == 0`)
- Exact `PT_DYNAMIC` file-to-`PT_LOAD` mapped-byte equality (TCB Invariant #9)

## Quick Start

```bash
# 1. Build libnoble_crypto.so + noble-crypto-manifest.json
bun tools/noble-crypto-so/build-so.mjs --out-dir ./dist

# 2. Verify statically with noble-witness-check + run live x86-64 KATs + Iroh bundle check
bun tools/noble-crypto-so/verify-and-smoke.mjs
```

## C / Rust FFI Integration

Include [`include/noble_crypto.h`](include/noble_crypto.h) and link or `dlopen("libnoble_crypto.so")`:

```c
#include "noble_crypto.h"
uint8_t ctx[NOBLE_POLY1305_CTX_BYTES] = {0};
uint8_t io[NOBLE_POLY1305_IO_BYTES] = {0};
int64_t rc = noble_poly1305_mac(ctx, io, NOBLE_POLY1305_OP_MAC, msg_len);
```

In Rust, declare `extern "C"` bindings matching `include/noble_crypto.h` or load dynamically via `libloading` after verifying `libnoble_crypto.so` with `noble-witness-check verify-package-so`.

## Iroh `abi_id` Distribution

Packages are addressed in `noble-iroh-store` under the canonical 4-layer BLAKE3 key:

```text
impl/<abi_id>/<artifact_blake3>
```

Consumers pull by `<abi_id>` (e.g., `noble pull <abi_id>` / `noble-iroh-store sync --abi-id <abi_id>`) and gate admission on `noble-witness-check`.
