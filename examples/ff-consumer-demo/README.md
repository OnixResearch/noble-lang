# Noble Zero-Dependency C99 Consumer Demo

This example demonstrates calling Noble's **13-symbol proof-carrying `libnoble_crypto.npkg`** (`12,540 B` `.text`, `0 B` unverified executable code) directly from plain C99 with:

- **Zero Nix, zero Rust, zero Lean** at consumer runtime
- **Zero `dlopen`, zero `-ldl`, zero `ld-linux.so`** dynamic linker involvement (`noble_npkg_open()` BLAKE3-verifies the entire container before `mmap(PROT_READ | PROT_EXEC)`)

## What `demo.c` Verifies Live

1. **RFC 8439 §2.8.2 "Sunscreen" AEAD ChaCha20-Poly1305** (`noble_aead_chacha20_poly1305_seal` + `noble_aead_chacha20_poly1305_open`):
   - Seals and opens the official RFC 8439 §2.8.2 114-byte test vector and verifies exact ciphertext and 128-bit Poly1305 tag.
   - Flips 1 bit of ciphertext and proves fail-closed rejection (`-33`) plus complete 114-byte plaintext zero-wipe.
2. **NIST FIPS 203 ML-KEM-1024 Core Pipeline** (`noble_mlkem1024_core_pipeline`):
   - Runs AVX2 NTT + polynomial arithmetic + constant-time Fujisaki-Okamoto shared-secret selection (`K'` on match, implicit rejection `K_bar` on 1-bit mismatch).
3. **NIST FIPS 204 ML-DSA-87 Verification Pipeline** (`noble_mldsa87_verify_pipeline`):
   - Runs AVX2 NTT + polynomial subtraction + constant-time Algorithm 8 verification gate (accepts valid norm/hints, rejects `||z||_inf >= 524168` fail-closed with `-55`).

## Build & Run

From an unpacked consumer release bundle:

```sh
make run
```

Or pass an explicit `.npkg` path and any stock C99 compiler (`cc`, `gcc`, or `clang`):

```sh
make CC=gcc NPKG=/path/to/libnoble_crypto.npkg run
```

### Hardware Requirement

`libnoble_crypto.npkg` executes verbatim Lean-proved x86-64 machine code targeting **`x86_64+avx2+bmi1+avx512f+avx512vl`** (`noble_aead_chacha20_poly1305_{seal,open}` use AVX-512VL ChaCha20; ML-KEM-1024 and ML-DSA-87 pipelines use AVX2).
