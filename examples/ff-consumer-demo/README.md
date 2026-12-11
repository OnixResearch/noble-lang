# Noble Zero-Dependency C99 Consumer Demo

This example demonstrates calling Noble's **14-symbol proof-carrying `libnoble_crypto.npkg`** (`12,967 B` `.text`, `0 B` unverified executable code, `264 B` max static stack) directly from plain C99 with:

- **Zero Nix, zero Rust, zero Lean** at consumer runtime
- **Zero `dlopen`, zero `-ldl`, zero `ld-linux.so`** dynamic linker involvement (`noble_npkg_open()` BLAKE3-verifies the entire container before `mmap(PROT_READ | PROT_EXEC)`)

## What `demo.c` Verifies Live (4 Verified Pipelines)

1. **Official BLAKE3 7-Round SIMD Compression** (`noble_blake3_compress`):
   - Runs verbatim Lean-proved 427-byte EVEX `vprord` compression (`8 B` stack) and verifies bit-for-bit equality against the official BLAKE3 empty-input test vector (`af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262`) in both `op=1` (64 B full output) and `op=2` (32 B CV) modes, plus fail-closed `-44` rejection with zero mutation on invalid `op`.
2. **RFC 8439 §2.8.2 "Sunscreen" AEAD ChaCha20-Poly1305** (`noble_aead_chacha20_poly1305_seal` + `noble_aead_chacha20_poly1305_open`):
   - Seals and opens the official RFC 8439 §2.8.2 114-byte test vector and verifies exact ciphertext and 128-bit Poly1305 tag.
   - Flips 1 bit of ciphertext and proves fail-closed rejection (`-33`) plus complete 114-byte plaintext zero-wipe.
3. **Post-Quantum NIST FIPS 203 ML-KEM-1024 Core Pipeline** (`noble_mlkem1024_core_pipeline`):
   - Runs AVX2 NTT + polynomial arithmetic + constant-time Fujisaki-Okamoto shared-secret selection (`K'` on match, implicit rejection `K_bar` on 1-bit mismatch).
4. **Post-Quantum NIST FIPS 204 ML-DSA-87 Verification Pipeline** (`noble_mldsa87_verify_pipeline`):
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

`libnoble_crypto.npkg` executes verbatim Lean-proved x86-64 machine code targeting **`x86_64+avx2+bmi1+avx512f+avx512vl`** (`noble_blake3_compress` and `noble_aead_chacha20_poly1305_{seal,open}` use AVX-512VL; ML-KEM-1024 and ML-DSA-87 pipelines use AVX2).
