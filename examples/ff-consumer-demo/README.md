# Noble Zero-Dependency C99 Consumer Demo

This example demonstrates calling Noble's authenticated-byte `.npkg` bundles directly from plain C99 with:

- **Zero Nix, zero Rust, zero Lean** at consumer runtime
- **Zero `dlopen`, zero `-ldl`, zero `ld-linux.so`** dynamic linker involvement (`noble_npkg_open_unadmitted()` BLAKE3-verifies the entire container before `mmap(PROT_READ | PROT_EXEC)`)
- **Explicit fail-closed CPUID gating** (`noble_npkg_detect_host_isa_caps()`): checks required ISA capabilities before calling any AVX-512VL / AVX2 / BMI1 symbol so non-AVX-512 hosts never hit raw `SIGILL`.

## Shipped Authenticated-Byte `.npkg` Bundles Exercised by `demo.c`

Every bundle below authenticates exact executable bytes and complete executable-span coverage.
That is not a proof claim: the static verdict is `authenticated_unreplayed`
(`admitted=false`, `verified=false`). Only a consumer-owned StoreWorld obligation can admit a
proof. Per-symbol tiers record which kernels have a byte-level theorem; HTTP/1.1, DNS and the
aarch64 BLAKE3 slice are labelled `AUTHENTICATED_BYTES`.

1. **`libnoble_crypto.npkg`** (14 symbols, `12,967 B` `.text`, `0 B` uncovered RX, `264 B` max static stack):
   - **Official BLAKE3 7-Round SIMD Compression** (`noble_blake3_compress`, 427 B EVEX, `8 B` stack): exact empty-input KAT (`af1349b9...`) in `op=1` (64 B) and `op=2` (32 B CV) modes + fail-closed `-44` with zero mutation.
   - **RFC 8439 §2.8.2 "Sunscreen" AEAD ChaCha20-Poly1305** (`noble_aead_chacha20_poly1305_{seal,open}`): seal + open + 1-bit ciphertext tamper reject (`-33`) & full 114-byte plaintext zero-wipe.
   - **NIST FIPS 203 ML-KEM-1024 Core Pipeline** (`noble_mlkem1024_core_pipeline`): AVX2 NTT + polynomial arithmetic + constant-time Fujisaki-Okamoto accept (`K'`) & implicit reject (`K_bar`).
   - **NIST FIPS 204 ML-DSA-87 Verification Pipeline** (`noble_mldsa87_verify_pipeline`): AVX2 NTT + polynomial subtraction + constant-time Alg. 8 norm/hint gate accept (`0`) & reject (`-55`).
2. **`libnoble_parse.npkg`** (3 parsers, `5,368 B` `.text`, `0 B` uncovered RX, `352 B` max static stack):
   - **RFC 3629 AVX2 UTF-8 Validator** (`noble_utf8_validate_fast`, 506 B, `8 B` stack): valid 64B+ AVX2 fast-path + multi-byte UTF-8 (`0`), overlong/surrogate/`> U+10FFFF` rejection (`-2`), bad op (`-44`).
   - **RFC 9112 HTTP/1.1 Anti-Smuggling Parser** (`noble_http1_req_parse`): valid request (`0`), CL+TE smuggling (`-7`), bare LF (`-2`), bad op (`-44`).
   - **RFC 1035 DNS Wire Parser** (`noble_dns_wire_parse`): valid query (`0`), compression-pointer self-loop rejection (`-3`), bad op (`-44`).
3. **`libnoble_crypto_fat.npkg`** (4-ISA Multi-ISA Fat `.npkg` under ONE canonical `spec_id`):
   - Bundles `x86_64-avx512vl` (14 symbols), `x86_64-avx2` (9 pure-AVX2/baseline symbols including 473 B AVX2 `noble_blake3_compress`), `aarch64-neon` (freestanding `EM_AARCH64` ELF64), and `wasm32` (WebAssembly 1.0 `\0asm\x01\x00\x00\x00`). Every shipping slice declares `AUTHENTICATED_BYTES`: exact bytes authenticated, no consumer-certified proof.
   - Demonstrates `noble_npkg_select_symbol_for_host()`, explicit per-ISA dispatch via `noble_npkg_select_symbol_for_isa()`, and fail-closed `E_NPKG_NO_COMPATIBLE_ISA` / `E_NPKG_SYMBOL_NOT_FOUND`.

## Build & Run

From an unpacked consumer release bundle:

```sh
./bin/noble-pack verify-bundle
# Or execute the demo kernels as explicitly unadmitted code:
./bin/noble-pack verify-bundle --run-unadmitted-demo
```

Or via `make`:

```sh
cd examples/ff-consumer-demo && make run
```

Or pass an explicit C99 compiler (`cc`, `gcc`, or `clang`):

```sh
make CC=clang run
```
