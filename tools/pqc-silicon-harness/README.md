# CNSA 2.0 PQC Live x86-64 Silicon Parity Harnesses (`PROT_NONE` + Poisoned Stack)

Reproducible repo-relative silicon parity harnesses for all 12 pure-`.nssa` CNSA 2.0 post-quantum cryptography & streaming BLAKE3 kernels (`kernels/crypto/*.nssa`), compiled directly by `noble-lower compile-store-world` and `noble-lower compile-store-world-regalloc` (`24` standalone x86-64 ELF64 `.so` binaries, zero Clang/LLVM codegen for the kernels).

## What Is Verified Live on Hardware
- Leading and trailing `PROT_NONE` 4 KiB guard pages around every kernel buffer (1-byte out-of-bounds access triggers immediate `SIGSEGV`).
- Poisoned 4–8 KiB stack frames (`0xA5` / `0xdeadbeefcafebabe`) before every call to detect uninitialized stack reads.
- Inline-assembly System V AMD64 callee-saved register canary verification across every single invocation.
- **Track 1 (`cargo xtask pqc-silicon-keccak-lms-parity` + `zen5_guard.c`):** `keccak_f1600`, `lms_verify`, and `lms_ct_root_eq` vs FIPS 202 KATs + independent SP 800-208 `LMS_SHAKE_M32_H5` signer/verifier (`0` `%io` mutations, `100%` 1-bit tamper rejection).
- **Track 2 (`mlkem1024_parity.c`):** `mlkem1024_ntt`, `mlkem1024_poly`, and `mlkem1024_ct_select` vs schoolbook `Z_3329[X]/(X^256+1)` + FIPS 203 reference codecs, including:
  - `mlkem1024_ct_select` overlapping `%out = %keys + offset` (`offset ∈ {0, 8, 16, 24, 32}`) aliasing tests for both `ct_eq == 0` and `ct_eq != 0`.
  - `mlkem1024_poly` Op 4 (`ByteDecode_12`) non-canonical `>= 3329` rejection (`-22`) with full 512-byte `%io[0..512)` zero-scrub check.
- **Track 3 (`mldsa87_parity.c`):** `ml_dsa87_ntt`, `ml_dsa87_poly`, and `ml_dsa87_verify_gate` vs schoolbook `Z_8380417[X]/(X^256+1)` + FIPS 204 reference algorithms, including:
  - `ml_dsa87_poly` Op 6 (`UseHint`) invalid hint `h[i] > 1` fail-closed rejection (`-55`) with full 1024-byte `r1'` zero-scrub check.
  - `ml_dsa87_poly` Op 7 (`CheckNorm`) `coeff >= q` fail-closed rejection (`-55`) with clean `0` output write.
- **Track 4 (`acvp_streaming_parity.c` + `cargo xtask pqc-silicon-acvp-streaming`):** `mlkem1024_acvp_codec` (FIPS 203 `Compress`/`Decompress`, `ByteEncode_12`/`ByteDecode_12` §7.2 `< 3329` modulus check + scrub, `SamplePolyCBD_2`, `SampleNTT` rejection sampling), `mldsa87_acvp_codec` (FIPS 204 `SimpleBitPack_10`/`BitPack_20`, `HintBitUnpack` Algorithm 21 strict ascending + `omega <= 75` + zero tail + scrub, `ZNormGate`), and `blake3_streaming_tree` (multi-chunk binary Merkle CV stack streaming `0 B..65536 B` + multi-block XOF + 1-bit chunk flip tamper controls), `8,299` live `PROT_NONE` + `0xA5A5A5A5DEADBEEF` poisoned-stack calls (`0` mismatches, `0` SIGSEGV, `0` ABI clobbers).

## Usage
```bash
cargo xtask pqc-silicon-run-all --noble-lower target/release/noble-lower
cargo xtask pqc-silicon-acvp-streaming --noble-lower target/release/noble-lower
```
Optional flags: `--cc <compiler>`, `--build-dir <directory>`.
