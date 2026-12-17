# Design: Complete `NobleNativeRefine` Validator, Closed-Form Fuel & 76-Kernel Corpus Closure

## 1. Grounded Baseline (`2f4e2dbd`, 2026-12-16)

- **`verification/pcc-route-coverage.json` (`unpinned-dev`):**
  - `76` total kernels (`70` positive + `6` explicit must-reject controls in `verification/baseline-manifest.json`).
  - `regalloc_linked`: `45` verified, `20` rejected, `4` resource-skipped (`keccak_f1600`, `lms_verify`, `mcp_json_egress_gatekeeper`, `http1_req_parse`), `7` not compiled.
  - `regalloc_leaf`: `0` verified (diagnostic-only, not release-eligible).
- **`NobleNativeRefine` (`NobleRegionMachine`, `NobleNativeSym`, `NobleNativeRefine{,Sound,Mem,Path,Walk}`):**
  - Currently validates 3 images: regalloc Myers (`2,195 B`), superopt Myers (`1,917 B`), and regalloc `literal_find` (`1,026 B`).
  - Decoder reads `41 / 64` superopt-lowered kernels; first gaps are `imul imm32` (9), `rol` (8), 32-bit ALU (2), AVX2 (2), `bswap` (2).
  - Validator lacks `loadBE`/`storeBE`+`bswap` and `call_sw`.
  - Fuel bound is existential (`∃ N`); `literal_find` proves bounds safety only (not first-match result); `levenshtein_scalar.nssa` has no native proof.

## 2. Architectural Upgrades

### 2.1 64/64 Decoder, Big-Endian & `call_sw` Validator Support
1. **Decoder & Machine (`NobleNativeMachine` / `NobleRegionMachine`):**
   - Add exact x86-64 byte decoders and step semantics for: `imul r64, r/m64, imm32` (`0x69`), `rol r64, imm8/cl` (`0xC1 /0`, `0xD3 /0`), 32-bit zero-extending ALU ops (`add`/`sub`/`and`/`or`/`xor`/`shl`/`shr` on `r32`), `bswap r32/r64` (`0x0F 0xC8+rd`), and the 256-bit AVX2 lane instructions emitted by `literal_find_avx2` / `utf8_validate_simd`.
   - Every new decoded instruction MUST have a Lean encode/decode roundtrip checked against `X86_64EncodingDiff` and `llvm-mc 21.1.8` disassembly parity.
2. **Big-Endian & Linked Calls in `NobleNativeSym` / `NobleNativeRefine.validate`:**
   - Extend `NobleNativeSym` and `walk` with `loadBE`/`storeBE` matched against `mov` + `bswap` native sequences (unlocking `kv_slot_commit.nssa`, `wire_echo_be`, and protocol parsers).
   - Extend `noble-store-world-locations/v2` (or `v3`) and `Hints` with call-site callee contracts (`call_sw` target offset, callee region frame, ABI clobbers, concrete `peakStackFn`, and `CalleeResourceSound` step bound), enabling `validate` to symbolically step across verified `call_sw` sites without inlining callees.

### 2.2 Closed-Form Fuel Bounds, `literal_find` Correctness & Scalar Levenshtein
1. **Derived Closed-Form Fuel (`validateBound_run`):**
   - Replace `∃ N` in `validate_run` with a statically computed `fragmentBound` / `insnBound` derived from loop trip-count expressions in `SWBreakProg` and checked callee bounds (`A * S + B` `LinearInsnBound` in `ResourceUnit::InclusiveNativeInstructions`), proving exact termination within that bound under `NobleRegionMachine`.
2. **Closing Specific Benchmark Proof Gaps:**
   - **`literal_find` (`NobleLitFindSrc.lean` -> `NobleLitFindComplete.lean`):** Prove exact functional equivalence to the pure first-match specification (`firstMatchIndex needle haystack`) for all valid inputs (`1 <= nlen <= 64`, `len <= 65536`, plus refusal when out of bounds).
   - **`levenshtein_scalar.nssa` (`NobleScalarLevComplete.lean`):** Run `levenshtein_scalar.nssa` through `NobleNativeRefine.validate` and connect its source proof to `NobleByteLevenshtein.scalar_eq_min_edit`, closing the last unproved chart Levenshtein kernel.

### 2.3 76-Kernel Corpus Closure & Pinned Release Custody
1. **Unblocking the 4 Resource-Skipped Kernels:**
   - Factor `keccak_f1600`, `lms_verify`, `mcp_json_egress_gatekeeper`, and `http1_req_parse` into verified modular `call_sw` sub-kernels (or verify via `NobleNativeRefine` + `NLD1` binary Merkle-delta proofs) so each verification unit stays strictly within `nanoda_bin` 8 MiB stack and `< 30 s` replay budget without ever raising the 8 MiB limit.
2. **Resolving the 20 Rejections & 7 Uncompiled Kernels:**
   - Triage each of the 27 non-must-reject kernels into either: (a) compiler/emitter bug fixed in `noble-lower` (`store_world_regalloc.rs` / `store_world_superopt.rs`), (b) missing validator feature closed in §2.1, or (c) explicit must-reject negative control added to `verification/baseline-manifest.json` with a cause-specific `E_*` error code.
3. **Pinned Corpus Gate:**
   - Replace `unpinned-dev` diagnostic runs with a deterministic Lattice workflow (`workflows/noble-corpus-pcc.ncl`) producing pinned triple-kernel receipts (`lean4.35+nanoda-8MB+con-ron+leanchecker-paranoid`) across all valid corpus kernels.

### 2.4 End-to-End Annotation-Driven VCGen (`@pre`/`@post`/`@inv`)
- Wire `crates/noble-ssa-ast/src/vcgen_annotations.rs` and `noble-verify-core/src/vcgen_refine_pipeline.rs` directly into `NobleNssaVcGen` so bounded loops with `@inv` + decreasing measure annotations generate closed Lean VC obligations discharged automatically by `certify-native-refine`, clearly separating `static_preflight_only` (`noble check` / `noble-rust-to-nssa precheck`) from kernel-checked `spec_verified`.
