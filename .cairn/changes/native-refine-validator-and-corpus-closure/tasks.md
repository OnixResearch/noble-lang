## Phase 1: 64/64 Superopt Decoder, `loadBE`/`storeBE` & `call_sw`

- [x] [parallel] Extend the Lean x86-64 decoder and `NobleRegionMachine` with `imul imm32`, `rol`, 32-bit ALU, AVX2 lane ops, and `bswap` so `64/64` superopt-lowered kernels decode completely; verify encode/decode parity against `X86_64EncodingDiff` and `llvm-mc 21.1.8`. r[NATVAL-DEC-01]
- [x] [parallel] Extend `NobleNativeSym`, `NobleNativeRefine.validate`, and `locations/v2` with big-endian `loadBE`/`storeBE` (verified on `kv_slot_commit.nssa`) and linked `call_sw` callee contracts (verified on `kv_batch_apply.nssa` -> `kv_slot_commit.nssa`). r[NATVAL-DEC-01]

## Phase 2: Closed-Form Fuel, `literal_find` Spec & Scalar Levenshtein

- [x] [serial] Upgrade `NobleNativeRefine.validate_run` to derive closed-form `ResourceUnit::InclusiveNativeInstructions` bounds (`validateBound_run`) eliminating existential `∃ N` fuel on regalloc/superopt Myers and `literal_find`. r[NATVAL-FUEL-01]
- [x] [parallel] Prove exact first-match behavioral correctness (`firstMatchIndex`) in `NobleLitFindSrc.lean` and `NobleLitFindComplete.lean` (replacing safety-only `find_run`). r[NATVAL-FUEL-01]
- [x] [parallel] Prove native refinement and minimum edit-cost equivalence for `kernels/search/levenshtein_scalar.nssa` (`NobleScalarLevComplete.lean`) and bind it in `workflows/noble-regmyers-native.ncl`. r[NATVAL-FUEL-01]

## Phase 3: 76-Kernel Corpus Closure & VCGen Automation

- [ ] [serial] Unblock the 4 resource-skipped kernels (`keccak_f1600`, `lms_verify`, `mcp_json_egress_gatekeeper`, `http1_req_parse`) under strict 8 MiB `nanoda_bin` stack via modular `call_sw` + `NobleNativeRefine`/`NLD1`, and resolve all remaining `20` rejections and `7` uncompiled kernels (excluding the explicit must-reject negative controls). r[NATVAL-CORPUS-01]
- [ ] [serial] Wire `@pre`/`@post`/`@inv` annotations end-to-end through `NobleNssaVcGen` and `noble-witness-check certify-native-refine` so bounded-loop source VCs discharge automatically without hand-written per-kernel Lean proofs. r[NATVAL-VCGEN-01]
- [ ] [serial] Replace `unpinned-dev` corpus coverage with a pinned triple-kernel Lattice workflow (`workflows/noble-corpus-pcc.ncl`), passing `nix flake check --offline -L`, `cargo xtask check-tcb-hygiene`, and `baseline-manifest --check`. r[NATVAL-CORPUS-01] r[NATVAL-VCGEN-01]
