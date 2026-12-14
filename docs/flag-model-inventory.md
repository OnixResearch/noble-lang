# x86-64 Flag-Model Inventory & Stale-Flag Safety Audit (Pre-Step Check 1)

**Baseline commit:** `dce28382`  
**Audit scope:** Every x86-64 machine semantics module under `verification/gpu-lower/proofs/` (`X86_64*.lean`, `Noble*Machine.lean`, `NobleNativeSym.lean`, and all custom `Noble*ByteProof.lean` / `Noble*Sem.lean` step functions) and every retained verification/admission route in `crates/noble-pcc/`, `crates/noble-pcc-legacy/`, and `crates/noble-witness-check/`.

---

## Executive Summary

1. **Zero validator-backed routes admit stale-flag sequences.** All four retained validator-backed x86-64 models whose step semantics keep flags unchanged across arithmetic/mul/shift/inc/bswap16 (`X86_64RegAllocSem`, `X86_64RegAllocLinkedSem`, `X86_64CallLinkSem`, `X86_64StoreWorldSem`) are **proved equivalent to strict flag-clearing semantics** on every validator-accepted image in [`verification/gpu-lower/proofs/X86_64FlagSafety.lean`](../verification/gpu-lower/proofs/X86_64FlagSafety.lean).
2. **Concrete stale-flag negative controls fail closed** both in Lean (`X86_64FlagSafety.lean`) and on the real Rust verifier/CLI paths ([`crates/noble-pcc-legacy/tests/stale_flag_controls.rs`](../crates/noble-pcc-legacy/tests/stale_flag_controls.rs)).
3. **One subtle bug caught in `X86_64RegAllocLinkedSem`:** `.bswap16Reg r` encodes `0x66 [0x41] 0xc1 (0xc0 | r.low3) 0x08` (`rol r16, 8`), which modifies `CF`/`OF` on real x86-64 hardware (unlike `bswap r32/r64`, which preserves flags, and unlike `X86_64StoreWorldSem.bswap16Ax`, which encodes `0x86 0xe0` `xchg ah, al` and preserves flags). `X86_64FlagSafety.lean` explicitly classifies `.bswap16Reg` as flag-clobbering (`flagClobberingLinked (.bswap16Reg _) = true`) and proves `validateRALinked` never places it between a flag definition and consumer.
4. **Honest Option B raw-proof boundary:** Under `crates/noble-pcc` Option B (`certify_option_b_from_ssa` with `OptionBTheoremShape::StoreWorldLinked`, and the statement builder for `OptionBTheoremShape::RegAllocLinked`), any proof generated via `validateStoreWorldLinked_sound` / `validateRALinked_sound` is provably stale-flag-free. However, because `OptionBPinnedBaseClosure::compiled_in_store_world()` authorizes the transitive closure of `X86_64StoreWorldSem.ExecStoreWorldLinked` (which includes `StepStoreWorldNonCall`), an untrusted raw proof that *bypasses* `validateStoreWorldLinked` could construct a proof directly against `StepStoreWorldNonCall`'s stale-flag rules. No shipped artifact or test does this; replacing `StepStoreWorldNonCall`/`stepRANonCall` with the strict flag-clearing instruction layer in Step 1/2 closes this gap structurally.
5. **Standalone superopt & fixed-binary micro-models audited:** `X86_64RegAllocSuperoptSem` (keeps stale flags on `imul*`/`bswap16Reg` and uses inaccurate `flagsOfTest` on `alu*`/`shift*`/`incReg`), `X86_64CheckEnvSem` (`shr32`/`shl32` keep `cf` stale), `NobleNttAvx2SimdByteProof`, `NoblePoly1305FastByteProof`, `NobleParseFastByteProof`, `X86_64PccTcbSem`, `NobleBlockParamBvSem`, and `NobleJsonPortableSem` are all cataloged below with their exact flag rules and verified binary status.

---

## 1. Retained Admission & Verification Routes Map

| Route / Crate | Entry Point | Lean Semantics Module(s) | Validator / Admission Mechanism | Flag Safety Status |
|---|---|---|---|---|
| **`noble-pcc-legacy` Leaf RegAlloc** | `verify-store-world-regalloc-pcc` (leaf mode) | `X86_64RegAllocSem` (`PINNED_REGALLOC_SEMANTICS_BLAKE3`) | `validateRegAllocProg` | **Safe by proved invariant** (`X86_64FlagSafety.validateRegAllocProg_strict_flags_equiv`) |
| **`noble-pcc-legacy` Linked RegAlloc** | `verify-store-world-regalloc-pcc` (linked mode) | `X86_64RegAllocLinkedSem` (`PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3`) | `validateRALinked` | **Safe by proved invariant** (`X86_64FlagSafety.RegAllocLinked.validateRALinked_strict_flags_equiv`) |
| **`noble-pcc-legacy` Call-Link** | `verify-linked-pcc` (`pcc_linked_core.rs`) | `X86_64CallLinkSem` (`PINNED_CALL_LINK_SEMANTICS_BLAKE3`) | `validateScalarCallProg`, `validateLinkedBinary` | **Safe by proved invariant** (`X86_64FlagSafety.CallLinkAndStoreWorld.validateScalarCallProg_strict_flags_equiv`, `validateLinkedBinary_strict_flags_equiv`) |
| **`noble-pcc-legacy` StoreWorld** | `verify-store-world-pcc` (`pcc_store_world.rs`) | `X86_64StoreWorldSem` (`PINNED_STORE_WORLD_SEMANTICS_BLAKE3`) | `validateStoreWorldProg`, `validateStoreWorldLinked` | **Safe by proved invariant** (`X86_64FlagSafety.CallLinkAndStoreWorld.validateStoreWorldProg_strict_flags_equiv`, `validateStoreWorldLinked_strict_flags_equiv`) |
| **`noble-pcc` Option B (`StoreWorldLinked`)** | `certify_option_b_from_ssa`, `noble-witness-check verify-option-b-export` | `X86_64StoreWorldSem` (`compiled_in_store_world`) | Exact AST match on `ExecStoreWorldLinked` + pinned base closure | **Safe on all `validateStoreWorldLinked`-proved images**; raw-proof bypass of validator flagged for Step 1/2 shared instruction layer |
| **`noble-pcc` Option B (`RegAllocLinked`)** | `option_b_stmt_builder.rs` (`OptionBTheoremShape::RegAllocLinked`) | `X86_64RegAllocLinkedSem` | Exact AST match on `ExecRALinked` (no compiled-in base closure yet) | **Safe on all `validateRALinked`-proved images**; raw-proof bypass flagged for Step 1/2 |
| **`noble-pcc-legacy` Scalar / Mem / Leaf BTV** | `verify-elf`, `verify-mem-pcc`, `verify-leaf-pcc`, `pcc_elf_btv.rs` | `X86_64Sem`, `X86_64MemSem`, `X86_64Avx2Sem`, `X86_64Fnv1aSem`, `X86_64MemEqSem`, `X86_64CksumSem`, `X86_64RespIndexSem`, `X86_64VirtioDmaSem`, `X86_64VirtioTxSem` | Intel SDM `Option Bool` poison flags (fail closed on undefined flag read) | **Safe by model** |
| **`noble-pcc-legacy` Offline Linkset CPU Probe** | `linkset_offline.rs` | `X86_64CheckEnvSem` | Fixed `maskProg` / `envProg` binary proofs | **Safe on fixed binary** (every `jb`/`je`/`jne` immediately follows `cmp`/`test`; model keeps stale `cf` on `shr32`/`shl32`) |
| **`noble-pcc-legacy` Custody Superopt Pin** | `release/custody.rs` (`PINNED_X86_64_REGALLOC_SUPEROPT_SEM_LEAN_BLAKE3`) | `X86_64RegAllocSuperoptSem` | Fixed AVX2/superopt kernel byte proofs (`validateSuperoptSeq`) | **Not a general SSA admission route**; model keeps stale flags on `imul*`/`bswap16Reg` and approximates ALU/shift/inc flags via `flagsOfTest` (quarantined to Step 1/2 replacement) |
| **Native Superopt / Regalloc Myers & Blocks** | `NobleRegionMachine`, `NobleNativeMachine`, `NobleBlocksMachine`, `NobleNativeSym` | `X86_64ScalarSuperoptSem` (decoder only) + `Noble*Machine` | `flags : Option X86Flags`, `arith` sets `flags := none`, `setccAl`/`jccRel32` require `flags.isSome` | **Safe by model** (strict flag-clearing already built in!) |
| **`noble-pcc` Option B (`NobleBaseDefs`)** | `compiled_in_noble_base_defs()` (`NobleReflectiveParseByteProof`, `Aarch64Blake3ByteProof`) | `NobleBaseDefs`, `NobleReflectiveExecCertSem`, `Aarch64PureSem` | No x86 RFLAGS state (`NobleReflectiveExecCertSem` has no flags register) | **Safe by model** |

---

## 2. Complete Per-File Inventory of x86-64 Semantics Models

### Group A — Retained Validator-Backed Models That Keep Stale Flags (Proved Safe in `X86_64FlagSafety.lean`)

| File / Step Function | Flag Rule on Arithmetic / Mul / Shift / Inc / Dec / Other | Flag Consumers | Retained Routes | Status |
|---|---|---|---|---|
| `X86_64RegAllocSem.lean` (`stepInst`) | **Keeps stale `st.flags`** on `aluRR` (`add`/`sub`/`band`/`bor`/`bxor`), `aluRI8`, `aluRI32`, `imulRR`, `shiftCl` (`shl`/`shr`), `shiftImm8`, `incReg`. (`xorSelf32` sets `flagsOfTest 0#64`; `cmpRR`/`cmpRI8`/`cmpRI32`/`testSelf` set `flags`.) | `setccAl`, `jccRel32` | `noble-pcc-legacy` leaf regalloc (`validateRegAllocProg`), `X86_64RegAllocLinkedSem` (base types) | **Proved safe by invariant** (`validateRegAllocProg_flagSafeCfg`, `validateRegAllocProg_strict_flags_equiv`). Every `setccAl`/`jccRel32` immediately follows `cmp*`/`testSelf`. |
| `X86_64RegAllocLinkedSem.lean` (`stepRANonCall`, `stepRALinkedDet`) | **Keeps stale `st.flags`** on `.base` `aluRR`, `aluRI8` (incl. `sub/add rsp`), `aluRI32` (incl. `sub/add rsp`), `imulRR`, `shiftCl`, `shiftImm8`, `incReg`, AND **`.bswap16Reg`** (`0x66 [0x41] 0xc1 0xc0+r 0x08` = `rol r16, 8`, which modifies CF/OF on x86-64!). `.callRel32` already havocs `flags := havoc.flags st.callCount`. | `.base (.setccAl _)`, `.base (.jccRel32 _ _)` | `noble-pcc-legacy` linked regalloc (`validateRALinked`), `NobleComposedNvmeAuthE2E`, `NobleRegAllocTraceSem`, `NobleCtLeakageByteSem`, `NobleFullParserExecution`, `NobleProtocolExecution`, `NobleBoundedBreakSem`, `NobleCryptoRegAllocByteProof`, `NobleNttFastRegAllocByteProof`, `option_b_stmt_builder.rs` (`RegAllocLinked`) | **Proved safe by invariant on all `validateRALinked`-accepted images** (`validateRALinked_flagSafeCfg`, `validateRALinked_strict_flags_equiv`). Raw Option B bypass flagged for Step 1/2. |
| `X86_64CallLinkSem.lean` (`StepCallLink`) | **Keeps stale `st.flags`** on `subRspImm32`, `addRspImm32`, `addRaxRcx`, `subRaxRcx`, `imulRaxRcx`, `andRaxRcx`, `orRaxRcx`, `xorRaxRcx`, `shlRaxCl`, `shrRaxCl`, `xorEaxEax`, `incRax`. (`callRel32` havocs flags; `cmpRaxRcx`/`testRaxRax` set flags.) | `seteAl`, `setneAl`, `setbAl`, `setbeAl`, `setlAl`, `setleAl`, `jeRel32`, `jaeRel32` | `noble-pcc-legacy` call-link (`validateScalarCallProg`, `validateLinkedBinary`) | **Proved safe by invariant** (`validateScalarCallProg_strict_flags_equiv`, `validateLinkedBinary_strict_flags_equiv`). |
| `X86_64StoreWorldSem.lean` (`StepStoreWorldNonCall`, `StepStoreWorld`, `StepStoreWorldLinked`) | **Keeps stale `st.flags`** on `subRspImm32`, `addRspImm32`, `addRaxRcx`, `subRaxRcx`, `imulRaxRcx`, `andRaxRcx`, `orRaxRcx`, `xorRaxRcx`, `shlRaxCl`, `shrRaxCl`, `xorEaxEax`, `incRax`. (`bswap16Ax` is `0x86 0xe0` `xchg ah, al`, which preserves flags on hardware; `bswap32Eax`/`bswap64Rax` preserve flags; `callRel32` havocs flags.) Also mirrored by `NobleAuthorityInterfaceSem.stepSWNonCallDet` and `NobleSmpTsoSpscE2E.stepMachineStoreEvents`. | `seteAl`..`setleAl`, `jeRel32`, `jaeRel32` | `noble-pcc-legacy` StoreWorld (`validateStoreWorldProg`, `validateStoreWorldLinked`), `noble-pcc` Option B (`StoreWorldLinked`), `noble-witness-check`, `NobleOsInvariantsSem`, `NobleComposedNvmeAuthE2E`, `NobleCnsa2ChannelE2E` | **Proved safe by invariant on all `validateStoreWorldProg` / `validateStoreWorldLinked`-accepted images** (`validateStoreWorldProg_strict_flags_equiv`, `validateStoreWorldLinked_strict_flags_equiv`). Raw Option B bypass flagged for Step 1/2. |

---

### Group B — Models That Model Flags Accurately or Fail Closed on Clobbered Flags (Safe by Model)

| File / Step Function | Flag Representation & Rule on Arithmetic / Mul / Shift / Inc / Dec | Routes | Status |
|---|---|---|---|
| `X86_64Sem.lean` (`execInstr`) | `Flags` with `Option Bool` poison bits. Exact `aluEval` (`add`/`sub`/`and`/`or`/`xor`/`cmp`), `logicFlags` (`test`), `imul2`/`imul3` (`zf:=none, sf:=none, of:=some ov, cf:=some ov`), `neg` (`subFlags`), `not` (preserves flags per Intel SDM), `inc`/`dec` (exact `addFlags`/`subFlags` preserving `cf`), `execShift64/32/16` (exact SDM count=0/1/>1 poison rules). Fail closed on `none` read. | `noble-pcc-legacy` (`pcc_elf_btv.rs`) | **Safe by model** |
| `X86_64MemSem.lean` (`execMemInstr`) | Same Intel SDM `Option Bool` poison `Flags` as `X86_64Sem`, including `sub/add rsp, imm`, `xor/sub` self-zeroing, `imul`, `neg`, `inc`/`dec`, `execShift64/32/16`. Fail closed on `none` read. | `noble-pcc-legacy` (`pcc_mem_core.rs`, `pcc_mem.rs`), base for `Avx2`/`Fnv1a`/`MemEq`/`Cksum`/`RespIndex`/`VirtioDma` | **Safe by model** |
| `X86_64Avx2Sem.lean` (`execAvx2Instr`) | `Option Bool` poison `Flags`. Exact `logicFlags32/64`, `addFlags64`, `subFlags64`, `subFlags8`, `incFlags64`/`decFlags64` (preserving `cf`), `shr64RCl`/`shl64RCl` (`cnt=0` preserves, `cnt>0` sets `zf`/`sf` and poisons `of:=none, cf:=none`), `popcnt32/64` (exact SDM flags), `not32/64` (preserves), VEX/AVX2 ops (preserve). | `noble-pcc-legacy` (`pcc_leaf_core.rs`, `pcc_elf_btv.rs`) | **Safe by model** |
| `X86_64Fnv1aSem.lean` (`execFnv1aInstr`) | `X86_64MemSem.Flags` (`Option Bool`). Exact `logicFlags` (`test`/`xor`), `imul64RR` (`zf:=none, sf:=none, of/cf:=some ov`), `inc64R` (exact preserving `cf`), `cmp64RR` (`subFlags`). | `noble-pcc-legacy` (`pcc_leaf_core.rs`, `X86_64CallLinkSem` builtin callee) | **Safe by model** |
| `X86_64MemEqSem.lean` (`execMemEqInstr`) | `Avx2State.flags` (`Option Bool`). Exact `logicFlags32/64`, `addFlags64`, `subFlags64`, `shr64CL` (poisons all 4 flags `{none,none,none,none}`), EVEX/kmov (preserve). | `noble-pcc-legacy` (`pcc_leaf_core.rs`, `X86_64CallLinkSem` builtin callee) | **Safe by model** |
| `X86_64CksumSem.lean` (`execCksumInstr`) | `X86_64MemSem.Flags` (`Option Bool`). Exact `cksumFlagsLogic32/64`, `cksumFlagsAdd32/64` (`adc` faults on `cf = none`), `cksumFlagsCmp64`, `cksumFlagsShift32/64` (`of:=none, cf:=none`). | `noble-pcc-legacy` (`pcc_leaf_core.rs`, `X86_64CallLinkSem` builtin callee) | **Safe by model** |
| `X86_64RespIndexSem.lean` (`execRespIndexInstr`) | `Avx2State.flags` (`Option Bool`). Exact `logicFlags32/64`, `addFlags64`, `subFlags64`, `incFlags64`, `tzcnt64` (`sf:=none, of:=none`), `blsr64`, `shrx64` (BMI2 `SHRX` genuinely preserves all flags on hardware), EVEX/kmov (preserve). | `noble-pcc-legacy` (`pcc_leaf_core.rs`, `X86_64CallLinkSem` builtin callee) | **Safe by model** |
| `X86_64VirtioDmaSem.lean` (`execVirtioDmaInstr`) & `X86_64VirtioTxSem.lean` | `X86_64MemSem.Flags` (`Option Bool`). Exact `logicFlags` (`xor32`/`and32`/`test32`), `inc32R` (exact preserving `cf`), `cmp32`/`cmp64` (`subFlags`). | `noble-pcc-legacy` (`pcc_leaf_core.rs`, `virtio_dma_3tier_ownership.rs`) | **Safe by model** |
| `NobleRegionMachine.lean`, `NobleNativeMachine.lean`, `NobleBlocksMachine.lean` (`step` / `regOp`) | `flags : Option X86Flags` initialized to `none`. `arith` clears `flags := none` on ALL `xorSelf32`, `aluRR`, `aluRI8`, `aluRI32`, `imulRR`, `imul`, `shiftCl`, `shiftImm8`, `incReg`. `cmp*`/`testSelf`/`cmpSlot` set `flags := some (...)`. `setccAl`/`jccRel32` fail closed (`requireB ... s.flags.isSome`). `mov*`/`lea`/`load`/`store`/`push`/`pop`/`movzx` preserve `flags`. | Native Myers / Blocks / Levenshtein proofs (`NobleNativeSym`, `NobleNativeRefine`) | **Safe by model** (strict flag-clearing model!) |
| `NobleNativeSym.lean` (`symStep` / `symReg`) | `flags : Option F`. `St.arith` clears `flags := none` on all arithmetic/mul/shift/inc/xorSelf32; `setccAl` and `jccRel32` return `.fail (.flags here)` when `S.flags = none`. | Native symbolic execution (`NobleNativeRefine`) | **Safe by model** |
| `NobleBlake3FastByteProof.lean` (`stepBlake3`) | `sub32RI8` sets exact `flagsOfSub32`, `cmpRI8` sets exact `flagsOfSub`; all remaining ops are `movImm`, VEX SIMD (`v*`), `jcc`, `ret`. | `noble-pcc` test (`blake3_fast_byte_proof.rs`) | **Safe by model** |
| `NobleChaCha20SimdByteProof.lean` (`stepSimd`) | Exact `flagsOfXor32`, `flagsOfAdd64`, `flagsOfSub`, `flagsOfSub32`, `flagsOfShl64`, `flagsOfTest` on every scalar ALU/shift op; `lea`/moves/VEX SIMD preserve flags. | `noble-pcc` test (`chacha20_simd_byte_proof.rs`) | **Safe by model** |
| `X86_64ScalarSuperoptSem.lean` | Byte decoder & fragment layout validator only (no step semantics; executed under `NobleRegionMachine` / `NobleNativeMachine` / `NobleBlocksMachine`). | Native Myers / Blocks / Levenshtein proofs | **Safe (decoder only)** |
| `X86_64LoopInv.lean`, `X86_64ContractSwapSem.lean` | Reuse `X86_64MemSem` / `X86_64Avx2Sem` step semantics directly. | Base lemmas for `Avx2`/`Fnv1a`/`MemEq`/`Cksum`/`RespIndex` | **Safe by model** |
| `X86_64HardeningSem.lean`, `X86_64PageTableTsoSem.lean`, `X86_64StoreWorldSafeDiag.lean`, `NobleReflectiveExecCertSem.lean` | No x86 RFLAGS state (`X86_64HardeningSem` models PKU/CT/CFG/SLH abstract machines; `X86_64PageTableTsoSem` models TSO store buffers; `X86_64StoreWorldSafeDiag` is a pure diagnostic printer; `NobleReflectiveExecCertSem` has no flags register). | Diagnostic / hardening / reflective cert tests | **Safe (no flags state)** |

---

### Group C — Standalone / Fixed-Binary Models With Stale or Approximate Flag Rules (Not General Admission Routes; Audited)

| File / Step Function | Stale / Approximate Flag Behavior | Usage / Route | Concrete Binary Audit & Disposition |
|---|---|---|---|
| `X86_64RegAllocSuperoptSem.lean` (`stepBaseInst`, `stepSuperoptInst`) | **Keeps stale `st.flags`** on `imulRR`, `imulRRI8`, `imulRRI32`, and `.linked (.bswap16Reg _)`. Also sets **`flags := flagsOfTest res`** (incorrect `cf := false, of_ := false`) on `aluRR`, `aluRI8`, `aluRI32`, `shiftCl`, `shiftImm8`, `shiftOne`, `incReg`. | Pinned in `noble-pcc-legacy/src/release/custody.rs` (`PINNED_X86_64_REGALLOC_SUPEROPT_SEM_LEAN_BLAKE3`); imported by `NobleSha3KeccakFastByteProof` (`stepFastKeccakInst`) and AVX2 kernel byte proofs. **Not a general SSA admission route.** | Every `jccRel32` in `NobleSha3KeccakFastByteProof` is immediately preceded by `cmpRI8`/`cmpRI32`/`testSelf`; `avx2Xor32`/`avx2Add32x8` kernels have zero branches. **Quarantined from general flag-dependent admission**; supersede with shared strict instruction layer in Step 1/2. |
| `X86_64CheckEnvSem.lean` (`stepInst`) | `shr32EcxImm8` and `shl32EcxImm8` update `zf` but **keep `cf` stale**. | `crates/noble-pcc-legacy/src/linkset_offline.rs` (fixed `check_cpu_env` probe) | Audited fixed programs `maskProg`/`envProg`: every `jbRel8`/`jeRel8`/`jneRel8` immediately follows `cmp32R8Imm32`, `cmp32EcxImm32`, `cmp64RaxRdi`, or `test32R9Imm32` (never consumes `cf` after `shr`/`shl`). |
| `NobleNttAvx2SimdByteProof.lean` (`stepInst`) | **Keeps stale `st.flags`** on `addRR64`, `addRI8`, `subRR64`, `subRI8`, `andRI8`, `andRI32`, `orRR64`, `shlRI8`, `shrRI8`, `imulRR64`, `imulRRI8`, `imulRRI32`. | `crates/noble-pcc/tests/ntt_avx2_simd_byte_proof.rs` (fixed ML-KEM-1024 / ML-DSA-87 NTT binaries) | Audited fixed binaries: every `jccRel8`, `jccRel32`, and `cmovae64` is immediately preceded by `cmpRI8` or `cmpRI32`. |
| `NoblePoly1305FastByteProof.lean` (`stepPolyFast`) | **Keeps stale `st.flags`** on `imulRR64`, keeps `zf`/`sf` stale on `mul64`, and uses `flagsOfTest` on `shrRI8`. (`add*`/`adc*`/`sub*`/`and*`/`or*`/`xor*` update flags accurately.) | `crates/noble-pcc/tests/poly1305_fast_byte_proof.rs` (fixed Poly1305 MAC binary) | Audited fixed binary (`dec_0x000..0x1b5`): every `jccRel8`/`jccRel32` immediately follows `cmpRI8`/`cmpRI32`/`cmpRR64`/`testRR64`; every `adc*` immediately follows `add*`/`adc*`. |
| `NobleParseFastByteProof.lean` (`stepInsn`) | **Keeps stale `zf`/`cf`** on `addRegImm64`. (`cmp*`/`testEaxEax`/`sub*`/`xorZero32` update `zf`/`cf`.) | Fixed UTF-8 fast validator byte proof (not in `noble-pcc` admission) | Audited fixed binary: `addRegImm64` is followed by unconditional `jmp` back to loop header (`cmpRegReg64`); every `jcc` immediately follows `cmp*`/`test`/`sub`. |
| `X86_64PccTcbSem.lean` (`execInstr`) | **Keeps stale `st.flags`** on `add64RR`, `add64RI8`, `imul64RRI8`, `shr64RI8`, `add32SibLoad`, `add32RR`, `ror32RI8`. (`inc64R`/`dec64R` update `zf` preserving `cf`.) | Standalone research proof (zero references in `crates/noble-pcc*` or `crates/noble-witness-check`) | Not an admission route. |
| `NobleBlockParamBvSem.lean` (`stepInst`) | **Keeps stale `zf`** on `idivRcx`, `shrRaxCl`, `sarRaxCl`, `shlRaxCl`, `addRaxRcx`, `subRaxRcx`, `imulRaxRcx`, `andRaxRcx`, `orRaxRcx`, `xorRaxRcx`. | Standalone micro-proof (zero references in `crates/noble-pcc*`) | Not an admission route. |
| `NobleJsonPortableSem.lean` (`stepX86`) | **Keeps stale `zf`/`cf`** on `addImm8`, `imulRaxImm8`, `addRaxRdx`, `negRax`, `shlImm8`, `shrImm8`, `orRaxRcx`. | Standalone micro-proof (zero references in `crates/noble-pcc*`) | Not an admission route. |

---

## 3. Formal Theorems & Negative Controls

### Lean Proofs (`verification/gpu-lower/proofs/X86_64FlagSafety.lean`, 34 exported theorems)
- **RegAlloc (`X86_64RegAllocSem`, namespace `X86_64FlagSafety`):**
  - `ra_flag_class_partition` — disjoint partition of `X86Inst` into `{clobbering, defining, consuming, preserving}`.
  - `execX86_equiv_strictFlags_of_cfg` — general lockstep simulation theorem allowing arbitrary flag-preserving instructions (e.g. `mov`) between `flagDefining` and `flagConsuming`.
  - `validateRegAllocProg_flagSafeCfg` — every `validateRegAllocProg`-accepted image satisfies `FlagSafeCfgRA`.
  - `validateRegAllocProg_strict_flags_equiv` — exact step-by-step equivalence between `execX86` (from arbitrary `fl0`) and `execX86StrictFlags` (from `flags := none`) for all `fuel`.
- **RegAlloc Linked (`X86_64RegAllocLinkedSem`, namespace `X86_64FlagSafety.RegAllocLinked`):**
  - `linked_flag_class_partition` — disjoint partition of `LinkedX86Inst` (with `.bswap16Reg` = `rol r16, 8` and `.callRel32` explicitly classified as flag-clobbering).
  - `execRALinkedStrictFlags_to_exec`, `execRALinked_to_strictFlags_of_cfg` — general lockstep simulation theorems for relational linked execution (`ExecRALinked` <-> `ExecRALinkedStrictFlags`) allowing arbitrary intervening flag-preserving instructions.
  - `validateRALinked_flagSafeCfg` & `validateRALinked_strict_flags_equiv` — exact equivalence on every `validateRALinked`-accepted image.
- **CallLink & StoreWorld (`X86_64CallLinkSem` & `X86_64StoreWorldSem`, namespace `X86_64FlagSafety.CallLinkAndStoreWorld`):**
  - `cl_flag_class_partition`, `sw_flag_class_partition`
  - `execCallLinkStrictFlags_to_exec`, `execStoreWorldStrictFlags_to_exec`, `execStoreWorldLinkedStrictFlags_to_exec`
  - `execCallLink_to_strictFlags_of_cfg`, `stepSWNonCall_info`, `execStoreWorld_to_strictFlags_of_cfg`, `execStoreWorldLinked_to_strictFlags_of_cfg`
  - `validateStoreWorldProg_flagSafeCfg`, `validateStoreWorldLinked_flagSafeCfg`
  - `validateStoreWorldProg_strict_flags_equiv`, `validateStoreWorldLinked_strict_flags_equiv`
  - `validateScalarCallProg_strict_flags_equiv`, `validateLinkedBinary_strict_flags_equiv`
- **Lean Negative & Positive Controls (namespace `X86_64FlagSafety.Controls`):**
  - `neg_ctrl_ra_strict_rejects_cmp_add_jcc`, `neg_ctrl_ra_strict_rejects_cmp_add_setcc`
  - `neg_ctrl_linked_strict_rejects_cmp_add_jcc`, `neg_ctrl_linked_strict_rejects_cmp_bswap16_jcc`
  - `neg_ctrl_sw_strict_rejects_cmp_add_sete`
  - `neg_ctrl_validateRegAllocProg_rejects_stale_flag`, `neg_ctrl_validateRALinked_rejects_stale_flag`
  - `neg_ctrl_validateScalarCallProg_rejects_stale_flag`, `neg_ctrl_validateStoreWorldLinked_rejects_stale_flag`
  - `pos_ctrl_ra_strict_allows_nonadjacent_mov_between_cmp_jcc`

### Triple-Kernel Verification Evidence (`X86_64FlagSafety.lean`)
- **Lean 4.35.0:** Compiled with 0 errors, 0 warnings; `#print axioms` on all 34 exported theorems strictly `⊆ [propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
- **`nanoda_bin` (strict 8 MiB stack `ulimit -s 8192`, `stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`):** `Checked 4768 declarations with no errors`.
- **`con-ron --verified --jobs=1`:** `con-ron: accepted 4082 declarations (--verified)`.
- **`leanchecker-paranoid --fresh --verbose X86_64FlagSafety`:** `replaying X86_64FlagSafety with --fresh` (exit 0).

### Rust Real-Route Negative Controls (`crates/noble-pcc-legacy/tests/stale_flag_controls.rs`)
- Invokes the real Rust + Lean 4.35 PCC verifier paths on loader-valid `ET_DYN` ELF64 `.so` binaries for all 4 retained flag-keeping routes (each with a passing untampered positive baseline to prove non-vacuity):
  1. `regalloc_leaf_stale_flag_controls` (`run_verify_store_world_regalloc_pcc`, `X86_64RegAllocSem.validateRegAllocProg`): rejects inserted `cmp; add; sete`, inserted `test; add; je`, and same-length `add; je` inside Lean 4.35 (`E_PCC_REGALLOC_BYTES_MISMATCH`).
  2. `regalloc_linked_stale_flag_controls` (`run_verify_store_world_regalloc_pcc`, `X86_64RegAllocLinkedSem.validateRALinked`): rejects same-length `cmp; add; sete`, same-length `add; je`, and same-length `cmp; bswap16Reg (rol ax, 8); sete` inside Lean 4.35 (`E_PCC_REGALLOC_BYTES_MISMATCH`), plus inserted `cmp; add; sete` (`E_PCC_REGALLOC_TRAILING_BYTES`).
  3. `store_world_linked_stale_flag_controls` (`run_verify_store_world_pcc`, `X86_64StoreWorldSem.validateStoreWorldLinked`): rejects inserted `cmp; add; sete`, inserted `test; add; je`, and same-length `add; je` inside Lean 4.35 (`E_PCC_SW_BYTES_MISMATCH`).
  4. `call_link_stale_flag_controls` (`run_verify_linked_pcc`, `X86_64CallLinkSem.validateLinkedBinary`): rejects inserted `cmp; add; sete`, inserted `test; add; je`, and same-length `add; je` inside Lean 4.35 (`E_PCC_LINKED_VERIFICATION_FAILED`).

---

Upstream Friction: none
