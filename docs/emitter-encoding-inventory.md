# Noble x86-64 / AVX2 / AVX-512 Emitter Encoding Inventory (Step 7A Full Migration)

This document inventories every x86-64, AVX2, AVX-512BW, BMI1, and BMI2 machine-code encoding form emitted across **all 6 migrated lowering emitters** in `crates/noble-lower/src/`:

1. `crates/noble-lower/src/store_world_regalloc.rs` (`regalloc_leaf` / `regalloc_linked`, Step 2 pilot)
2. `crates/noble-lower/src/store_world_superopt.rs` (`superopt`, Step 7A)
3. `crates/noble-lower/src/store_world_emit.rs` (`baseline`, Step 7A)
4. `crates/noble-lower/src/nssa_call_emit.rs` (`call_emission`, Step 7A)
5. `crates/noble-lower/src/avx2_emit.rs` (`avx2` nibble LUT / RESP index, Step 7A)
6. `crates/noble-lower/src/literal_find_avx2.rs` (`avx2` `literal_find`, Step 7A)

---

## 1. End-to-End Migration Summary (All 6 Emitters -> `x86_typed.rs`)

| Route | File | Before Migration (Raw Calls / Hex Arrays / Templates) | After Step 7A | Typed Instruction Enum | Branch / Layout Policy |
|---|---|---|---|---|---|
| `regalloc_leaf`, `regalloc_linked` | `crates/noble-lower/src/store_world_regalloc.rs` | 139 calls (39 fns) + 14 `patch_rel32` | **0** | `RegAllocInst` (47 variants) | `AsmProgram` (`FixedRel32` / `RelaxShort` + `CallSiteId`) |
| `superopt` | `crates/noble-lower/src/store_world_superopt.rs` | 110 calls / 9 hex arrays | **0** | `SuperoptTypedInst` (28 variants; wraps `RegAllocInst` + 27 extensions) | `TypedAsmProgram<SuperoptTypedInst>` (`RelaxShort` + SIMD range `LabelId`s) |
| `baseline` | `crates/noble-lower/src/store_world_emit.rs` | 57 calls / 37 hex arrays + `patch_rel32` | **0** | `StoreWorldTypedInst` (4 variants; wraps `RegAllocInst` + 3 extensions) | `TypedAsmProgram<StoreWorldTypedInst>` (`FixedRel32` + `CallSiteId`) |
| `call_emission` | `crates/noble-lower/src/nssa_call_emit.rs` | 50 calls / 21 hex arrays + `patch_rel32` | **0** | `StoreWorldTypedInst` | `TypedAsmProgram<StoreWorldTypedInst>` (`FixedRel32` + `CallSiteId`) |
| `avx2` (nibble LUT / RESP) | `crates/noble-lower/src/avx2_emit.rs` | 13 calls / 3 static templates (`AVX2_TEMPLATE_BASE`, `AVX512_SEG0..4`, `RESP_INDEX_AVX512_TEMPLATE_BASE`) | **0** | `Avx2TypedInst` (34 variants; wraps `SuperoptTypedInst` + 33 extensions) | `TypedAsmProgram<Avx2TypedInst>` (`RelaxShort`) |
| `avx2` (`literal_find`) | `crates/noble-lower/src/literal_find_avx2.rs` | 0 calls / 1 static template (`LITERAL_FIND_AVX2_TEXT`) | **0** | `Avx2TypedInst` | `TypedAsmProgram<Avx2TypedInst>` (`RelaxShort`) |
| **Total (All 6 Emitters)** | **6 files** | **369 raw calls + 67 inline hex arrays + 4 static templates + 16+ `patch_rel32` sites** | **0** | **110 distinct concrete instruction forms, 0 `Raw` constructors** | Layout finalized before any byte is hashed |

### Hard Verification Gates (Step 7A)
- **Zero `Raw(Vec<u8>)` constructors:** None of `RegAllocInst`, `StoreWorldTypedInst`, `SuperoptTypedInst`, or `Avx2TypedInst` defines a raw-byte escape hatch.
- **Zero `#[allow(...)]` attributes:** Eliminated all 4 legacy `#[allow(clippy::too_many_arguments)]` attributes in `avx2_emit.rs` and `nssa_call_emit.rs` (via `ElfPhdrSpec` / `ElfShdrSpec`), cleaned up both pre-existing clippy lints in `store_world_superopt.rs`, and enforced zero `#[allow(...)]` across all 6 emitter files + `x86_typed.rs`.
- **100% Byte-Identity Gate (`baseline-manifest --check`):** **326 / 326 outcomes across all 6 routes (`regalloc_leaf`, `regalloc_linked`, `superopt`, `baseline`, `call_emission`, `avx2`) + all 6 `must_reject` rules remain 100% byte-identical** to `verification/baseline-manifest.json`.
- **Live Lean 4.35 Differential Parity (`NOBLE_REQUIRE_LEAN_DIFF=1`):** **8,383 / 8,383** byte-identical encodings and **8,383 / 8,383** independent Lean prefix-decoder roundtrips (`6,457 / 6,457` on the `RegAllocInst` corpus via `X86_64EncodingDiff.lean` + `1,926 / 1,926` on the `SuperoptTypedInst` + AVX2 VEX-256 corpus via `X86_64RegAllocSuperoptSem`), plus full golden-byte and fail-closed refusal coverage across `StoreWorldTypedInst`, `SuperoptTypedInst`, and `Avx2TypedInst`.
- **Live AMD Zen 5 `PROT_NONE` Silicon Checks (`cargo test --offline -p noble-lower --lib`):** **138 / 138** tests pass, including `>= 28,000` live guarded hardware calls (`6,000` in `store_world_superopt`, `12,000+` in `store_world_regalloc`, `10,000` in `package_so`, plus live guarded `literal_find_avx2` silicon + negative controls) with `0` mismatches, `0` SIGSEGV, and `0` callee-saved clobbers.

> **Important Encoding-Policy Distinctions Preserved Across All 6 Routes:**
> 1. **`ShiftOne` vs `ShiftImm8`:** `OptimizedLeaf` (`store_world_regalloc.rs`) and `superopt` (`store_world_superopt.rs`) emit 3-byte `REX.W D1 /4|/5` (`RegAllocInst::ShiftOne`) for shift-by-1 and 4-byte `REX.W C1 /4|/5 imm8` (`RegAllocInst::ShiftImm8`) for `2..=63`.
> 2. **Forced-REX vs Compact vs `REX.W` Sub-64-Bit Loads/Stores:**
>    - `CanonicalLinkedPcc` (`regalloc_linked`) uses `LoadMemIdxSubForcedRex` / `StoreMemIdxSubForcedRex` (mandatory `0x40..=0x47` REX).
>    - `OptimizedLeaf` (`regalloc_leaf`) uses `LoadMemIdxSubCompact` / `StoreMemIdxSubCompact` (optional REX; forces `0x40` for `u8` stores from `spl/bpl/sil/dil`).
>    - `baseline` (`store_world_emit.rs`) uses `StoreWorldTypedInst::LoadMemIdxSubRexW` (`48 0F B6/B7 SIB`) for `u8`/`u16` loads, `StoreWorldTypedInst::MovzxAl64` (`48 0F B6 C0`) for `setcc` zero-extension, and `StoreWorldTypedInst::XchgAlAh` (`86 E0`) for `u16` big-endian byte swap.
> 3. **Short (`rel8`) vs Near (`rel32`) Branches:** `baseline`, `call_emission`, and `regalloc_linked` use `BranchRelaxPolicy::FixedRel32`; `superopt`, `avx2_emit`, and `literal_find_avx2` use `BranchRelaxPolicy::RelaxShort` (monotone fixed-point relaxation converging before bytes are emitted or hashed).

---

## 2. Complete `RegAllocInst` Encoding-Form Inventory (47 Variants, Unchanged)

Every encoding form emitted by `crates/noble-lower/src/store_world_regalloc.rs` (both `OptimizedLeaf` and `CanonicalLinkedPcc`) maps to a concrete `RegAllocInst` variant below.

### 2.1 Base `X86_64RegAllocSem.X86Inst` Forms (27 Variants)

| # | `RegAllocInst` Variant | Encoding Bytes | Modes | Lean Counterpart | Fail-Closed Constraints |
|---|---|---|---|---|---|
| 1 | `PushReg(r)` | `[41?] (50 \| low3)` | Leaf, Linked | `X86Inst.pushReg` | `Gpr` (`0..=15`) |
| 2 | `PopReg(r)` | `[41?] (58 \| low3)` | Leaf, Linked | `X86Inst.popReg` | `Gpr` (`0..=15`) |
| 3 | `MovRR { dst, src }` | `REX.W(src,0,dst) 89 ModRM(11,src,dst)` | Leaf, Linked | `X86Inst.movRR` | `Gpr` |
| 4 | `MovImm64 { dst, imm }` | `REX.W(0,0,dst) (B8 \| low3) imm64_le` | Leaf, Linked | `X86Inst.movImm64` | `Gpr` |
| 5 | `MovImm32Z { dst, imm }` | `[41?] (B8 \| low3) imm32_le` | Leaf (`<= u32::MAX`), Linked (`< 2^31`) | `X86Inst.movImm32Z` | `Gpr` |
| 6 | `MovImm32S { dst, imm }` | `REX.W(0,0,dst) C7 (C0 \| low3) imm32_le` | Leaf only | `X86Inst.movImm32S` | `Gpr` |
| 7 | `XorSelf32 { dst }` | `[45?] 31 ModRM(11,dst,dst)` | Leaf, Linked (`imm == 0`) | `X86Inst.xorSelf32` | `Gpr` |
| 8 | `AluRR { op, dst, src }` | `REX.W(src,0,dst) {01,09,21,29,31} ModRM(11,src,dst)` | Leaf, Linked | `X86Inst.aluRR` | `AluOp` (5 ops) |
| 9 | `AluRI8 { op, dst, imm8 }` | `REX.W(0,0,dst) 83 ModRM(11,/subop,dst) imm8` | Leaf, Linked (`sub/add rsp, <=127`) | `X86Inst.aluRI8` | `i8` |
| 10 | `AluRI32 { op, dst, imm32 }` | `REX.W(0,0,dst) 81 ModRM(11,/subop,dst) imm32_le` | Leaf, Linked (`sub/add rsp, >=128`) | `X86Inst.aluRI32` | `i32` |
| 11 | `ImulRR { dst, src }` | `REX.W(dst,0,src) 0F AF ModRM(11,dst,src)` | Leaf, Linked | `X86Inst.imulRR` | `Gpr` |
| 12 | `ShiftCl { op, dst }` | `REX.W(0,0,dst) D3 ({E0,E8} \| low3)` | Leaf, Linked | `X86Inst.shiftCl` | `ShiftOp` |
| 13 | `ShiftImm8 { op, dst, shamt }` | `REX.W(0,0,dst) C1 ({E0,E8} \| low3) shamt` | Leaf (`shamt in 2..=63`) | `X86Inst.shiftImm8` | Rejects `shamt > 63` |
| 14 | `CmpRR { lhs, rhs }` | `REX.W(rhs,0,lhs) 39 ModRM(11,rhs,lhs)` | Leaf, Linked | `X86Inst.cmpRR` | `Gpr` |
| 15 | `CmpRI8 { lhs, imm8 }` | `REX.W(0,0,lhs) 83 (F8 \| low3) imm8` | Leaf | `X86Inst.cmpRI8` | `i8` |
| 16 | `CmpRI32 { lhs, imm32 }` | `REX.W(0,0,lhs) 81 (F8 \| low3) imm32_le` | Leaf | `X86Inst.cmpRI32` | `i32` |
| 17 | `TestSelf(r)` | `REX.W(r,0,r) 85 ModRM(11,r,r)` | Leaf, Linked | `X86Inst.testSelf` | `Gpr` |
| 18 | `IncReg(r)` | `REX.W(0,0,r) FF (C0 \| low3)` | Leaf, Linked | `X86Inst.incReg` | `Gpr` |
| 19 | `SetccAl(cc)` | `0F (9x) C0` | Leaf, Linked | `X86Inst.setccAl` | `CondCode` (10 codes) |
| 20 | `MovzxAl { dst }` | `[44?] 0F B6 ModRM(11,dst,0)` | Leaf, Linked | `X86Inst.movzxAl` | `Gpr` |
| 21 | `LoadSpill { dst, disp8 }` | `REX.W(dst,0,0) 8B (45 \| dst<<3) (-disp8)` | Leaf, Linked (`off in 1..=127`) | `X86Inst.loadSpill` | Rejects `disp8 == 0 \|\| disp8 > 127` |
| 22 | `StoreSpill { disp8, src }` | `REX.W(src,0,0) 89 (45 \| src<<3) (-disp8)` | Leaf, Linked (`off in 1..=127`) | `X86Inst.storeSpill` | Rejects `disp8 == 0 \|\| disp8 > 127` |
| 23 | `LoadMemIdx { dst, base, idx }` | `REX.W(dst,idx,base) 8B SIB(+disp8=0 if rbp/r13)` | Leaf, Linked (`u64`) | `X86Inst.loadMemIdx` | Rejects `idx == rsp` |
| 24 | `StoreMemIdx { base, idx, src }` | `REX.W(src,idx,base) 89 SIB(+disp8=0 if rbp/r13)` | Leaf, Linked (`u64`) | `X86Inst.storeMemIdx` | Rejects `idx == rsp` |
| 25 | `JccRel32 { cc, rel32 }` | `0F (8x) rel32_le` | Leaf, Linked | `X86Inst.jccRel32` | Checked `i32` rel32 |
| 26 | `JmpRel32 { rel32 }` | `E9 rel32_le` | Leaf, Linked | `X86Inst.jmpRel32` | Checked `i32` rel32 |
| 27 | `Ret` | `C3` | Leaf, Linked | `X86Inst.ret` | — |

### 2.2 `X86_64RegAllocLinkedSem.LinkedX86Inst` Extensions (10 Variants)

| # | `RegAllocInst` Variant | Encoding Bytes | Modes | Lean Counterpart | Fail-Closed Constraints |
|---|---|---|---|---|---|
| 28 | `CallRel32 { rel32 }` | `E8 rel32_le` | Linked (both modes) | `LinkedX86Inst.callRel32` | Checked `i32` rel32 |
| 29 | `LoadMemIdxSubForcedRex { width, dst, base, idx }` | `REX(0,dst,idx,base) {0F B6, 0F B7, 8B} SIB` | Linked (`CanonicalLinkedPcc`) | `LinkedX86Inst.loadMemSub` | Rejects `idx == rsp` |
| 30 | `StoreMemIdxSubForcedRex { width, base, idx, src }` | `[66 if u16] REX(0,src,idx,base) {88, 89} SIB` | Linked (`CanonicalLinkedPcc`) | `LinkedX86Inst.storeMemSub` | Rejects `idx == rsp` |
| 31 | `Bswap16Reg(r)` | `66 [41?] C1 (C0 \| low3) 08` | Leaf, Linked | `LinkedX86Inst.bswap16Reg` | `Gpr` |
| 32 | `Bswap32Reg(r)` | `[41?] 0F (C8 \| low3)` | Leaf, Linked | `LinkedX86Inst.bswap32Reg` | `Gpr` |
| 33 | `Bswap64Reg(r)` | `REX.W(0,0,r) 0F (C8 \| low3)` | Leaf, Linked | `LinkedX86Inst.bswap64Reg` | `Gpr` |
| 34 | `LoadSpillNeg128 { dst }` | `REX.W(dst,0,0) 8B (45 \| dst<<3) 80` | Leaf, Linked (`off == 128`) | `LinkedX86Inst.loadSpillNeg128` | Fixed `-128` (`0x80`) |
| 35 | `StoreSpillNeg128 { src }` | `REX.W(src,0,0) 89 (45 \| src<<3) 80` | Leaf, Linked (`off == 128`) | `LinkedX86Inst.storeSpillNeg128` | Fixed `-128` (`0x80`) |
| 36 | `LoadSpill32 { dst, disp32 }` | `REX.W(dst,0,0) 8B (85 \| dst<<3) (-disp32)_le` | Leaf, Linked (`off >= 129`) | `LinkedX86Inst.loadSpill32` | Rejects `disp32 < 129` or `> i32::MAX` |
| 37 | `StoreSpill32 { disp32, src }` | `REX.W(src,0,0) 89 (85 \| src<<3) (-disp32)_le` | Leaf, Linked (`off >= 129`) | `LinkedX86Inst.storeSpill32` | Rejects `disp32 < 129` or `> i32::MAX` |

### 2.3 `X86_64RegAllocSuperoptSem.SuperoptInst` Forms Emitted by Regalloc (3 Variants)

| # | `RegAllocInst` Variant | Encoding Bytes | Modes | Lean Counterpart | Fail-Closed Constraints |
|---|---|---|---|---|---|
| 38 | `ShiftOne { op, dst }` | `REX.W(0,0,dst) D1 ({E0,E8} \| low3)` | Leaf (`shamt == 1`) | `SuperoptInst.shiftOne` | `ShiftOp` |
| 39 | `LoadMemDisp { width, dst, base, disp }` | `optREX/REX.W {0F B6, 0F B7, 8B} ModRM(+SIB 24 if rsp/r12)+disp` | Leaf, Baseline, Call, Superopt, AVX2 | `SuperoptInst.loadMemDisp` | Rejects `base == rbp` or `(disp == Zero && base.low3 == 5)` |
| 40 | `StoreMemDisp { width, base, disp, src }` | `[66 if u16] optREX(force if u8 && enc>=4)/REX.W {88,89} ModRM+disp` | Leaf, Baseline, Call, Superopt, AVX2 | `SuperoptInst.storeMemDisp` | Rejects `base == rbp` or `(disp == Zero && base.low3 == 5)` |

### 2.4 `OptimizedLeaf`-Specific Compact Forms & Short-Branch/Trap Forms (7 Variants)

| # | `RegAllocInst` Variant | Encoding Bytes | Modes | Notes / Fail-Closed Constraints |
|---|---|---|---|---|
| 41 | `LoadMemIdxSubCompact { width, dst, base, idx }` | `optREX(0,dst,idx,base) {0F B6, 0F B7, 8B} SIB` | Leaf, Baseline (`u32`) | Omits `0x40` REX when `r=x=b=0`; rejects `idx == rsp` |
| 42 | `StoreMemIdxSubCompact { width, base, idx, src }` | `[66 if u16] optREX(force if u8 && enc>=4) {88,89} SIB` | Leaf, Baseline | Omits `0x40` when not required; rejects `idx == rsp` |
| 43 | `CmpSpillImm8 { disp, imm8 }` | `48 83 ModRM(/7, [rbp - off]) disp_bytes imm8` | Leaf, Superopt | Validates `SpillDisp` (`Disp8(1..=128)` / `Disp32(129..=i32::MAX)`) |
| 44 | `CmpSpillImm32 { disp, imm32 }` | `48 81 ModRM(/7, [rbp - off]) disp_bytes imm32_le` | Leaf, Superopt | Validates `SpillDisp` |
| 45 | `JccRel8 { cc, rel8 }` | `(7x) rel8` | `RelaxShort` routes | Checked `i8` displacement |
| 46 | `JmpRel8 { rel8 }` | `EB rel8` | `RelaxShort` routes | Checked `i8` displacement |
| 47 | `Int3` | `CC` | Linked inter-function padding | 16-byte alignment trap padding via `assemble_linked_text` |

---

## 3. Step 7A Companion Typed Instruction Enums (63 New Concrete Forms, Zero `Raw`)

### 3.1 `StoreWorldTypedInst` (`store_world_emit.rs` & `nssa_call_emit.rs`, 3 New Variants + `Base(RegAllocInst)`)

| # | `StoreWorldTypedInst` Variant | Encoding Bytes | Routes | Fail-Closed Constraints |
|---|---|---|---|---|
| 48 | `MovzxAl64 { dst }` | `REX.W(dst,0,0) 0F B6 ModRM(11,dst,0)` | `baseline`, `call_emission` | `Gpr` |
| 49 | `LoadMemIdxSubRexW { width, dst, base, idx }` | `REX.W(dst,idx,base) {0F B6, 0F B7} SIB` | `baseline` (`u8`/`u16` loads) | Rejects `idx == rsp` |
| 50 | `XchgAlAh` | `86 E0` | `baseline` (`u16` BE bswap) | — |

### 3.2 `SuperoptTypedInst` (`store_world_superopt.rs`, 27 New Variants + `Base(RegAllocInst)`)

| # | `SuperoptTypedInst` Variant | Encoding Bytes | Lean Counterpart | Fail-Closed Constraints |
|---|---|---|---|---|
| 51 | `Mov32ZextRR { dst, src }` | `optREX(src,0,dst) 89 ModRM(11,src,dst)` | `SuperoptInst.mov32ZextRR` | `Gpr` |
| 52 | `ImulRRI8 { dst, src, imm8 }` | `REX.W(dst,0,src) 6B ModRM(11,dst,src) imm8` | `SuperoptInst.imulRRI8` | `i8` |
| 53 | `ImulRRI32 { dst, src, imm32 }` | `REX.W(dst,0,src) 69 ModRM(11,dst,src) imm32_le` | `SuperoptInst.imulRRI32` | `i32` |
| 54 | `Imul32RRI8 { dst, src, imm8 }` | `optREX(dst,0,src) 6B ModRM(11,dst,src) imm8` | 32-bit wrap peephole | `i8` |
| 55 | `Imul32RRI32 { dst, src, imm32 }` | `optREX(dst,0,src) 69 ModRM(11,dst,src) imm32_le` | 32-bit wrap peephole | `i32` |
| 56 | `Alu32RR { op, dst, src }` | `optREX(src,0,dst) {01,09,21,29,31} ModRM(11,src,dst)` | 32-bit wrap peephole | `AluOp` |
| 57 | `Alu32RI8 { op, dst, imm8 }` | `optREX(0,0,dst) 83 ModRM(11,/subop,dst) imm8` | 32-bit wrap peephole | `i8` |
| 58 | `Alu32RI32 { op, dst, imm32 }` | `optREX(0,0,dst) 81 ModRM(11,/subop,dst) imm32_le` | 32-bit wrap peephole | `i32` |
| 59 | `Rol64One(dst)` | `REX.W(0,0,dst) D1 (C0 \| low3)` | 64-bit rotate peephole | `Gpr` |
| 60 | `Ror64One(dst)` | `REX.W(0,0,dst) D1 (C8 \| low3)` | 64-bit rotate peephole | `Gpr` |
| 61 | `Rol64Imm8 { dst, shamt }` | `REX.W(0,0,dst) C1 (C0 \| low3) shamt` | 64-bit rotate peephole | Rejects `shamt > 63` |
| 62 | `Rol64Cl(dst)` | `REX.W(0,0,dst) D3 (C0 \| low3)` | 64-bit rotate peephole | `Gpr` |
| 63 | `Rol32One(dst)` | `optREX(0,0,dst) D1 (C0 \| low3)` | 32-bit rotate peephole | `Gpr` |
| 64 | `Ror32One(dst)` | `optREX(0,0,dst) D1 (C8 \| low3)` | 32-bit rotate peephole | `Gpr` |
| 65 | `Rol32Imm8 { dst, shamt }` | `optREX(0,0,dst) C1 (C0 \| low3) shamt` | 32-bit rotate peephole | Rejects `shamt > 31` |
| 66 | `Neg64(r)` | `REX.W(0,0,r) F7 (D8 \| low3)` | Alias guard helper | `Gpr` |
| 67 | `LeaDisp { dst, base, disp }` | `REX.W(dst,0,base) 8D ModRM(+SIB 24)+disp` | `SuperoptInst.leaDisp` | Rejects `base == rbp` or `(Zero && base.low3 == 5)` |
| 68 | `LeaIdxDisp { dst, base, idx, disp }` | `REX.W(dst,idx,base) 8D SIB+disp` | Addr-index LEA | Rejects `idx == rsp` or `(Zero && base.low3 == 5)` |
| 69 | `LoadMemIdxDisp { width, dst, base, idx, disp }` | `optREX/REX.W {0F B6,0F B7,8B} SIB+disp` | Folded addr-index load | Rejects `idx == rsp` or `(Zero && base.low3 == 5)` |
| 70 | `StoreMemIdxDisp { width, base, idx, disp, src }` | `[66?] optREX/REX.W {88,89} SIB+disp` | Folded addr-index store | Rejects `idx == rsp` or `(Zero && base.low3 == 5)` |
| 71 | `VmovdquLoad { dst, base, disp }` | `VEX.256.F3.0F 6F ModRM+disp` (`0xC5`/`0xC4`) | `SuperoptInst.vmovdquLoad` | Rejects `base == rbp` or `(Zero && base.low3 == 5)` |
| 72 | `VmovdquLoadIdx { dst, base, idx }` | `VEX.256.F3.0F 6F SIB` (`0xC5`/`0xC4`) | `SuperoptInst.vmovdquLoadIdx` | Rejects `idx == rsp` |
| 73 | `VmovdquStore { base, disp, src }` | `VEX.256.F3.0F 7F ModRM+disp` (`0xC5`/`0xC4`) | `SuperoptInst.vmovdquStore` | Rejects `base == rbp` or `(Zero && base.low3 == 5)` |
| 74 | `VmovdquStoreIdx { base, idx, src }` | `VEX.256.F3.0F 7F SIB` (`0xC5`/`0xC4`) | `SuperoptInst.vmovdquStoreIdx` | Rejects `idx == rsp` |
| 75 | `Vpaddd { dst, src1, src2 }` | `VEX.256.66.0F FE ModRM(11,dst,src2)` | `SuperoptInst.vpaddd` | `Ymm` (`0..=15`) |
| 76 | `Vpxor { dst, src1, src2 }` | `VEX.256.66.0F EF ModRM(11,dst,src2)` | `SuperoptInst.vpxor` | `Ymm` (`0..=15`) |
| 77 | `Vzeroupper` | `C5 F8 77` | `SuperoptInst.vzeroupper` | — |

### 3.3 `Avx2TypedInst` (`avx2_emit.rs` & `literal_find_avx2.rs`, 33 New Variants + `Superopt(SuperoptTypedInst)`)

| # | `Avx2TypedInst` Variant | Encoding Family | Routes | Fail-Closed Constraints |
|---|---|---|---|---|
| 78–85 | `DecReg`, `Not32`, `Popcnt32`, `Popcnt64`, `Tzcnt64`, `Cmp8RI8`, `SetccReg8`, `StoreMemIdxScale8` | Scalar x86-64 / `POPCNT` / `TZCNT` / scaled SIB store | `avx2_emit`, `literal_find_avx2` | `StoreMemIdxScale8` rejects `idx == rsp`; `Cmp8RI8`/`SetccReg8` force `0x40` for `enc >= 4` |
| 86–88 | `Nop1`, `Nop4`, `Nop8` | Canonical 1/4/8-byte alignment NOPs (`90`, `0F 1F 40 00`, `0F 1F 84 00 00 00 00 00`) | `avx2_emit` | — |
| 89–90 | `Blsr64`, `Shrx64` | BMI1 (`VEX.LZ.0F38.W1 F3 /1`) / BMI2 (`VEX.LZ.F2.0F38.W1 F7 /r`) | `avx2_emit`, `literal_find_avx2` | `Gpr` |
| 91–101 | `VmovdFromGpr32`, `VmovqFromGpr64`, `VpbroadcastbYmm`, `VpunpcklqdqXmm`, `Vinserti128`, `VpxorXmm`, `VpsrlwYmmImm8`, `VpandYmm`, `VpshufbYmm`, `VpcmpeqbYmm`, `VpmovmskbYmm` | AVX2 VEX-128 / VEX-256 (`0xC5`/`0xC4`) | `avx2_emit`, `literal_find_avx2` | `Vinserti128` rejects `imm8 > 1`; validated `Xmm`/`Ymm` (`0..=15`) |
| 102–103 | `KmovqToGpr`, `KmovqFromGpr` | AVX-512BW opmask transfers (`VEX.L0.F2.0F.W1 93/92`) | `avx2_emit` | Validated `Opmask` (`k0..=k7`) |
| 104–110 | `VpbroadcastbZmmFromGpr`, `Vshufi64x2Zmm`, `Vmovdqu8ZmmLoadIdx`, `VpsrlwZmmImm8`, `VpandqZmm`, `VpshufbZmm`, `VptestmbZmm`, `VpcmpeqbZmm` | AVX-512BW EVEX-512 (`0x62` 4-byte EVEX) | `avx2_emit` | `Vmovdqu8ZmmLoadIdx` rejects `idx == rsp` and zeroing mask with `k0` (`InvalidZeroingMaskK0`); validated `Zmm` (`0..=15`) & `Opmask` (`0..=7`) |

---

## 4. Historical Before-Migration Breakdown (All 6 Emitters -> 0 Remaining)

- **`store_world_regalloc.rs` (Step 2 Pilot):** 139 raw calls across 39 functions + 14 `patch_rel32` call sites -> **0**.
- **`store_world_superopt.rs` (Step 7A):** 110 raw calls + 9 inline hex arrays + custom `SuperoptCodeStream` -> **0**.
- **`store_world_emit.rs` (Step 7A):** 57 raw calls + 37 inline hex arrays + `patch_rel32` + `loop_break_patches` -> **0**.
- **`nssa_call_emit.rs` (Step 7A):** 50 raw calls + 21 inline hex arrays + `patch_rel32` -> **0**.
- **`avx2_emit.rs` (Step 7A):** 13 raw calls + 3 static raw byte templates (`AVX2_TEMPLATE_BASE` 231 B, `AVX512_SEG0..4` 283 B, `RESP_INDEX_AVX512_TEMPLATE_BASE` 191 B) -> **0**.
- **`literal_find_avx2.rs` (Step 7A):** 1 static raw byte template (`LITERAL_FIND_AVX2_TEXT` 412 B) -> **0**.

Every machine-code byte across all 6 x86-64 / AVX2 / AVX-512 lowering routes in `crates/noble-lower` now flows through the raw-free typed instruction stream in `crates/noble-lower/src/x86_typed.rs`, with symbolic layout finalized before any byte is hashed.
