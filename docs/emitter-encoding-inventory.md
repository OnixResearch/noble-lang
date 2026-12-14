# Noble x86-64 Emitter Encoding Inventory (Step 2 Pilot Migration)

This document inventories every x86-64 machine-code encoding form emitted by the Step 2 pilot route (`crates/noble-lower/src/store_world_regalloc.rs`, covering both `regalloc_leaf` / `RegallocEmitMode::OptimizedLeaf` and `regalloc_linked` / `RegallocEmitMode::CanonicalLinkedPcc`) and transparently reports the remaining hand-written raw byte emission sites on the excluded lowering routes.

## 1. Pilot Route Summary (`store_world_regalloc.rs` -> `x86_typed.rs`)

| Metric | Before Step 2 (`HEAD 81e7f310`) | After Step 2 |
|---|---|---|
| Raw machine-code `push`/`extend_from_slice`/`copy_from_slice`/`resize` sites in `store_world_regalloc.rs` | **139** calls across **39** functions | **0** |
| Raw branch/call fixup patching sites (`patch_rel32`) in `store_world_regalloc.rs` | **14** call sites + `patch_rel32` | **0** (replaced by `AsmProgram` + `LabelId` / `CallSiteId`) |
| Typed `RegAllocInst` enum variants (`crates/noble-lower/src/x86_typed.rs`) | N/A | **47** concrete x86-64 variants (**0 `Raw(Vec<u8>)` constructors**) |
| Single byte encoder | N/A | `RegAllocInst::encode(&self, out: &mut Vec<u8>) -> Result<(), X86EncodeError>` |
| `baseline-manifest --check` parity | 326 outcomes / 6 routes / 6 `must_reject` | **326 / 326 byte-identical** (0 hash or refusal diffs) |

> **Important Encoding-Policy Finding (`ShiftOne` in `regalloc_leaf`):**
> `store_world_regalloc.rs` (`OptimizedLeaf` mode, `emit_shift_imm`) emits the 3-byte compact shift-by-1 form `REX.W D1 /4|/5` (`SuperoptInst.shiftOne`) whenever `shamt & 63 == 1`, and the 4-byte `REX.W C1 /4|/5 imm8` (`X86Inst.shiftImm8`) for `shamt in 2..=63`. For example, compiling `kernels/search/levenshtein.nssa` (Myers bit-parallel edit distance, 2,195 bytes) on `regalloc_leaf` emits **10** `ShiftOne` instructions (`48 d1 e0`, `48 d1 e3`, `49 d1 e4`, `49 d1 e7` at offset 2081, `49 d1 e3`). Meanwhile, `X86Inst.shiftImm8` encodes shift-by-1 as 4 bytes (`49 c1 e7 01`). Both forms are kept as distinct variants (`RegAllocInst::ShiftOne` vs `RegAllocInst::ShiftImm8`) so forms sharing an architectural meaning preserve their exact distinct byte encodings.

> **Important REX-Byte Distinction (Sub-64-Bit Indexed Loads/Stores):**
> `CanonicalLinkedPcc` (`regalloc_linked`) always emits an explicit `0x40..=0x47` REX prefix on sub-64-bit indexed memory accesses (`[rax + rcx]`) to match `X86_64RegAllocLinkedSem.LinkedX86Inst.{loadMemSub,storeMemSub}` bit-for-bit (e.g., `40 0f b6 04 08`). `OptimizedLeaf` (`regalloc_leaf`) omits the `0x40` REX byte when `R=0, X=0, B=0` (except `u8` stores from `spl/bpl/sil/dil`, `enc >= 4`, which require `0x40`). Both forms are kept as distinct variants (`LoadMemIdxSubForcedRex`/`StoreMemIdxSubForcedRex` vs `LoadMemIdxSubCompact`/`StoreMemIdxSubCompact`).

---

## 2. Complete Pilot Encoding-Form Inventory (`RegAllocInst`, 47 Variants)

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
| 39 | `LoadMemDisp { width, dst, base, disp }` | `optREX/REX.W {0F B6, 0F B7, 8B} ModRM(+SIB 24 if rsp/r12)+disp` | Leaf (const-index load) | `SuperoptInst.loadMemDisp` | Rejects `base == rbp` or `(disp == Zero && base.low3 == 5)` |
| 40 | `StoreMemDisp { width, base, disp, src }` | `[66 if u16] optREX(force if u8 && enc>=4)/REX.W {88,89} ModRM+disp` | Leaf (const-index store) | `SuperoptInst.storeMemDisp` | Rejects `base == rbp` or `(disp == Zero && base.low3 == 5)` |

### 2.4 `OptimizedLeaf`-Specific Compact Forms & Short-Branch/Trap Forms (7 Variants)

| # | `RegAllocInst` Variant | Encoding Bytes | Modes | Notes / Fail-Closed Constraints |
|---|---|---|---|---|
| 41 | `LoadMemIdxSubCompact { width, dst, base, idx }` | `optREX(0,dst,idx,base) {0F B6, 0F B7, 8B} SIB` | Leaf (var-index `u8/u16/u32` load) | Omits `0x40` REX when `r=x=b=0`; rejects `idx == rsp` |
| 42 | `StoreMemIdxSubCompact { width, base, idx, src }` | `[66 if u16] optREX(force if u8 && enc>=4) {88,89} SIB` | Leaf (var-index `u8/u16/u32` store) | Omits `0x40` when not required; rejects `idx == rsp` |
| 43 | `CmpSpillImm8 { disp, imm8 }` | `48 83 ModRM(/7, [rbp - off]) disp_bytes imm8` | Leaf (`cmp [rbp - off], imm8`) | Validates `SpillDisp` (`Disp8(1..=128)` / `Disp32(129..=i32::MAX)`) |
| 44 | `CmpSpillImm32 { disp, imm32 }` | `48 81 ModRM(/7, [rbp - off]) disp_bytes imm32_le` | Leaf (`cmp [rbp - off], imm32`) | Validates `SpillDisp` |
| 45 | `JccRel8 { cc, rel8 }` | `(7x) rel8` | Short-branch relaxation API | Checked `i8` displacement (`BranchRelaxPolicy::RelaxShort`) |
| 46 | `JmpRel8 { rel8 }` | `EB rel8` | Short-branch relaxation API | Checked `i8` displacement (`BranchRelaxPolicy::RelaxShort`) |
| 47 | `Int3` | `CC` | Linked inter-function padding | 16-byte alignment trap padding via `assemble_linked_text` |

---

## 3. Excluded Lowering Routes — Transparent Raw Byte Emission Count

Per Step 2 scope, the remaining 5 lowering files are **not yet migrated** and retain hand-written raw byte emission sites (excluding ELF64 header serialization and SSA AST hashing buffers). These counts establish the transparent baseline for future steps:

| Route | File | Raw Machine-Code `push`/`extend`/`copy`/`resize` Calls | Inline Hex Byte-Array Literals | Static Raw Machine-Code Templates | Notes |
|---|---|---|---|---|---|
| `superopt` | `crates/noble-lower/src/store_world_superopt.rs` | **110** | 9 | 0 | Scalar superopt + 256-bit VEX AVX2 (`emit_rex`, `emit_vex256`, `assemble`, `emit_simd_for_loop`, etc.) |
| `baseline` | `crates/noble-lower/src/store_world_emit.rs` | **57** | 37 | 0 | Stack-slot reference StoreWorld emitter (`emit_load_slot`, `emit_store_slot`, `emit_sw_stmt`, `*_core_bytes`, link assembly) |
| `call_emission` | `crates/noble-lower/src/nssa_call_emit.rs` | **50** | 21 | 0 | NSSA-1.5 linked scalar call emitter (`emit_load_slot`, `emit_store_slot`, `emit_stmt`, `compile_and_link_scalar_call`; excludes `package_linked_pic_elf64_so` ELF64 packing) |
| `avx2` (nibble LUT / RESP) | `crates/noble-lower/src/avx2_emit.rs` | **13** | 0 | **3** (`AVX2_TEMPLATE_BASE`, `AVX512_SEG0..4`, `RESP_INDEX_AVX512_TEMPLATE_BASE`) | Pinned AVX2/AVX-512 templates + 64-bit LUT immediate splicing (excludes `package_pic_text_as_elf64_so` ELF64 packing) |
| `avx2` (`literal_find`) | `crates/noble-lower/src/literal_find_avx2.rs` | **0** | 0 | **1** (`LITERAL_FIND_AVX2_TEXT`) | Single pinned byte-slice template matched against `NobleLiteralFindAvx2ByteProof.lean` |
| **Total (Excluded Routes)** | **5 files** | **230** | **67** | **4 templates** | Untouched in Step 2; tracked separately from pilot |

### Breakdown of Pilot Route (`store_world_regalloc.rs`) Before vs After

Before Step 2, `store_world_regalloc.rs` contained **139** raw machine-code byte-emission calls across 39 functions (`emit_rex`: 1, `emit_push`: 2, `emit_pop`: 2, `emit_sub_rsp`: 3, `emit_add_rsp`: 3, `emit_mov_rr`: 2, `emit_mov_imm`: 9, `emit_mem_modrm_sib_disp`: 7, `emit_load_stack`: 1, `emit_store_stack`: 1, `emit_mov_imm_canonical`: 6, `emit_load_stack_canonical`: 5, `emit_store_stack_canonical`: 5, `emit_sub_rsp_canonical`: 3, `emit_add_rsp_canonical`: 3, `emit_load_mem_core_canonical`: 4, `emit_bswap_load_canonical`: 3, `emit_store_mem_core_canonical`: 4, `emit_bswap_store_canonical`: 3, `emit_alu_rr`: 2, `emit_alu_ri`: 6, `emit_imul_rr`: 2, `emit_shift_cl`: 2, `emit_shift_imm`: 5, `emit_test_rr`: 2, `emit_inc_r`: 2, `emit_cmp_stack_imm`: 4, `emit_setcc_to_reg`: 2, `emit_bswap_load`: 8, `emit_bswap_store_rax`: 3, `emit_mem_load`: 4, `emit_mem_store`: 5, `patch_rel32`: 1, `emit_branch_bodies`: 2, `emit_stmt`: 1, `emit_single_stmt`: 9, `emit_canonical_linked_stmt`: 7, `compile_store_world_regalloc`: 1, `compile_store_world_regalloc_linked_core`: 4).

After Step 2, `store_world_regalloc.rs` contains **0** raw machine-code byte-emission calls. Every machine byte emitted on the pilot route passes through `RegAllocInst::encode` in `crates/noble-lower/src/x86_typed.rs`.
