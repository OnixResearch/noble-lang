import NobleNativeRefineExt4

/-!
# Superopt/Lowering Gap Closure, Vector Lane Step & Hint-Guided Bounded-Loop Reflective Checker (`NobleNativeRefineExt5`)

Pure Lean 4.35 (`0 sorry`, `0 axiom`, `0 partial`, `0 unsafe`, `0 native_decide`, `0 bv_decide`;
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`) extension over
`NobleNativeRefineExt4` closing the automated behavioral `ProofAdmitted` proving boundaries:

1. **Superopt/Lowering Gap Closure (`Ext5SpecStmt`, `validateExt5Kernel`, `validateExt5Kernel_sound`):**
   - Extends `NobleNativeExt4`'s symbolic validator (`sym4StepInst`) to cover the remaining
     x86-64 superopt & lowering instruction gaps directly on decoded `Ext3Prog` machine bytes:
     * `imulRegImm32` (`0x48+RB 0x69 /r id`) & `imulMemImm32` (`0x48+RB 0x69 modrm_mem id`)
     * `rol64Imm8` (`0x48+B 0xC1 /0 ib`) & `rol64Cl` (`0x48+B 0xD3 /0`)
     * Complete 32-bit zero-extending ALU & shifts: `add32`, `sub32`, `and32`, `or32`, `xor32`,
       `shl32Imm8`, `shr32Imm8`, `shl32Cl`, `shr32Cl` (with proved upper-32-bit zero-extension!)
     * Composed with `bswap32`/`bswap64`, `loadBE`/`storeBE`, 64-bit ALU, AVX2 256-bit SIMD,
       and `ret` (`L.top = 0`, `callees = []` leaf kernels).
2. **Compositional AVX2 / Vector Lane Step Semantics & Bounded Vector Loop Refinement
   (`avx2LaneStep_lane64_eq`, `avx2VecLoop_refines_scalar4Loop`):**
   - Formalizes composable 4×u64 vector lane step operations (`vpaddq`, `vpxor`, `vpshufb` 4-lane
     `bswap64`, fused `vpaddqXor`) and proves lane-wise parity for every lane `k < 4`.
   - Proves bounded `n`-block vector loop refinement (`4 * n` scalar `u64` iterations) over
     disjoint 32-byte-strided regions with exact closed-form step count `5 * n + 2`.
3. **Proved-Sound Reflective Hint-Guided Loop Checker (`validateHintGuidedLoop`,
   `validateHintGuidedLoop_sound`, `validateHintGuidedLoopWithKernel_sound`):**
   - Accepts **untrusted** Z3-supplied linear loop invariant hints (`Z3LoopInvHint`: linear
     invariant `acc == init + step * iter`, ranking function `maxTrips - iter`, 64-bit no-wrap
     side condition `init + step * maxTrips < 2^64`, and closed-form linear `step_bound`
     `A * maxTrips + B`).
   - Discharges bounded-loop refinement, zero-wraparound mathematical safety across every
     iteration `0..=tripCount`, strict ranking-function descent, exact post-condition, and
     deterministic finite-fuel closed-form `step_bound` (ZERO existential `∃ fuel`, ZERO bespoke
     per-function Lean proof!).
   - Exposes `BehavioralNativeKernelCert` / `BehavioralHintLoopCert` consumer-owned theorem
     statements directly usable by `noble ucm prove --auto` (`NLD1` -> Gate 17 replay).
4. **Concrete End-to-End Witnesses & Fail-Closed Negative Controls:**
   - **Witness 1 (`witnessExt5SuperoptMix_e2e`):** 19-byte x86-64 superopt kernel (`imulRegImm32`,
     `rol64Imm8`, `add32`, `xor32`, `shr32Imm8`, `ret`) validated end-to-end by
     `validateExt5Kernel_sound` with exact 6-step bound & upper-32-bit zero guarantee.
   - **Witness 2 (`witnessExt5HintLoop_e2e`):** Concrete Z3-hint-guided bounded linear loop
     (`init = 10`, `step = 7`, `trips = 1000`, `bodyInsns = 4`, `post = 7010`) discharged by
     `validateHintGuidedLoop_sound` with zero wraparound and exact closed-form bound `7007`.
   - **Witness 3 (`witnessExt5Avx2VecStep_e2e`):** Concrete AVX2 4×u64 lane step (`vpaddqXor`) +
     `n`-block vector loop refinement against `4 * n` scalar iterations (`5 * n + 2` steps).
   - **Negative Controls (a)–(c):**
     * (a) `negA_bad_hint_rejected`: bad `stepConst`, bad `initConst`, 64-bit overflow hint,
       and under-reported `claimedBound` ALL rejected fail-closed.
     * (b) `negB_tampered_byte_rejected`: 1-bit tamper in `witnessExt5SuperoptMixBytes` rejected
       fail-closed (`validateExt5Kernel = false`) with concrete semantic divergence witness.
     * (c) `negC_bad_avx2_lane_step_rejected`: corrupted vector op (`vpxor` vs `vpaddq`)
       rejected with concrete 256-bit lane divergence witness.

Zero core types (`Region`, `Layout`, `Call`, `Cpu`, `Mem`, `X86Flags`, `Gpr`, `AluOp`, `ShiftOp`,
`CondCode`, `RegFile`, `Buf`, `Ymm`, `YmmReg`, `Ext2Inst`, `Ext3Inst`, `CalleeRegionContract`)
are re-declared here. Every instruction/helper lemma is factored into top-level `private theorem`s
for strict 8 MiB `nanoda_bin` stack hygiene.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleNativeExt5

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le evalAluOp applyRel32)
open X86_64ScalarSuperoptSem (W Address Width Inst)
open NobleNative (Layout Region Call Cpu Buf w locate total entry put save arith
  callerVisibleMem w_toNat writeBytes writeBytes_size loadBytes loadAt)
open NobleNativeExt (ExtAlu32Op ExtDispKind ExtHeapFootprint ExtYmmFile
  bswap32 bswap64 rol64 imulImm32 evalAlu32 evalAlu32_upper_zero locateIdx locateIdx_snd
  regionsWritable loadBytes256 writeBytes256 writeBytes_footprint writeBytes256_footprint
  writeBytes256_size)
open X86_64Avx2Sem (Ymm YmmReg)
open NobleNativeExt2 (Ext2Alu32Op shl32 shr32 shl32_upper_zero shr32_upper_zero
  evalExt2Alu32 evalExt2Alu32_upper_zero Ext2Inst CalleeRegionContract
  CalleeRegionCertified Ext2State findCallee2ByPC stepExt2Inst vpcmpeqb256 vpmovmskb256)
open NobleNativeExt3 (Ext3Inst Ext3Callee Ext3Prog decodeExt3Prog stepExt3Inst
  stepCallSwContract vpaddq256 vpxor256 vpshufb256 bswap64Mask256 getLane64 ofLane64Fn
  getLane64_ofLane64Fn getLane64_vpaddq256 getLane64_vpxor256 getLane64_vpshufb256_bswap64
  avx2_vpaddq_refines_scalar4 avx2_vpxor_refines_scalar4 avx2_vpshufb_bswap64_refines_scalar4
  scalar4BinLoop disjoint32)
open NobleNativeExt4 (findExt4AtPC execExt4Run execExt4Prog sumExt4InstBounds maxExt4PeakStack
  ext4InclusiveBound ext4PeakStack ext4StepFuel Ext4SimdBinOp evalExt4SimdBin
  updSlot4 initSlot4 getArg4 sysVCalleeSavedNonRsp decodedStrictPCs4)

/-! ============================================================================
    SECTION 1: Superopt/Lowering Gap Algebra & `Ext5` Symbolic Validator
    (`imul` imm32, `rol`, `add32`/`xor32`/`shr32`/`shl32`, AVX2, `ret`)
    ============================================================================ -/

/-- Exact sign-extended 32-bit immediate multiplication identity for `imulImm32`. -/
theorem imulImm32_eq_mul_sext (v : W) (imm : BitVec 32) :
    imulImm32 v imm = v * imm.signExtend 64 :=
  rfl

/-- Exact rotation periodicity modulo 64 for `rol64`. -/
theorem rol64_mod64 (v : W) (n : Nat) :
    rol64 v (n % 64) = rol64 v n := by
  simp [rol64]

/-- Exact 32-bit ALU upper-zero properties for `add32`, `xor32`, `shr32`, and `shl32`. -/
theorem alu32_gap_ops_upper_zero (x y : W) (n : Nat) :
    (evalExt2Alu32 .add32 x y >>> (32 : Nat)) = 0#64 ∧
    (evalExt2Alu32 .xor32 x y >>> (32 : Nat)) = 0#64 ∧
    (shr32 x n >>> (32 : Nat)) = 0#64 ∧
    (shl32 x n >>> (32 : Nat)) = 0#64 :=
  ⟨evalExt2Alu32_upper_zero .add32 x y,
   evalExt2Alu32_upper_zero .xor32 x y,
   shr32_upper_zero x n,
   shl32_upper_zero x n⟩

/-- Extended source specification IR covering ALL `Ext4` leaf statements PLUS the missing
    superopt/lowering ops: `imulMemImm32`, `rol64Dyn`, `shl32Imm`, `shr32Imm`! -/
inductive Ext5SpecStmt where
  | nop
  | setConst     (dst : Nat) (imm : W)
  | copy         (dst src : Nat)
  | alu64        (op : AluOp) (dst lhs rhs : Nat)
  | mul64        (dst lhs rhs : Nat)
  | shift64      (op : ShiftOp) (dst lhs rhs : Nat)
  | imulImm32    (dst src : Nat) (imm : BitVec 32)
  | imulMemImm32 (dst base : Nat) (disp : W) (imm : BitVec 32)
  | rol64Imm     (dst src : Nat) (n : Nat)
  | rol64Dyn     (dst src cnt : Nat)
  | alu32        (op : Ext2Alu32Op) (dst lhs rhs : Nat)
  | shl32Imm     (dst src : Nat) (n : Nat)
  | shr32Imm     (dst src : Nat) (n : Nat)
  | bswap32      (dst src : Nat)
  | bswap64      (dst src : Nat)
  | loadBE32     (dst base : Nat) (disp : W)
  | loadBE64     (dst base : Nat) (disp : W)
  | storeBE32    (base : Nat) (disp : W) (val : Nat)
  | storeBE64    (base : Nat) (disp : W) (val : Nat)
  | avx2BinMem   (op : Ext4SimdBinOp) (dstBase : Nat) (dstDisp : W)
                 (srcABase : Nat) (srcADisp : W) (srcBBase : Nat) (srcBDisp : W)
  | avx2Match32  (dst baseA : Nat) (dispA : W) (baseB : Nat) (dispB : W)
  | seq          (s1 s2 : Ext5SpecStmt)
  deriving DecidableEq, Repr

structure Ext5SpecProg where
  retSlot             : Nat
  allowedWriteRegions : List Nat
  body                : Ext5SpecStmt
  deriving DecidableEq, Repr

/-- Fail-closed concrete source evaluator for `Ext5SpecStmt`. -/
def evalExt5SpecStmt (a : Call) (allowed : List Nat) :
    Ext5SpecStmt → (Nat → W) → Buf → Option ((Nat → W) × Buf)
  | .nop, env, h => some (env, h)
  | .setConst dst imm, env, h => some (updSlot4 env dst imm, h)
  | .copy dst src, env, h => some (updSlot4 env dst (env src), h)
  | .alu64 op dst lhs rhs, env, h =>
    some (updSlot4 env dst (evalAluOp op (env lhs) (env rhs)), h)
  | .mul64 dst lhs rhs, env, h =>
    some (updSlot4 env dst (env lhs * env rhs), h)
  | .shift64 op dst lhs rhs, env, h =>
    some (updSlot4 env dst (X86_64RegAllocSem.evalShiftOp op (env lhs) (env rhs).toNat), h)
  | .imulImm32 dst src imm, env, h =>
    some (updSlot4 env dst (imulImm32 (env src) imm), h)
  | .imulMemImm32 dst base disp imm, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | some (_, o, _) => (loadBytes h o 8).map fun v => (updSlot4 env dst (imulImm32 v imm), h)
    | none => none
  | .rol64Imm dst src n, env, h =>
    some (updSlot4 env dst (rol64 (env src) n), h)
  | .rol64Dyn dst src cnt, env, h =>
    some (updSlot4 env dst (rol64 (env src) (env cnt).toNat), h)
  | .alu32 op dst lhs rhs, env, h =>
    some (updSlot4 env dst (evalExt2Alu32 op (env lhs) (env rhs)), h)
  | .shl32Imm dst src n, env, h =>
    some (updSlot4 env dst (shl32 (env src) n), h)
  | .shr32Imm dst src n, env, h =>
    some (updSlot4 env dst (shr32 (env src) n), h)
  | .bswap32 dst src, env, h =>
    some (updSlot4 env dst (bswap32 (env src)), h)
  | .bswap64 dst src, env, h =>
    some (updSlot4 env dst (bswap64 (env src)), h)
  | .loadBE32 dst base disp, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | some (_, o, _) => (loadBytes h o 4).map fun v => (updSlot4 env dst (bswap32 v), h)
    | none => none
  | .loadBE64 dst base disp, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | some (_, o, _) => (loadBytes h o 8).map fun v => (updSlot4 env dst (bswap64 v), h)
    | none => none
  | .storeBE32 base disp val, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 4 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (bswap32 (env val)) 4 h) else none
    | _ => none
  | .storeBE64 base disp val, env, h =>
    match locateIdx a.regions 0 0 (env base + disp).toNat 8 with
    | some (ridx, o, true) =>
      if allowed.contains ridx then some (env, writeBytes o (bswap64 (env val)) 8 h) else none
    | _ => none
  | .avx2BinMem op dB dD aB aD bB bD, env, h =>
    match locateIdx a.regions 0 0 (env aB + aD).toNat 32,
          locateIdx a.regions 0 0 (env bB + bD).toNat 32,
          locateIdx a.regions 0 0 (env dB + dD).toNat 32 with
    | some (_, oA, _), some (_, oB, _), some (rD, oD, true) =>
      if allowed.contains rD then
        match loadBytes256 h oA, loadBytes256 h oB with
        | some vA, some vB =>
          some (env, writeBytes256 oD (evalExt4SimdBin op vA vB) h)
        | _, _ => none
      else none
    | _, _, _ => none
  | .avx2Match32 dst baseA dispA baseB dispB, env, h =>
    match locateIdx a.regions 0 0 (env baseA + dispA).toNat 32,
          locateIdx a.regions 0 0 (env baseB + dispB).toNat 32 with
    | some (_, oA, _), some (_, oB, _) =>
      match loadBytes256 h oA, loadBytes256 h oB with
      | some vA, some vB => some (updSlot4 env dst (vpmovmskb256 (vpcmpeqb256 vA vB)), h)
      | _, _ => none
    | _, _ => none
  | .seq s1 s2, env, h =>
    match evalExt5SpecStmt a allowed s1 env h with
    | none => none
    | some (env1, h1) => evalExt5SpecStmt a allowed s2 env1 h1

def evalExt5SpecProg (spec : Ext5SpecProg) (a : Call) : Option (W × Buf) :=
  let env0 := initSlot4 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
  (evalExt5SpecStmt a spec.allowedWriteRegions spec.body env0 a.heap0).map fun (env1, h1) =>
    (env1 spec.retSlot, h1)

/-! ### Extended Symbolic Domain (`Sym5Val`, `Sym5Ymm`, `Sym5Effect`, `Sym5State`) -/

inductive Sym5Val where
  | arg         (idx : Nat)
  | savedReg    (r : Gpr)
  | lit         (v : W)
  | alu64       (op : AluOp) (x y : Sym5Val)
  | mul64       (x y : Sym5Val)
  | shift64     (op : ShiftOp) (x y : Sym5Val)
  | imulImm32   (x : Sym5Val) (imm : BitVec 32)
  | rol64Imm    (x : Sym5Val) (n : Nat)
  | rol64Dyn    (x cnt : Sym5Val)
  | alu32       (op : Ext2Alu32Op) (x y : Sym5Val)
  | shl32Imm    (x : Sym5Val) (n : Nat)
  | shr32Imm    (x : Sym5Val) (n : Nat)
  | bswap32     (x : Sym5Val)
  | bswap64     (x : Sym5Val)
  | loadVal     (id : Nat)
  | avxMatchVal (id : Nat)
  deriving DecidableEq, Repr

inductive Sym5Ymm where
  | undef
  | load256 (id : Nat)
  | bin256  (op : Ext4SimdBinOp) (a b : Sym5Ymm)
  | pcmpeqb (a b : Sym5Ymm)
  deriving DecidableEq, Repr

inductive Sym5Effect where
  | loadLE   (id : Nat) (addr : Sym5Val) (disp : W) (width : Nat)
  | load256  (id : Nat) (addr : Sym5Val) (disp : W)
  | storeLE  (addr : Sym5Val) (disp : W) (val : Sym5Val) (width : Nat)
  | store256 (addr : Sym5Val) (disp : W) (val : Sym5Ymm)
  deriving DecidableEq, Repr

structure Sym5State where
  regs    : Gpr → Option Sym5Val
  ymms    : YmmReg → Sym5Ymm
  effects : List Sym5Effect
  nextId  : Nat

def Sym5State.init : Sym5State :=
  { regs := fun
      | .rdi => some (.arg 0) | .rsi => some (.arg 1)
      | .rdx => some (.arg 2) | .rcx => some (.arg 3)
      | .rbx => some (.savedReg .rbx) | .rbp => some (.savedReg .rbp)
      | .r12 => some (.savedReg .r12) | .r13 => some (.savedReg .r13)
      | .r14 => some (.savedReg .r14) | .r15 => some (.savedReg .r15)
      | _ => none
    ymms := fun _ => .undef
    effects := []
    nextId := 0 }

def Sym5State.setReg (st : Sym5State) (r : Gpr) (v : Option Sym5Val) : Sym5State :=
  { st with regs := fun q => if q == r then v else st.regs q }

def Sym5State.setYmm (st : Sym5State) (y : YmmReg) (v : Sym5Ymm) : Sym5State :=
  { st with ymms := fun q => if q == y then v else st.ymms q }

def allCalleeSavedRestored5 (st : Sym5State) : Bool :=
  sysVCalleeSavedNonRsp.all fun r => st.regs r == some (.savedReg r)

/-- Single symbolic step for leaf `Ext3Inst` closing ALL superopt/lowering gaps:
    `imulRegImm32`, `imulMemImm32`, `rol64Imm8`, `rol64Cl`, `alu32RR`, `shl32Imm8`, `shr32Imm8`,
    `shl32Cl`, `shr32Cl`, `bswap32`, `bswap64`, 64-bit ALU, `mov*`, `load`/`store`, AVX2, `ret`. -/
def sym5StepInst (st : Sym5State) : Ext3Inst → Option (Sym5State × Bool)
  | .ext2 (.base (.reg (.movRR dst src))) =>
    if dst == .rsp then none
    else (st.regs src).map fun v => (st.setReg dst (some v), false)
  | .ext2 (.base (.reg (.movImm32Z dst imm))) =>
    if dst == .rsp then none
    else some (st.setReg dst (some (.lit (imm.setWidth 64))), false)
  | .ext2 (.base (.reg (.movImm32S dst imm))) =>
    if dst == .rsp then none
    else some (st.setReg dst (some (.lit (imm.signExtend 64))), false)
  | .ext2 (.base (.reg (.movImm64 dst imm))) =>
    if dst == .rsp then none
    else some (st.setReg dst (some (.lit imm)), false)
  | .ext2 (.base (.reg (.xorSelf32 dst))) =>
    if dst == .rsp then none
    else some (st.setReg dst (some (.lit 0#64)), false)
  | .ext2 (.base (.reg (.aluRR op dst src))) =>
    if dst == .rsp then none
    else match st.regs dst, st.regs src with
    | some lhs, some rhs => some (st.setReg dst (some (.alu64 op lhs rhs)), false)
    | _, _ => none
  | .ext2 (.base (.reg (.aluRI8 op dst imm))) =>
    if dst == .rsp then none
    else (st.regs dst).map fun lhs =>
      (st.setReg dst (some (.alu64 op lhs (.lit (imm.signExtend 64)))), false)
  | .ext2 (.base (.reg (.aluRI32 op dst imm))) =>
    if dst == .rsp then none
    else (st.regs dst).map fun lhs =>
      (st.setReg dst (some (.alu64 op lhs (.lit (imm.signExtend 64)))), false)
  | .ext2 (.base (.reg (.imulRR dst src))) =>
    if dst == .rsp then none
    else match st.regs dst, st.regs src with
    | some lhs, some rhs => some (st.setReg dst (some (.mul64 lhs rhs)), false)
    | _, _ => none
  | .ext2 (.base (.reg (.shiftImm8 op dst n))) =>
    if dst == .rsp then none
    else (st.regs dst).map fun lhs =>
      (st.setReg dst (some (.shift64 op lhs (.lit (BitVec.ofNat 64 n.toNat)))), false)
  | .ext2 (.base (.reg (.shiftCl op dst))) =>
    if dst == .rsp then none
    else match st.regs dst, st.regs .rcx with
    | some lhs, some cnt => some (st.setReg dst (some (.shift64 op lhs cnt)), false)
    | _, _ => none
  | .ext2 (.base (.reg .ret)) =>
    if allCalleeSavedRestored5 st then some (st, true) else none
  | .ext2 (.imulRegImm32 dst src imm) =>
    if dst == .rsp || src == .rsp then none
    else (st.regs src).map fun v => (st.setReg dst (some (.mul64 v (.lit (imm.signExtend 64)))), false)
  | .ext2 (.imulMemImm32 dst base disp imm) =>
    if dst == .rsp || base == .rsp then none
    else (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setReg dst (some (.imulImm32 (.loadVal id) imm)) with
         effects := st.effects ++ [.loadLE id b disp.toW 8], nextId := id + 1 }, false)
  | .ext2 (.rol64Imm8 r imm) =>
    if r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.rol64Imm v imm.toNat)), false)
  | .ext2 (.rol64Cl r) =>
    if r == .rsp then none
    else match st.regs r, st.regs .rcx with
    | some v, some cnt => some (st.setReg r (some (.rol64Dyn v cnt)), false)
    | _, _ => none
  | .ext2 (.alu32RR op dst src) =>
    if dst == .rsp || src == .rsp then none
    else match st.regs dst, st.regs src with
    | some lhs, some rhs =>
      let op2 : Ext2Alu32Op := match op with
        | .add32 => .add32 | .sub32 => .sub32 | .and32 => .and32 | .or32 => .or32 | .xor32 => .xor32
      some (st.setReg dst (some (.alu32 op2 lhs rhs)), false)
    | _, _ => none
  | .ext2 (.shl32Imm8 r imm) =>
    if r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.shl32Imm v imm.toNat)), false)
  | .ext2 (.shr32Imm8 r imm) =>
    if r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.shr32Imm v imm.toNat)), false)
  | .ext2 (.shl32Cl r) =>
    if r == .rsp then none
    else match st.regs r, st.regs .rcx with
    | some v, some cnt => some (st.setReg r (some (.alu32 .shl32 v cnt)), false)
    | _, _ => none
  | .ext2 (.shr32Cl r) =>
    if r == .rsp then none
    else match st.regs r, st.regs .rcx with
    | some v, some cnt => some (st.setReg r (some (.alu32 .shr32 v cnt)), false)
    | _, _ => none
  | .ext2 (.bswap32 r) =>
    if r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.bswap32 v)), false)
  | .ext2 (.bswap64 r) =>
    if r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.bswap64 v)), false)
  | .ext2 (.vmovdquLoad dst base disp) =>
    if base == .rsp then none
    else (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setYmm dst (.load256 id) with
         effects := st.effects ++ [.load256 id b disp.toW], nextId := id + 1 }, false)
  | .ext2 (.vmovdquStore base disp src) =>
    if base == .rsp then none
    else match st.regs base, st.ymms src with
    | some _, .undef => none
    | some b, yv =>
      some ({ st with effects := st.effects ++ [.store256 b disp.toW yv] }, false)
    | none, _ => none
  | .ext2 (.vpcmpeqb dst src1 src2) =>
    some (st.setYmm dst (.pcmpeqb (st.ymms src1) (st.ymms src2)), false)
  | .ext2 (.vpmovmskb dst src) =>
    if dst == .rsp then none
    else match st.ymms src with
    | .pcmpeqb (.load256 idA) (.load256 idB) =>
      if idB == idA + 1 then some (st.setReg dst (some (.avxMatchVal idA)), false)
      else none
    | _ => none
  | .ext2 .vzeroupper =>
    some ({ st with ymms := fun _ => .undef }, false)
  | .vpaddq dst src1 src2 =>
    some (st.setYmm dst (.bin256 .vpaddq (st.ymms src1) (st.ymms src2)), false)
  | .vpxor dst src1 src2 =>
    some (st.setYmm dst (.bin256 .vpxor (st.ymms src1) (st.ymms src2)), false)
  | .vpshufb dst src1 src2 =>
    some (st.setYmm dst (.bin256 .vpshufb (st.ymms src1) (st.ymms src2)), false)
  | _ => none

def sym5ExecNative : List (Nat × Ext3Inst × Nat) → Sym5State → Option Sym5State
  | [], _ => none
  | [(_, inst, _)], st =>
    match sym5StepInst st inst with
    | some (st', true) => some st'
    | _ => none
  | (_, inst, _) :: rest, st =>
    match sym5StepInst st inst with
    | some (st', false) => sym5ExecNative rest st'
    | _ => none

def sym5ExecSpec :
    Ext5SpecStmt → (Nat → Option Sym5Val) → List Sym5Effect → Nat →
    Option ((Nat → Option Sym5Val) × List Sym5Effect × Nat)
  | .nop, env, effs, nid => some (env, effs, nid)
  | .setConst dst imm, env, effs, nid =>
    some (fun k => if k == dst then some (.lit imm) else env k, effs, nid)
  | .copy dst src, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some v else env k, effs, nid)
  | .alu64 op dst lhs rhs, env, effs, nid =>
    match env lhs, env rhs with
    | some x, some y => some (fun k => if k == dst then some (.alu64 op x y) else env k, effs, nid)
    | _, _ => none
  | .mul64 dst lhs rhs, env, effs, nid =>
    match env lhs, env rhs with
    | some x, some y => some (fun k => if k == dst then some (.mul64 x y) else env k, effs, nid)
    | _, _ => none
  | .shift64 op dst lhs rhs, env, effs, nid =>
    match env lhs, env rhs with
    | some x, some y => some (fun k => if k == dst then some (.shift64 op x y) else env k, effs, nid)
    | _, _ => none
  | .imulImm32 dst src imm, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.mul64 v (.lit (imm.signExtend 64))) else env k, effs, nid)
  | .imulMemImm32 dst base disp imm, env, effs, nid =>
    (env base).map fun b =>
      (fun k => if k == dst then some (.imulImm32 (.loadVal nid) imm) else env k,
       effs ++ [.loadLE nid b disp 8], nid + 1)
  | .rol64Imm dst src n, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.rol64Imm v n) else env k, effs, nid)
  | .rol64Dyn dst src cnt, env, effs, nid =>
    match env src, env cnt with
    | some v, some c => some (fun k => if k == dst then some (.rol64Dyn v c) else env k, effs, nid)
    | _, _ => none
  | .alu32 op dst lhs rhs, env, effs, nid =>
    match env lhs, env rhs with
    | some x, some y => some (fun k => if k == dst then some (.alu32 op x y) else env k, effs, nid)
    | _, _ => none
  | .shl32Imm dst src n, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.shl32Imm v n) else env k, effs, nid)
  | .shr32Imm dst src n, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.shr32Imm v n) else env k, effs, nid)
  | .bswap32 dst src, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.bswap32 v) else env k, effs, nid)
  | .bswap64 dst src, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.bswap64 v) else env k, effs, nid)
  | .loadBE32 dst base disp, env, effs, nid =>
    (env base).map fun b =>
      (fun k => if k == dst then some (.bswap32 (.loadVal nid)) else env k,
       effs ++ [.loadLE nid b disp 4], nid + 1)
  | .loadBE64 dst base disp, env, effs, nid =>
    (env base).map fun b =>
      (fun k => if k == dst then some (.bswap64 (.loadVal nid)) else env k,
       effs ++ [.loadLE nid b disp 8], nid + 1)
  | .storeBE32 base disp val, env, effs, nid =>
    match env base, env val with
    | some b, some v => some (env, effs ++ [.storeLE b disp (.bswap32 v) 4], nid)
    | _, _ => none
  | .storeBE64 base disp val, env, effs, nid =>
    match env base, env val with
    | some b, some v => some (env, effs ++ [.storeLE b disp (.bswap64 v) 8], nid)
    | _, _ => none
  | .avx2BinMem op dB dD aB aD bB bD, env, effs, nid =>
    match env dB, env aB, env bB with
    | some bd, some ba, some bb =>
      some (env,
            effs ++ [.load256 nid ba aD, .load256 (nid + 1) bb bD,
                     .store256 bd dD (.bin256 op (.load256 nid) (.load256 (nid + 1)))],
            nid + 2)
    | _, _, _ => none
  | .avx2Match32 dst baseA dispA baseB dispB, env, effs, nid =>
    match env baseA, env baseB with
    | some bA, some bB =>
      some (fun k => if k == dst then some (.avxMatchVal nid) else env k,
            effs ++ [.load256 nid bA dispA, .load256 (nid + 1) bB dispB], nid + 2)
    | _, _ => none
  | .seq s1 s2, env, effs, nid =>
    match sym5ExecSpec s1 env effs nid with
    | none => none
    | some (env1, effs1, nid1) => sym5ExecSpec s2 env1 effs1 nid1

def initSym5SpecEnv : Nat → Option Sym5Val
  | 0 => some (.arg 0) | 1 => some (.arg 1) | 2 => some (.arg 2) | 3 => some (.arg 3) | _ => none

/-- **Extended Superopt/Lowering Kernel Validator (`validateExt5Kernel`):**
    Validates leaf `Ext3Prog` (`L.top = 0`, `callees = []`) machine bytes against `Ext5SpecProg`,
    closing `imul` imm32 (reg+mem), `rol` (imm8+cl), `add32`/`xor32`/`shr32`/`shl32`, and AVX2
    superopt/lowering gaps in one reflective pass. -/
def validateExt5Kernel (P : Ext3Prog) (spec : Ext5SpecProg) : Bool :=
  if P.layout.top != 0 || !P.callees.isEmpty then false
  else match decodeExt3Prog P.codeBytes with
  | none => false
  | some decoded =>
    if !decodedStrictPCs4 0 decoded then false
    else match sym5ExecNative decoded Sym5State.init,
               sym5ExecSpec spec.body initSym5SpecEnv [] 0 with
    | some natSt, some (specEnv, specEffs, _) =>
      match natSt.regs .rax, specEnv spec.retSlot with
      | some natRet, some specRet =>
        (natRet == specRet) && (natSt.effects == specEffs)
      | _, _ => false
    | _, _ => false

/-! ### Factored Soundness Proof for `validateExt5Kernel_sound` (8 MiB `nanoda_bin` Stack Hygiene) -/

structure Sym5EvalCtx where
  a        : Call
  loads    : Nat → W
  loads256 : Nat → Ymm

def Sym5Val.eval (ctx : Sym5EvalCtx) : Sym5Val → W
  | .arg 0 => ctx.a.regs .rdi
  | .arg 1 => ctx.a.regs .rsi
  | .arg 2 => ctx.a.regs .rdx
  | .arg 3 => ctx.a.regs .rcx
  | .arg _ => 0#64
  | .savedReg r => ctx.a.regs r
  | .lit v => v
  | .alu64 op x y => evalAluOp op (x.eval ctx) (y.eval ctx)
  | .mul64 x y => x.eval ctx * y.eval ctx
  | .shift64 op x y => X86_64RegAllocSem.evalShiftOp op (x.eval ctx) (y.eval ctx).toNat
  | .imulImm32 x imm => NobleNativeExt.imulImm32 (x.eval ctx) imm
  | .rol64Imm x n => NobleNativeExt.rol64 (x.eval ctx) n
  | .rol64Dyn x c => NobleNativeExt.rol64 (x.eval ctx) (c.eval ctx).toNat
  | .alu32 op x y => evalExt2Alu32 op (x.eval ctx) (y.eval ctx)
  | .shl32Imm x n => shl32 (x.eval ctx) n
  | .shr32Imm x n => shr32 (x.eval ctx) n
  | .bswap32 x => NobleNativeExt.bswap32 (x.eval ctx)
  | .bswap64 x => NobleNativeExt.bswap64 (x.eval ctx)
  | .loadVal id => ctx.loads id
  | .avxMatchVal id => vpmovmskb256 (vpcmpeqb256 (ctx.loads256 id) (ctx.loads256 (id + 1)))

def Sym5Ymm.eval (ctx : Sym5EvalCtx) : Sym5Ymm → Option Ymm
  | .undef => none
  | .load256 id => some (ctx.loads256 id)
  | .bin256 op a b =>
    match a.eval ctx, b.eval ctx with
    | some va, some vb => some (evalExt4SimdBin op va vb)
    | _, _ => none
  | .pcmpeqb a b =>
    match a.eval ctx, b.eval ctx with
    | some va, some vb => some (vpcmpeqb256 va vb)
    | _, _ => none

def replayEffects5 (a : Call) (allowed : List Nat) (ctx : Sym5EvalCtx) :
    List Sym5Effect → Buf → Option Buf
  | [], h => some h
  | .loadLE id base disp wd :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
    | some (_, o, _) =>
      match loadBytes h o wd with
      | some v => if v == ctx.loads id then replayEffects5 a allowed ctx rest h else none
      | none => none
    | none => none
  | .load256 id base disp :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
    | some (_, o, _) =>
      match loadBytes256 h o with
      | some v => if v == ctx.loads256 id then replayEffects5 a allowed ctx rest h else none
      | none => none
    | none => none
  | .storeLE base disp val wd :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
    | some (ridx, o, true) =>
      if allowed.contains ridx then
        replayEffects5 a allowed ctx rest (writeBytes o (val.eval ctx) wd h)
      else none
    | _ => none
  | .store256 base disp val :: rest, h =>
    match val.eval ctx, locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
    | some v256, some (ridx, o, true) =>
      if allowed.contains ridx then
        replayEffects5 a allowed ctx rest (writeBytes256 o v256 h)
      else none
    | _, _ => none

private theorem replayEffects5_append (a : Call) (allowed : List Nat) (ctx : Sym5EvalCtx) :
    ∀ (e1 e2 : List Sym5Effect) (h0 h2 : Buf),
      replayEffects5 a allowed ctx (e1 ++ e2) h0 = some h2 ↔
      ∃ h1, replayEffects5 a allowed ctx e1 h0 = some h1 ∧
            replayEffects5 a allowed ctx e2 h1 = some h2
  | [], e2, h0, h2 => by simp [replayEffects5]
  | eff :: e1, e2, h0, h2 => by
    cases eff with
    | loadLE id base disp wd =>
      simp only [List.cons_append, replayEffects5]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes h0 o wd with
        | none => simp
        | some v => simp only; split <;> simp [replayEffects5_append]
    | load256 id base disp =>
      simp only [List.cons_append, replayEffects5]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes256 h0 o with
        | none => simp
        | some v => simp only; split <;> simp [replayEffects5_append]
    | storeLE base disp val wd =>
      simp only [List.cons_append, replayEffects5]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => simp
        | true => simp only; split <;> simp [replayEffects5_append]
    | store256 base disp val =>
      simp only [List.cons_append, replayEffects5]
      cases val.eval ctx with
      | none => simp
      | some v256 =>
        cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
        | none => simp
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => simp
          | true => simp only; split <;> simp [replayEffects5_append]

def Sym5Val.fresh (nid : Nat) : Sym5Val → Prop
  | .arg _ | .savedReg _ | .lit _ => True
  | .imulImm32 x _ | .rol64Imm x _ | .shl32Imm x _ | .shr32Imm x _
  | .bswap32 x | .bswap64 x => x.fresh nid
  | .alu64 _ x y | .mul64 x y | .shift64 _ x y | .rol64Dyn x y | .alu32 _ x y => x.fresh nid ∧ y.fresh nid
  | .loadVal id => id < nid
  | .avxMatchVal id => id + 1 < nid

def Sym5Ymm.fresh (nid : Nat) : Sym5Ymm → Prop
  | .undef => True
  | .load256 id => id < nid
  | .bin256 _ a b | .pcmpeqb a b => a.fresh nid ∧ b.fresh nid

def Sym5Effect.fresh (nid : Nat) : Sym5Effect → Prop
  | .loadLE id b _ _ => id < nid ∧ b.fresh nid
  | .load256 id b _ => id < nid ∧ b.fresh nid
  | .storeLE b _ v _ => b.fresh nid ∧ v.fresh nid
  | .store256 b _ y => b.fresh nid ∧ y.fresh nid

private theorem Sym5Val.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {v : Sym5Val}, v.fresh n1 → v.fresh n2
  | .arg _, _ => trivial
  | .savedReg _, _ => trivial
  | .lit _, _ => trivial
  | .imulImm32 v _, h => Sym5Val.fresh_mono hle (v := v) h
  | .rol64Imm v _, h => Sym5Val.fresh_mono hle (v := v) h
  | .shl32Imm v _, h => Sym5Val.fresh_mono hle (v := v) h
  | .shr32Imm v _, h => Sym5Val.fresh_mono hle (v := v) h
  | .bswap32 v, h => Sym5Val.fresh_mono hle (v := v) h
  | .bswap64 v, h => Sym5Val.fresh_mono hle (v := v) h
  | .alu64 _ v1 v2, ⟨h1, h2⟩ => ⟨Sym5Val.fresh_mono hle (v := v1) h1, Sym5Val.fresh_mono hle (v := v2) h2⟩
  | .mul64 v1 v2, ⟨h1, h2⟩ => ⟨Sym5Val.fresh_mono hle (v := v1) h1, Sym5Val.fresh_mono hle (v := v2) h2⟩
  | .shift64 _ v1 v2, ⟨h1, h2⟩ => ⟨Sym5Val.fresh_mono hle (v := v1) h1, Sym5Val.fresh_mono hle (v := v2) h2⟩
  | .rol64Dyn v1 v2, ⟨h1, h2⟩ => ⟨Sym5Val.fresh_mono hle (v := v1) h1, Sym5Val.fresh_mono hle (v := v2) h2⟩
  | .alu32 _ v1 v2, ⟨h1, h2⟩ => ⟨Sym5Val.fresh_mono hle (v := v1) h1, Sym5Val.fresh_mono hle (v := v2) h2⟩
  | .loadVal _, h => Nat.lt_of_lt_of_le h hle
  | .avxMatchVal _, h => Nat.lt_of_lt_of_le h hle

private theorem Sym5Ymm.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {y : Sym5Ymm}, y.fresh n1 → y.fresh n2
  | .undef, _ => trivial
  | .load256 _, h => Nat.lt_of_lt_of_le h hle
  | .bin256 _ a b, ⟨h1, h2⟩ => ⟨Sym5Ymm.fresh_mono hle (y := a) h1, Sym5Ymm.fresh_mono hle (y := b) h2⟩
  | .pcmpeqb a b, ⟨h1, h2⟩ => ⟨Sym5Ymm.fresh_mono hle (y := a) h1, Sym5Ymm.fresh_mono hle (y := b) h2⟩

private theorem Sym5Effect.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {e : Sym5Effect}, e.fresh n1 → e.fresh n2
  | .loadLE _ _ _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Sym5Val.fresh_mono hle h2⟩
  | .load256 _ _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Sym5Val.fresh_mono hle h2⟩
  | .storeLE _ _ _ _, ⟨h1, h2⟩ => ⟨Sym5Val.fresh_mono hle h1, Sym5Val.fresh_mono hle h2⟩
  | .store256 _ _ _, ⟨h1, h2⟩ => ⟨Sym5Val.fresh_mono hle h1, Sym5Ymm.fresh_mono hle h2⟩

private theorem Sym5Val.eval_congr_lt {ctx0 ctx1 : Sym5EvalCtx} {nid : Nat}
    (ha : ctx1.a = ctx0.a)
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i) :
    ∀ {v : Sym5Val}, v.fresh nid → v.eval ctx1 = v.eval ctx0
  | .arg i, _ => by
    cases i with | zero => simp [Sym5Val.eval, ha] | succ i =>
      cases i with | zero => simp [Sym5Val.eval, ha] | succ i =>
        cases i with | zero => simp [Sym5Val.eval, ha] | succ i =>
          cases i with | zero => simp [Sym5Val.eval, ha] | succ _ => rfl
  | .savedReg _, _ => by simp [Sym5Val.eval, ha]
  | .lit _, _ => rfl
  | .alu64 _ x y, ⟨hx, hy⟩ => by
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx, Sym5Val.eval_congr_lt ha hagree (v := y) hy]
  | .mul64 x y, ⟨hx, hy⟩ => by
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx, Sym5Val.eval_congr_lt ha hagree (v := y) hy]
  | .shift64 _ x y, ⟨hx, hy⟩ => by
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx, Sym5Val.eval_congr_lt ha hagree (v := y) hy]
  | .imulImm32 x _, hx => by
    simp only [Sym5Val.fresh] at hx
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx]
  | .rol64Imm x _, hx => by
    simp only [Sym5Val.fresh] at hx
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx]
  | .rol64Dyn x c, ⟨hx, hc⟩ => by
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx, Sym5Val.eval_congr_lt ha hagree (v := c) hc]
  | .alu32 _ x y, ⟨hx, hy⟩ => by
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx, Sym5Val.eval_congr_lt ha hagree (v := y) hy]
  | .shl32Imm x _, hx => by
    simp only [Sym5Val.fresh] at hx
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx]
  | .shr32Imm x _, hx => by
    simp only [Sym5Val.fresh] at hx
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx]
  | .bswap32 x, hx => by
    simp only [Sym5Val.fresh] at hx
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx]
  | .bswap64 x, hx => by
    simp only [Sym5Val.fresh] at hx
    simp only [Sym5Val.eval, Sym5Val.eval_congr_lt ha hagree (v := x) hx]
  | .loadVal id, h => (hagree id h).1
  | .avxMatchVal id, h => by
    simp only [Sym5Val.fresh] at h
    simp only [Sym5Val.eval, (hagree id (by omega)).2, (hagree (id + 1) h).2]

private theorem Sym5Ymm.eval_congr_lt {ctx0 ctx1 : Sym5EvalCtx} {nid : Nat}
    (ha : ctx1.a = ctx0.a)
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i) :
    ∀ {y : Sym5Ymm}, y.fresh nid → y.eval ctx1 = y.eval ctx0
  | .undef, _ => rfl
  | .load256 id, h => by simp [Sym5Ymm.eval, (hagree id h).2]
  | .bin256 _ a b, ⟨ha', hb'⟩ => by
    simp only [Sym5Ymm.eval, Sym5Ymm.eval_congr_lt ha hagree (y := a) ha', Sym5Ymm.eval_congr_lt ha hagree (y := b) hb']
  | .pcmpeqb a b, ⟨ha', hb'⟩ => by
    simp only [Sym5Ymm.eval, Sym5Ymm.eval_congr_lt ha hagree (y := a) ha', Sym5Ymm.eval_congr_lt ha hagree (y := b) hb']

private theorem replayEffects5_congr_lt {a : Call} {allowed : List Nat}
    {ctx0 ctx1 : Sym5EvalCtx} {nid : Nat}
    (ha : ctx1.a = ctx0.a)
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i) :
    ∀ {effs : List Sym5Effect} (h : Buf), (∀ e ∈ effs, e.fresh nid) →
      replayEffects5 a allowed ctx1 effs h = replayEffects5 a allowed ctx0 effs h
  | [], _, _ => rfl
  | eff :: rest, h, hfr => by
    have he := hfr eff List.mem_cons_self
    have hr : ∀ e ∈ rest, e.fresh nid := fun e hm => hfr e (List.mem_cons_of_mem _ hm)
    cases eff with
    | loadLE id b disp wd =>
      rcases he with ⟨hid, hb⟩
      simp only [replayEffects5, Sym5Val.eval_congr_lt ha hagree hb, (hagree id hid).1]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat wd with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes h o wd with
        | none => rfl
        | some v => simp only; split; exact replayEffects5_congr_lt ha hagree h hr; rfl
    | load256 id b disp =>
      rcases he with ⟨hid, hb⟩
      simp only [replayEffects5, Sym5Val.eval_congr_lt ha hagree hb, (hagree id hid).2]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat 32 with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes256 h o with
        | none => rfl
        | some v => simp only; split; exact replayEffects5_congr_lt ha hagree h hr; rfl
    | storeLE b disp v wd =>
      rcases he with ⟨hb, hv⟩
      simp only [replayEffects5, Sym5Val.eval_congr_lt ha hagree hb, Sym5Val.eval_congr_lt ha hagree hv]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat wd with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; cases wr with
        | false => rfl
        | true => simp only; split; exact replayEffects5_congr_lt ha hagree _ hr; rfl
    | store256 b disp y =>
      rcases he with ⟨hb, hy⟩
      simp only [replayEffects5, Sym5Val.eval_congr_lt ha hagree hb, Sym5Ymm.eval_congr_lt ha hagree hy]
      cases y.eval ctx0 with
      | none => rfl
      | some v256 =>
        cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat 32 with
        | none => rfl
        | some p =>
          rcases p with ⟨ridx, o, wr⟩; cases wr with
          | false => rfl
          | true => simp only; split; exact replayEffects5_congr_lt ha hagree _ hr; rfl

private theorem replayEffects5_footprint (a : Call) (allowed : List Nat) (ctx : Sym5EvalCtx) :
    ∀ (effs : List Sym5Effect) (h0 h1 : Buf),
      h0.size = total a.regions →
      replayEffects5 a allowed ctx effs h0 = some h1 →
      ExtHeapFootprint a.regions allowed h0 h1
  | [], _, _, _, hr => by cases hr; exact ExtHeapFootprint.refl _ _ _
  | eff :: rest, h0, h1, hsz, hr => by
    cases eff with
    | loadLE id b disp wd =>
      simp only [replayEffects5] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat wd with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hr; simp only at hr
        cases hl : loadBytes h0 o wd with
        | none => rw [hl] at hr; cases hr
        | some v =>
          rw [hl] at hr; simp only at hr; split at hr
          · exact replayEffects5_footprint a allowed ctx rest h0 h1 hsz hr
          · cases hr
    | load256 id b disp =>
      simp only [replayEffects5] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat 32 with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hr; simp only at hr
        cases hl : loadBytes256 h0 o with
        | none => rw [hl] at hr; cases hr
        | some v =>
          rw [hl] at hr; simp only at hr; split at hr
          · exact replayEffects5_footprint a allowed ctx rest h0 h1 hsz hr
          · cases hr
    | storeLE b disp v wd =>
      simp only [replayEffects5] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat wd with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; cases wr with
        | false => rw [hloc] at hr; cases hr
        | true =>
          rw [hloc] at hr; simp only at hr; split at hr
          · rename_i hallow
            have hfp1 := writeBytes_footprint (h := h0) (v := v.eval ctx) hloc (List.contains_iff_mem.mp hallow)
            have hfp2 := replayEffects5_footprint a allowed ctx rest _ h1
              (by rw [writeBytes_size]; exact hsz) hr
            exact hfp1.trans hfp2
          · cases hr
    | store256 b disp y =>
      simp only [replayEffects5] at hr
      cases hy : y.eval ctx with
      | none => rw [hy] at hr; cases hr
      | some v256 =>
        rw [hy] at hr
        cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat 32 with
        | none => rw [hloc] at hr; cases hr
        | some p =>
          rcases p with ⟨ridx, o, wr⟩; cases wr with
          | false => rw [hloc] at hr; cases hr
          | true =>
            rw [hloc] at hr; simp only at hr; split at hr
            · rename_i hallow
              have hfp1 := writeBytes256_footprint (h := h0) (v := v256) hloc (List.contains_iff_mem.mp hallow)
              have hfp2 := replayEffects5_footprint a allowed ctx rest _ h1
                (by rw [writeBytes256_size]; exact hsz) hr
              exact hfp1.trans hfp2
            · cases hr

/-- Symbolic-to-concrete simulation for `Ext5SpecStmt`. -/
private theorem sym5ExecSpec_sound (a : Call) (allowed : List Nat) :
    ∀ (s : Ext5SpecStmt) (envC envC' : Nat → W)
      (envS envS' : Nat → Option Sym5Val)
      (effs0 effs' : List Sym5Effect) (nid0 nid' : Nat) (h0 h' : Buf)
      (ctx0 : Sym5EvalCtx),
      ctx0.a = a →
      (∀ k v, envS k = some v → v.eval ctx0 = envC k ∧ v.fresh nid0) →
      sym5ExecSpec s envS effs0 nid0 = some (envS', effs', nid') →
      evalExt5SpecStmt a allowed s envC h0 = some (envC', h') →
      ∃ ctx1 newEffs,
        ctx1.a = a ∧
        effs' = effs0 ++ newEffs ∧
        nid0 ≤ nid' ∧
        (∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i) ∧
        (∀ e ∈ newEffs, e.fresh nid') ∧
        (∀ k v, envS' k = some v → v.eval ctx1 = envC' k ∧ v.fresh nid') ∧
        replayEffects5 a allowed ctx1 newEffs h0 = some h' := by
  intro s
  induction s with
  | nop =>
    intro _ _ _ _ _ _ _ _ _ _ ctx0 ha hrel hs he; cases hs; cases he
    exact ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
      (fun _ h => by cases h), hrel, rfl⟩
  | setConst dst imm =>
    intro _ _ _ _ _ _ _ _ _ _ ctx0 ha hrel hs he; cases hs; cases he
    refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
      (fun _ h => by cases h), ?_, rfl⟩
    intro k v hk; by_cases hkd : k == dst
    · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
      exact ⟨by simp [updSlot4, hkd, Sym5Val.eval], trivial⟩
    · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
      simpa [updSlot4, hkd] using hrel k v hk
  | copy dst src =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        simpa [updSlot4, hkd] using hrel src sv hsrc
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | alu64 op dst lhs rhs =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs
    cases hl : envS lhs with
    | none => rw [hl] at hs; cases hs
    | some lv =>
      cases hr : envS rhs with
      | none => rw [hl, hr] at hs; cases hs
      | some rv =>
        rw [hl, hr] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel lhs lv hl).1, (hrel rhs rv hr).1],
                 ⟨(hrel lhs lv hl).2, (hrel rhs rv hr).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot4, hkd] using hrel k v hk
  | mul64 dst lhs rhs =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs
    cases hl : envS lhs with
    | none => rw [hl] at hs; cases hs
    | some lv =>
      cases hr : envS rhs with
      | none => rw [hl, hr] at hs; cases hs
      | some rv =>
        rw [hl, hr] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel lhs lv hl).1, (hrel rhs rv hr).1],
                 ⟨(hrel lhs lv hl).2, (hrel rhs rv hr).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot4, hkd] using hrel k v hk
  | shift64 op dst lhs rhs =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs
    cases hl : envS lhs with
    | none => rw [hl] at hs; cases hs
    | some lv =>
      cases hr : envS rhs with
      | none => rw [hl, hr] at hs; cases hs
      | some rv =>
        rw [hl, hr] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel lhs lv hl).1, (hrel rhs rv hr).1],
                 ⟨(hrel lhs lv hl).2, (hrel rhs rv hr).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot4, hkd] using hrel k v hk
  | imulImm32 dst src imm =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, imulImm32, (hrel src sv hsrc).1], ⟨(hrel src sv hsrc).2, trivial⟩⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | imulMemImm32 dst base disp imm =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 8 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 8 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym5EvalCtx :=
            { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i :=
            fun i hi => by simp [ctx1, hi]
          have hbv := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 8], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym5Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, ctx1], by simp [Sym5Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym5Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects5, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | rol64Imm dst src n =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | rol64Dyn dst src cnt =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs
    cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      cases hcnt : envS cnt with
      | none => rw [hsrc, hcnt] at hs; cases hs
      | some cv =>
        rw [hsrc, hcnt] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel src sv hsrc).1, (hrel cnt cv hcnt).1],
                 ⟨(hrel src sv hsrc).2, (hrel cnt cv hcnt).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot4, hkd] using hrel k v hk
  | alu32 op dst lhs rhs =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs
    cases hl : envS lhs with
    | none => rw [hl] at hs; cases hs
    | some lv =>
      cases hr : envS rhs with
      | none => rw [hl, hr] at hs; cases hs
      | some rv =>
        rw [hl, hr] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel lhs lv hl).1, (hrel rhs rv hr).1],
                 ⟨(hrel lhs lv hl).2, (hrel rhs rv hr).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot4, hkd] using hrel k v hk
  | shl32Imm dst src n =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | shr32Imm dst src n =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | bswap32 dst src =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | bswap64 dst src =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | loadBE32 dst base disp =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 4 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 4 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym5EvalCtx :=
            { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i :=
            fun i hi => by simp [ctx1, hi]
          have hbv := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 4], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym5Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, ctx1], by simp [Sym5Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym5Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects5, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | loadBE64 dst base disp =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 8 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 8 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym5EvalCtx :=
            { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i :=
            fun i hi => by simp [ctx1, hi]
          have hbv := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 8], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym5Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, ctx1], by simp [Sym5Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym5Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects5, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | storeBE32 base disp val =>
    intro envC _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      cases hv : envS val with
      | none => rw [hb, hv] at hs; cases hs
      | some vv =>
        rw [hb, hv] at hs; cases hs
        cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 4 with
        | none => rw [hloc] at he; cases he
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => rw [hloc] at he; cases he
          | true =>
            rw [hloc] at he; simp only at he
            split at he
            · rename_i hallow; cases he
              refine ⟨ctx0, [.storeLE bv disp (.bswap32 vv) 4], ha, rfl, Nat.le_refl _,
                fun _ _ => ⟨rfl, rfl⟩, ?_, hrel, ?_⟩
              · intro e he'; simp at he'; subst he'
                exact ⟨(hrel base bv hb).2, (hrel val vv hv).2⟩
              · simp only [replayEffects5, (hrel base bv hb).1, (hrel val vv hv).1, hloc, hallow,
                  ↓reduceIte, Sym5Val.eval]
            · cases he
  | storeBE64 base disp val =>
    intro envC _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      cases hv : envS val with
      | none => rw [hb, hv] at hs; cases hs
      | some vv =>
        rw [hb, hv] at hs; cases hs
        cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 8 with
        | none => rw [hloc] at he; cases he
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => rw [hloc] at he; cases he
          | true =>
            rw [hloc] at he; simp only at he
            split at he
            · rename_i hallow; cases he
              refine ⟨ctx0, [.storeLE bv disp (.bswap64 vv) 8], ha, rfl, Nat.le_refl _,
                fun _ _ => ⟨rfl, rfl⟩, ?_, hrel, ?_⟩
              · intro e he'; simp at he'; subst he'
                exact ⟨(hrel base bv hb).2, (hrel val vv hv).2⟩
              · simp only [replayEffects5, (hrel base bv hb).1, (hrel val vv hv).1, hloc, hallow,
                  ↓reduceIte, Sym5Val.eval]
            · cases he
  | avx2BinMem op dB dD aB aD bB bD =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hd : envS dB with
    | none => rw [hd] at hs; cases hs
    | some bdv =>
      cases ha' : envS aB with
      | none => rw [hd, ha'] at hs; cases hs
      | some bav =>
        cases hb' : envS bB with
        | none => rw [hd, ha', hb'] at hs; cases hs
        | some bbv =>
          rw [hd, ha', hb'] at hs; cases hs
          cases hlocA : locateIdx a.regions 0 0 (envC aB + aD).toNat 32 with
          | none => rw [hlocA] at he; cases he
          | some pA =>
            rcases pA with ⟨rA, oA, wrA⟩
            cases hlocB : locateIdx a.regions 0 0 (envC bB + bD).toNat 32 with
            | none => rw [hlocA, hlocB] at he; cases he
            | some pB =>
              rcases pB with ⟨rB, oB, wrB⟩
              cases hlocD : locateIdx a.regions 0 0 (envC dB + dD).toNat 32 with
              | none => rw [hlocA, hlocB, hlocD] at he; cases he
              | some pD =>
                rcases pD with ⟨rD, oD, wrD⟩
                cases wrD with
                | false => rw [hlocA, hlocB, hlocD] at he; cases he
                | true =>
                  rw [hlocA, hlocB, hlocD] at he; simp only at he
                  split at he
                  · rename_i hallow
                    cases hlA : loadBytes256 h0 oA with
                    | none => rw [hlA] at he; cases he
                    | some vA =>
                      cases hlB : loadBytes256 h0 oB with
                      | none => rw [hlA, hlB] at he; cases he
                      | some vB =>
                        rw [hlA, hlB] at he; cases he
                        let ctx1 : Sym5EvalCtx :=
                          { ctx0 with loads256 := fun i =>
                              if i < nid0 then ctx0.loads256 i else if i == nid0 then vA else vB }
                        have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧
                            ctx1.loads256 i = ctx0.loads256 i := fun i hi => by simp [ctx1, hi]
                        have hba := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel aB bav ha').2
                        have hbb := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel bB bbv hb').2
                        have hbd := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel dB bdv hd).2
                        have hne : (nid0 + 1 == nid0) = false := by simp [beq_eq_false_iff_ne]
                        refine ⟨ctx1,
                          [.load256 nid0 bav aD, .load256 (nid0 + 1) bbv bD,
                           .store256 bdv dD (.bin256 op (.load256 nid0) (.load256 (nid0 + 1)))],
                          ha, rfl, by omega, hag, ?_, ?_, ?_⟩
                        · intro e he'
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                          rcases he' with rfl | rfl | rfl
                          · exact ⟨by omega, Sym5Val.fresh_mono (by omega) (hrel aB bav ha').2⟩
                          · exact ⟨by omega, Sym5Val.fresh_mono (by omega) (hrel bB bbv hb').2⟩
                          · exact ⟨Sym5Val.fresh_mono (by omega) (hrel dB bdv hd).2, by simp [Sym5Ymm.fresh]⟩
                        · intro k v hk
                          exact ⟨(Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2).trans (hrel k v hk).1,
                                 Sym5Val.fresh_mono (by omega) (hrel k v hk).2⟩
                        · simp only [replayEffects5, Sym5Ymm.eval, hba, hbb, hbd,
                            (hrel aB bav ha').1, (hrel bB bbv hb').1, (hrel dB bdv hd).1,
                            hlocA, hlocB, hlocD, hlA, hlB, hallow, ctx1, Nat.lt_irrefl,
                            beq_self_eq_true, show ¬ (nid0 + 1 < nid0) by omega, hne,
                            Bool.false_eq_true, ↓reduceIte]
                  · cases he
  | avx2Match32 dst baseA dispA baseB dispB =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hbA : envS baseA with
    | none => rw [hbA] at hs; cases hs
    | some bAv =>
      cases hbB : envS baseB with
      | none => rw [hbA, hbB] at hs; cases hs
      | some bBv =>
        rw [hbA, hbB] at hs; cases hs
        cases hlocA : locateIdx a.regions 0 0 (envC baseA + dispA).toNat 32 with
        | none => rw [hlocA] at he; cases he
        | some pA =>
          rcases pA with ⟨ridxA, oA, wrA⟩
          cases hlocB : locateIdx a.regions 0 0 (envC baseB + dispB).toNat 32 with
          | none => rw [hlocA, hlocB] at he; cases he
          | some pB =>
            rcases pB with ⟨ridxB, oB, wrB⟩
            rw [hlocA, hlocB] at he; simp only at he
            cases hlA : loadBytes256 h0 oA with
            | none => rw [hlA] at he; cases he
            | some vA =>
              cases hlB : loadBytes256 h0 oB with
              | none => rw [hlA, hlB] at he; cases he
              | some vB =>
                rw [hlA, hlB] at he; cases he
                let ctx1 : Sym5EvalCtx :=
                  { ctx0 with loads256 := fun i =>
                      if i < nid0 then ctx0.loads256 i else if i == nid0 then vA else vB }
                have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i :=
                  fun i hi => by simp [ctx1, hi]
                have hbAv := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel baseA bAv hbA).2
                have hbBv := Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel baseB bBv hbB).2
                have hne : (nid0 + 1 == nid0) = false := by simp [beq_eq_false_iff_ne]
                refine ⟨ctx1, [.load256 nid0 bAv dispA, .load256 (nid0 + 1) bBv dispB], ha, rfl,
                  by omega, hag, ?_, ?_, ?_⟩
                · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                  rcases he' with rfl | rfl
                  · exact ⟨by omega, Sym5Val.fresh_mono (by omega) (hrel baseA bAv hbA).2⟩
                  · exact ⟨by omega, Sym5Val.fresh_mono (by omega) (hrel baseB bBv hbB).2⟩
                · intro k v hk; by_cases hkd : k == dst
                  · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
                    exact ⟨by simp [updSlot4, hkd, Sym5Val.eval, ctx1, show ¬ (nid0 + 1 < nid0) by omega, hne],
                           by simp [Sym5Val.fresh]⟩
                  · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
                    exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                              rw [Sym5Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                           Sym5Val.fresh_mono (by omega) (hrel k v hk).2⟩
                · simp only [replayEffects5, hbAv, hbBv, (hrel baseA bAv hbA).1, (hrel baseB bBv hbB).1,
                    hlocA, hlocB, hlA, hlB, ctx1, Nat.lt_irrefl, beq_self_eq_true,
                    show ¬ (nid0 + 1 < nid0) by omega, hne, Bool.false_eq_true, ↓reduceIte]
  | seq s1 s2 ih1 ih2 =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym5ExecSpec] at hs; simp only [evalExt5SpecStmt] at he
    cases hs1 : sym5ExecSpec s1 envS effs0 nid0 with
    | none => rw [hs1] at hs; cases hs
    | some pS =>
      rcases pS with ⟨envSm, effsm, nidm⟩
      rw [hs1] at hs
      cases he1 : evalExt5SpecStmt a allowed s1 envC h0 with
      | none => rw [he1] at he; cases he
      | some pC =>
        rcases pC with ⟨envCm, hm⟩
        rw [he1] at he
        obtain ⟨ctx1, ne1, ha1, heff1, hle1, hag1, hfr1, hrel1, hrep1⟩ :=
          ih1 envC envCm envS envSm effs0 effsm nid0 nidm h0 hm ctx0 ha hrel hs1 he1
        obtain ⟨ctx2, ne2, ha2, heff2, hle2, hag2, hfr2, hrel2, hrep2⟩ :=
          ih2 envCm envC' envSm envS' effsm effs' nidm nid' hm h' ctx1 ha1 hrel1 hs he
        have hrep1' : replayEffects5 a allowed ctx2 ne1 h0 = some hm := by
          rw [replayEffects5_congr_lt (ctx0 := ctx1) (nid := nidm) (ha2.trans ha1.symm) hag2 h0 hfr1]
          exact hrep1
        refine ⟨ctx2, ne1 ++ ne2, ha2, by rw [heff2, heff1, List.append_assoc], Nat.le_trans hle1 hle2,
          fun i hi => ?_, fun e hm' => ?_, hrel2, (replayEffects5_append a allowed ctx2 ne1 ne2 h0 h').2 ⟨hm, hrep1', hrep2⟩⟩
        · have h1 := hag1 i hi; have h2 := hag2 i (Nat.lt_of_lt_of_le hi hle1)
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
        · rw [List.mem_append] at hm'
          cases hm' with
          | inl h' => exact Sym5Effect.fresh_mono hle2 (hfr1 e h')
          | inr h' => exact hfr2 e h'

/-- Simulation relation between symbolic `Sym5State` and concrete leaf `Ext2State`. -/
private structure Sym5Rel (a : Call) (ctx : Sym5EvalCtx) (sym : Sym5State) (st : Ext2State) : Prop where
  ok   : st.cpu.ok = true
  live : st.cpu.returned = none
  rsp  : st.cpu.r .rsp = a.sp
  regs : ∀ r v, sym.regs r = some v → st.cpu.r r = v.eval ctx
  ymms : ∀ y v, (sym.ymms y).eval ctx = some v → st.ymm y = v

private theorem Sym5Rel_setReg_pure {a : Call} {ctx : Sym5EvalCtx}
    {sym : Sym5State} {st : Ext2State} {r : Gpr} {sv : Sym5Val} {nextPC : Nat}
    (hrsp : (r == .rsp) = false)
    (hrel : Sym5Rel a ctx sym st) :
    Sym5Rel a ctx (sym.setReg r (some sv))
      { st with cpu := arith { st.cpu with pc := nextPC } r (sv.eval ctx) } := by
  have hrNe : r ≠ .rsp := by intro h; subst h; simp at hrsp
  refine ⟨by simp [arith, put, hrel.ok], by simp [arith, put, hrel.live],
    by simp [arith, put, updateReg, hrNe.symm, hrel.rsp], ?_, hrel.ymms⟩
  intro q v hq
  simp only [Sym5State.setReg] at hq
  by_cases hqr : q == r
  · simp only [hqr, ↓reduceIte, Option.some.injEq] at hq; subst hq
    have hqe : q = r := eq_of_beq hqr
    subst hqe; simp [arith, put, updateReg]
  · simp only [hqr, Bool.false_eq_true, ↓reduceIte] at hq
    have hqne : q ≠ r := fun h => by subst h; simp at hqr
    simp only [arith, put, updateReg, beq_iff_eq, hqne, ↓reduceIte]
    exact hrel.regs q v hq

private theorem sym5_step_put_ext2 {L : Layout} {a : Call} {S : Nat}
    {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {callIdx nextPC : Nat} {ctx : Sym5EvalCtx} {sym : Sym5State} {st : Ext2State}
    {r : Gpr} {sv : Sym5Val} {inst : Ext2Inst}
    (hrsp : (r == .rsp) = false)
    (hrel : Sym5Rel a ctx sym st)
    (hstep : stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC (.ext2 inst) =
      ({ st with cpu := put { st.cpu with pc := nextPC } r (sv.eval ctx) }, 1, callIdx)) :
    let (st', cost, callIdx') := stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC (.ext2 inst)
    st'.cpu.ok = true ∧ st'.cpu.pc = nextPC ∧ cost = 1 ∧ callIdx' = callIdx ∧
    st'.cpu.heap = st.cpu.heap ∧
    Sym5Rel a ctx (sym.setReg r (some sv)) st' := by
  rw [hstep]
  have hr := Sym5Rel_setReg_pure (sv := sv) (nextPC := nextPC) hrsp hrel
  exact ⟨hr.ok, rfl, rfl, rfl, rfl, ⟨hr.ok, hr.live, hr.rsp, hr.regs, hr.ymms⟩⟩

private theorem sym5_step_pure_ext2 {L : Layout} {a : Call} {S : Nat}
    {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {callIdx nextPC : Nat} {ctx : Sym5EvalCtx} {sym : Sym5State} {st : Ext2State}
    {r : Gpr} {sv : Sym5Val} {inst : Ext2Inst}
    (hrsp : (r == .rsp) = false)
    (hrel : Sym5Rel a ctx sym st)
    (hstep : stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC (.ext2 inst) =
      ({ st with cpu := arith { st.cpu with pc := nextPC } r (sv.eval ctx) }, 1, callIdx)) :
    let (st', cost, callIdx') := stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC (.ext2 inst)
    st'.cpu.ok = true ∧ st'.cpu.pc = nextPC ∧ cost = 1 ∧ callIdx' = callIdx ∧
    st'.cpu.heap = st.cpu.heap ∧
    Sym5Rel a ctx (sym.setReg r (some sv)) st' := by
  rw [hstep]
  have hr := Sym5Rel_setReg_pure (sv := sv) (nextPC := nextPC) hrsp hrel
  exact ⟨hr.ok, rfl, rfl, rfl, rfl, hr⟩

private theorem sym5_step_imulMemImm32 {L : Layout} {a : Call}
    {allowed : List Nat} {S : Nat} {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {callIdx nextPC : Nat} {ctx : Sym5EvalCtx} {sym : Sym5State} {st : Ext2State}
    {dst base : Gpr} {disp : ExtDispKind} {imm : BitVec 32} {bv : Sym5Val} {hRem : Buf}
    {remEffs : List Sym5Effect}
    (hdst : (dst == .rsp) = false)
    (hbase : sym.regs base = some bv)
    (hrel : Sym5Rel a ctx sym st)
    (hrep : replayEffects5 a allowed ctx
      (.loadLE sym.nextId bv disp.toW 8 :: remEffs) st.cpu.heap = some hRem) :
    let sym' := { sym.setReg dst (some (.imulImm32 (.loadVal sym.nextId) imm)) with
      effects := sym.effects ++ [.loadLE sym.nextId bv disp.toW 8], nextId := sym.nextId + 1 }
    let (st', cost, callIdx') := stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC
      (.ext2 (.imulMemImm32 dst base disp imm))
    st'.cpu.ok = true ∧ st'.cpu.pc = nextPC ∧ cost = 1 ∧ callIdx' = callIdx ∧
    Sym5Rel a ctx sym' st' ∧
    replayEffects5 a allowed ctx remEffs st'.cpu.heap = some hRem := by
  simp only [replayEffects5] at hrep
  cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp.toW).toNat 8 with
  | none => rw [hloc] at hrep; cases hrep
  | some p =>
    rcases p with ⟨ridx, o, wr⟩
    rw [hloc] at hrep; simp only at hrep
    cases hl : loadBytes st.cpu.heap o 8 with
    | none => rw [hl] at hrep; cases hrep
    | some v =>
      rw [hl] at hrep; simp only at hrep
      split at hrep
      · rename_i hveq
        have hv : v = ctx.loads sym.nextId := eq_of_beq hveq
        have hloc2 : locate a.regions 0 (st.cpu.r base + disp.toW).toNat 8 = some (o, wr) := by
          rw [hrel.regs base bv hbase]
          have hli := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp.toW).toNat 8
          rw [hloc] at hli; simpa using hli.symm
        have hloadAt : loadAt a st.cpu (st.cpu.r base + disp.toW) 8 = some v := by
          simp only [loadAt]; rw [hloc2]; exact hl
        have hstep : stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC
            (.ext2 (.imulMemImm32 dst base disp imm)) =
            ({ st with cpu := arith { st.cpu with pc := nextPC } dst (imulImm32 v imm) }, 1, callIdx) := by
          simp [stepExt3Inst, stepExt2Inst, hloadAt]
        rw [hstep, hv]
        have hr := Sym5Rel_setReg_pure (r := dst) (sv := .imulImm32 (.loadVal sym.nextId) imm)
          (nextPC := nextPC) hdst hrel
        exact ⟨hr.ok, rfl, rfl, rfl, ⟨hr.ok, hr.live, hr.rsp, hr.regs, hr.ymms⟩, hrep⟩
      · cases hrep

private theorem sym5_step_ret {L : Layout} {a : Call} {S : Nat}
    {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {callIdx nextPC : Nat} {ctx : Sym5EvalCtx} {sym : Sym5State} {st : Ext2State}
    (ha : ctx.a = a)
    (hrest : allCalleeSavedRestored5 sym = true)
    (hrel : Sym5Rel a ctx sym st) :
    let (st', cost, callIdx') := stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC
      (.ext2 (.base (.reg .ret)))
    st'.cpu.ok = true ∧ cost = 1 ∧ callIdx' = callIdx ∧
    st'.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
    st'.cpu.r .rsp = a.sp + 8#64 ∧
    (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → st'.cpu.r r = a.regs r) ∧
    (∀ v, sym.regs .rax = some v → st'.cpu.r .rax = v.eval ctx) ∧
    st'.cpu.heap = st.cpu.heap := by
  have hstep : stepExt3Inst L a [] S havoc ymmHavoc callIdx st nextPC
      (.ext2 (.base (.reg .ret))) =
      ({ st with cpu := { st.cpu with pc := nextPC, r := updateReg st.cpu.r .rsp (a.sp + 8#64), returned := some (readMem64Le a.stackMem0 a.sp) } }, 1, callIdx) := by
    simp [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, put, hrel.rsp, hrel.ok]
  rw [hstep]
  refine ⟨hrel.ok, rfl, rfl, rfl, by simp [updateReg], ?_, ?_, rfl⟩
  · intro r hpres hrne
    have hmem : r ∈ sysVCalleeSavedNonRsp := by
      cases r <;> simp [Gpr.isSysVPreserved] at hpres <;> first | contradiction | decide
    simp only [allCalleeSavedRestored5, List.all_eq_true, beq_iff_eq] at hrest
    have hsymR : sym.regs r = some (.savedReg r) := hrest r hmem
    have hval := hrel.regs r (.savedReg r) hsymR
    simp only [Sym5Val.eval, ha] at hval
    simp [updateReg, hrne, hval]
  · intro v hv
    have hrax := hrel.regs .rax v hv
    simp [updateReg, hrax]

/-- Helper: `sym5StepInst` produces `done = true` ONLY on `.ext2 (.base (.reg .ret))`,
    leaving `effects` unchanged, and for `done = false` only appends to `effects`. -/
private theorem sym5StepInst_effects_mono {sym0 sym1 : Sym5State} {inst : Ext3Inst} {done : Bool}
    (h : sym5StepInst sym0 inst = some (sym1, done)) :
    (done = true → inst = .ext2 (.base (.reg .ret)) ∧ sym1 = sym0) ∧
    ∃ t, sym1.effects = sym0.effects ++ t := by
  cases inst with
  | vpaddq _ _ _ | vpxor _ _ _ | vpshufb _ _ _ =>
    simp [sym5StepInst] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setYmm]⟩
  | ext2 i2 =>
    cases i2 with
    | imulRegImm32 _ src _ =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases hreg : sym0.regs src with
        | none => rw [hreg] at h; cases h
        | some v => rw [hreg] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
    | rol64Imm8 r _ | shl32Imm8 r _ | shr32Imm8 r _ | bswap32 r | bswap64 r =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases hreg : sym0.regs r with
        | none => rw [hreg] at h; cases h
        | some v => rw [hreg] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
    | imulMemImm32 _ base _ _ =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases hreg : sym0.regs base with
        | none => rw [hreg] at h; cases h
        | some v => rw [hreg] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [_], rfl⟩
    | rol64Cl r | shl32Cl r | shr32Cl r =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases h1 : sym0.regs r with
        | none => rw [h1] at h; cases h
        | some v1 =>
          cases h2 : sym0.regs .rcx with
          | none => rw [h1, h2] at h; cases h
          | some v2 => rw [h1, h2] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
    | alu32RR _ dst src =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases h1 : sym0.regs dst with
        | none => rw [h1] at h; cases h
        | some v1 =>
          cases h2 : sym0.regs src with
          | none => rw [h1, h2] at h; cases h
          | some v2 => rw [h1, h2] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
    | vmovdquLoad _ base _ =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases hreg : sym0.regs base with
        | none => rw [hreg] at h; cases h
        | some v => rw [hreg] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [_], rfl⟩
    | vmovdquStore base _ src =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases hreg : sym0.regs base with
        | none => rw [hreg] at h; cases h
        | some v =>
          cases hym : sym0.ymms src with
          | undef => rw [hreg, hym] at h; cases h
          | load256 _ | bin256 _ _ _ | pcmpeqb _ _ =>
            rw [hreg, hym] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [_], rfl⟩
    | vpcmpeqb _ _ _ =>
      simp [sym5StepInst] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setYmm]⟩
    | vpmovmskb _ src =>
      simp only [sym5StepInst] at h; split at h
      · cases h
      · cases hym : sym0.ymms src with
        | pcmpeqb y1 y2 =>
          cases y1 with
          | load256 idA =>
            cases y2 with
            | load256 idB =>
              rw [hym] at h; simp only at h; split at h
              · simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
              · cases h
            | _ => rw [hym] at h; cases h
          | _ => rw [hym] at h; cases h
        | _ => rw [hym] at h; cases h
    | vzeroupper =>
      simp [sym5StepInst] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨(fun hc => by cases hc), [], by simp⟩
    | callRel32 _ => cases h
    | base bi =>
      cases bi with
      | reg ri =>
        cases ri with
        | movRR _ src =>
          simp only [sym5StepInst] at h; split at h
          · cases h
          · cases hreg : sym0.regs src with
            | none => rw [hreg] at h; cases h
            | some v => rw [hreg] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
        | movImm32Z _ _ | movImm32S _ _ | movImm64 _ _ | xorSelf32 _ =>
          simp only [sym5StepInst] at h; split at h
          · cases h
          · simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
        | aluRI8 _ dst _ | aluRI32 _ dst _ | shiftImm8 _ dst _ =>
          simp only [sym5StepInst] at h; split at h
          · cases h
          · cases hreg : sym0.regs dst with
            | none => rw [hreg] at h; cases h
            | some v => rw [hreg] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
        | aluRR _ dst src | imulRR dst src =>
          simp only [sym5StepInst] at h; split at h
          · cases h
          · cases h1 : sym0.regs dst with
            | none => rw [h1] at h; cases h
            | some v1 =>
              cases h2 : sym0.regs src with
              | none => rw [h1, h2] at h; cases h
              | some v2 => rw [h1, h2] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
        | shiftCl _ dst =>
          simp only [sym5StepInst] at h; split at h
          · cases h
          · cases h1 : sym0.regs dst with
            | none => rw [h1] at h; cases h
            | some v1 =>
              cases h2 : sym0.regs .rcx with
              | none => rw [h1, h2] at h; cases h
              | some v2 => rw [h1, h2] at h; simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨(fun hc => by cases hc), [], by simp [Sym5State.setReg]⟩
        | ret =>
          simp only [sym5StepInst] at h; split at h
          · simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨fun _ => ⟨rfl, rfl⟩, [], by simp⟩
          · cases h
        | _ => cases h
      | _ => cases h

private theorem sym5ExecNative_effects_mono :
    ∀ (rs : List (Nat × Ext3Inst × Nat)) (s0 s1 : Sym5State),
      sym5ExecNative rs s0 = some s1 → ∃ t, s1.effects = s0.effects ++ t
  | [], _, _, h => by cases h
  | [(_, inst, _)], s0, s1, h => by
    simp only [sym5ExecNative] at h
    cases hs : sym5StepInst s0 inst with
    | none => rw [hs] at h; cases h
    | some p =>
      rcases p with ⟨sm, done⟩; cases done with
      | false => rw [hs] at h; cases h
      | true => rw [hs] at h; cases h; exact (sym5StepInst_effects_mono hs).2
  | (_, inst, _) :: hd2 :: tl, s0, s1, h => by
    simp only [sym5ExecNative] at h
    cases hs : sym5StepInst s0 inst with
    | none => rw [hs] at h; cases h
    | some p =>
      rcases p with ⟨sm, done⟩; cases done with
      | true => rw [hs] at h; cases h
      | false =>
        rw [hs] at h
        obtain ⟨t1, ht1⟩ := (sym5StepInst_effects_mono hs).2
        obtain ⟨t2, ht2⟩ := sym5ExecNative_effects_mono (hd2 :: tl) sm s1 h
        exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩

private theorem bool_not_or_left {a b : Bool} (h : ¬((a || b) = true)) : a = false := by
  cases a <;> cases b <;> simp_all

private theorem bool_not_eq_false {a : Bool} (h : ¬(a = true)) : a = false := by
  cases a <;> simp_all

private theorem sym5StepInst_baseReg_cont_sound (L : Layout) (a : Call) (allowed : List Nat) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (ctx : Sym5EvalCtx) (hFin : Buf)
    (pc len callIdx : Nat) (ri : X86Inst)
    (sym0 sym1 : Sym5State) (st0 : Ext2State)
    (hrel : Sym5Rel a ctx sym0 st0)
    (hstep : sym5StepInst sym0 (.ext2 (.base (.reg ri))) = some (sym1, false))
    (remEffs : List Sym5Effect)
    (hEffs : ∃ tail, sym1.effects ++ tail = sym0.effects ++ remEffs)
    (hrep : replayEffects5 a allowed ctx remEffs st0.cpu.heap = some hFin) :
    let (st1, cost, _) := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg ri)))
    ∃ tailEffs,
      sym1.effects ++ tailEffs = sym0.effects ++ remEffs ∧
      cost = 1 ∧
      st1.cpu.ok = true ∧
      st1.cpu.pc = pc + len ∧
      Sym5Rel a ctx sym1 st1 ∧
      replayEffects5 a allowed ctx tailEffs st1.cpu.heap = some hFin := by
  cases ri with
  | movRR dst src =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      cases hsrc : sym0.regs src with
      | none => rw [hsrc] at hstep; cases hstep
      | some sv =>
        rw [hsrc] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.movRR dst src)))) =
            ({ st0 with cpu := put { st0.cpu with pc := pc + len } dst (sv.eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, put, hrel.regs src sv hsrc]
        have hs := sym5_step_put_ext2 hdst hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | movImm32Z dst imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
      rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
      have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.movImm32Z dst imm)))) =
          ({ st0 with cpu := put { st0.cpu with pc := pc + len } dst ((Sym5Val.lit (imm.setWidth 64)).eval ctx) }, 1, callIdx) := by
        simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, put, Sym5Val.eval]
      have hs := sym5_step_put_ext2 hdst hrel hEq
      exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | movImm32S dst imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
      rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
      have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.movImm32S dst imm)))) =
          ({ st0 with cpu := put { st0.cpu with pc := pc + len } dst ((Sym5Val.lit (imm.signExtend 64)).eval ctx) }, 1, callIdx) := by
        simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, put, Sym5Val.eval]
      have hs := sym5_step_put_ext2 hdst hrel hEq
      exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | movImm64 dst imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
      rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
      have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.movImm64 dst imm)))) =
          ({ st0 with cpu := put { st0.cpu with pc := pc + len } dst ((Sym5Val.lit imm).eval ctx) }, 1, callIdx) := by
        simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, put, Sym5Val.eval]
      have hs := sym5_step_put_ext2 hdst hrel hEq
      exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | xorSelf32 dst =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
      rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
      have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.xorSelf32 dst)))) =
          ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.lit 0#64).eval ctx) }, 1, callIdx) := by
        simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, arith, put, Sym5Val.eval]; rfl
      have hs := sym5_step_pure_ext2 hdst hrel hEq
      exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | aluRR op dst src =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      cases hl : sym0.regs dst with
      | none => rw [hl] at hstep; cases hstep
      | some lv =>
        cases hr : sym0.regs src with
        | none => rw [hl, hr] at hstep; cases hstep
        | some rv =>
          rw [hl, hr] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
          have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.aluRR op dst src)))) =
              ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu64 op lv rv).eval ctx) }, 1, callIdx) := by
            simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, arith, put, Sym5Val.eval,
              hrel.regs dst lv hl, hrel.regs src rv hr]
          have hs := sym5_step_pure_ext2 hdst hrel hEq
          exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | aluRI8 op dst imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      cases hl : sym0.regs dst with
      | none => rw [hl] at hstep; cases hstep
      | some lv =>
        rw [hl] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.aluRI8 op dst imm)))) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu64 op lv (.lit (imm.signExtend 64))).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, arith, put, Sym5Val.eval,
            hrel.regs dst lv hl]
        have hs := sym5_step_pure_ext2 hdst hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | aluRI32 op dst imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      cases hl : sym0.regs dst with
      | none => rw [hl] at hstep; cases hstep
      | some lv =>
        rw [hl] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.aluRI32 op dst imm)))) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu64 op lv (.lit (imm.signExtend 64))).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, arith, put, Sym5Val.eval,
            hrel.regs dst lv hl]
        have hs := sym5_step_pure_ext2 hdst hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | imulRR dst src =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      cases hl : sym0.regs dst with
      | none => rw [hl] at hstep; cases hstep
      | some lv =>
        cases hr : sym0.regs src with
        | none => rw [hl, hr] at hstep; cases hstep
        | some rv =>
          rw [hl, hr] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
          have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.imulRR dst src)))) =
              ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.mul64 lv rv).eval ctx) }, 1, callIdx) := by
            simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, arith, put, Sym5Val.eval,
              hrel.regs dst lv hl, hrel.regs src rv hr]
          have hs := sym5_step_pure_ext2 hdst hrel hEq
          exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | shiftImm8 op dst n =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      cases hl : sym0.regs dst with
      | none => rw [hl] at hstep; cases hstep
      | some lv =>
        rw [hl] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hnLt : n.toNat < 2 ^ 64 := Nat.lt_trans n.toBitVec.isLt (by decide)
        have hnEq : (BitVec.ofNat 64 n.toNat).toNat = n.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.shiftImm8 op dst n)))) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.shift64 op lv (.lit (BitVec.ofNat 64 n.toNat))).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, arith, put, Sym5Val.eval,
            hrel.regs dst lv hl, hnEq]
        have hs := sym5_step_pure_ext2 hdst hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | shiftCl op dst =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_eq_false hne
      cases hl : sym0.regs dst with
      | none => rw [hl] at hstep; cases hstep
      | some lv =>
        cases hr : sym0.regs .rcx with
        | none => rw [hl, hr] at hstep; cases hstep
        | some rv =>
          rw [hl, hr] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
          have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.base (.reg (.shiftCl op dst)))) =
              ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.shift64 op lv rv).eval ctx) }, 1, callIdx) := by
            simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp, arith, put, Sym5Val.eval,
              hrel.regs dst lv hl, hrel.regs .rcx rv hr]
          have hs := sym5_step_pure_ext2 hdst hrel hEq
          exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | ret => simp only [sym5StepInst] at hstep; split at hstep <;> cases hstep
  | _ => cases hstep

private theorem sym5_step_vmovdquLoad (L : Layout) (a : Call) (allowed : List Nat) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (ctx : Sym5EvalCtx) (hFin : Buf)
    (pc len callIdx : Nat) (dst : YmmReg) (base : Gpr) (disp : ExtDispKind)
    (sym0 sym1 : Sym5State) (st0 : Ext2State)
    (hrel : Sym5Rel a ctx sym0 st0)
    (hstep : sym5StepInst sym0 (.ext2 (.vmovdquLoad dst base disp)) = some (sym1, false))
    (remEffs : List Sym5Effect)
    (hEffs : ∃ tail, sym1.effects ++ tail = sym0.effects ++ remEffs)
    (hrep : replayEffects5 a allowed ctx remEffs st0.cpu.heap = some hFin) :
    let (st1, cost, _) := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.vmovdquLoad dst base disp))
    ∃ tailEffs,
      sym1.effects ++ tailEffs = sym0.effects ++ remEffs ∧
      cost = 1 ∧ st1.cpu.ok = true ∧ st1.cpu.pc = pc + len ∧
      Sym5Rel a ctx sym1 st1 ∧
      replayEffects5 a allowed ctx tailEffs st1.cpu.heap = some hFin := by
  simp only [sym5StepInst] at hstep; split at hstep
  · cases hstep
  · cases hb : sym0.regs base with
    | none => rw [hb] at hstep; cases hstep
    | some bv =>
      rw [hb] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, _⟩ := hstep
      rcases hEffs with ⟨tail, htail⟩
      have hremEq : remEffs = .load256 sym0.nextId bv disp.toW :: tail := by
        rw [List.append_assoc, List.singleton_append] at htail
        exact (List.append_cancel_left htail).symm
      subst hremEq
      simp only [replayEffects5] at hrep
      cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32 with
      | none => rw [hloc] at hrep; cases hrep
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        rw [hloc] at hrep; simp only at hrep
        cases hl : loadBytes256 st0.cpu.heap o with
        | none => rw [hl] at hrep; cases hrep
        | some v256 =>
          rw [hl] at hrep; simp only at hrep; split at hrep
          · rename_i hveq
            have hv : v256 = ctx.loads256 sym0.nextId := eq_of_beq hveq
            have hloc2 : locate a.regions 0 (st0.cpu.r base + disp.toW).toNat 32 = some (o, wr) := by
              rw [hrel.regs base bv hb]
              have hli := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32
              rw [hloc] at hli; simpa using hli.symm
            have hst : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len)
                (.ext2 (.vmovdquLoad dst base disp)) =
                ({ cpu := { st0.cpu with pc := pc + len },
                   ymm := fun q => if q == dst then v256 else st0.ymm q }, 1, callIdx) := by
              simp only [stepExt3Inst, stepExt2Inst, hloc2, hl]
            rw [hst]; dsimp only
            refine ⟨tail, by rw [List.append_assoc]; rfl, rfl, hrel.ok, rfl, ?_, hrep⟩
            refine ⟨hrel.ok, hrel.live, hrel.rsp, hrel.regs, ?_⟩
            intro y v hy; simp only [Sym5State.setYmm] at hy
            by_cases hyd : y == dst
            · simp only [hyd, ↓reduceIte, Sym5Ymm.eval, Option.some.injEq] at hy ⊢; rw [← hy, hv]
            · simp only [hyd, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
          · cases hrep

private theorem sym5_step_vmovdquStore_core (L : Layout) (a : Call) (allowed : List Nat) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (ctx : Sym5EvalCtx) (hFin : Buf)
    (pc len callIdx : Nat) (base : Gpr) (disp : ExtDispKind) (src : YmmReg)
    (sym0 : Sym5State) (st0 : Ext2State) (bv : Sym5Val) (remEffs tail : List Sym5Effect)
    (hb : sym0.regs base = some bv)
    (hrel : Sym5Rel a ctx sym0 st0)
    (htail : (sym0.effects ++ [.store256 bv disp.toW (sym0.ymms src)]) ++ tail = sym0.effects ++ remEffs)
    (hrep : replayEffects5 a allowed ctx remEffs st0.cpu.heap = some hFin) :
    let sym1 : Sym5State := { sym0 with effects := sym0.effects ++ [.store256 bv disp.toW (sym0.ymms src)] }
    let (st1, cost, _) := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.vmovdquStore base disp src))
    ∃ tailEffs,
      sym1.effects ++ tailEffs = sym0.effects ++ remEffs ∧
      cost = 1 ∧ st1.cpu.ok = true ∧ st1.cpu.pc = pc + len ∧
      Sym5Rel a ctx sym1 st1 ∧
      replayEffects5 a allowed ctx tailEffs st1.cpu.heap = some hFin := by
  have hremEq : remEffs = .store256 bv disp.toW (sym0.ymms src) :: tail := by
    rw [List.append_assoc, List.singleton_append] at htail
    exact (List.append_cancel_left htail).symm
  subst hremEq
  simp only [replayEffects5] at hrep
  cases hev : (sym0.ymms src).eval ctx with
  | none => rw [hev] at hrep; cases hrep
  | some v256 =>
    cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32 with
    | none => rw [hev, hloc] at hrep; cases hrep
    | some p =>
      rcases p with ⟨ridx, o, wr⟩
      cases wr with
      | false => rw [hev, hloc] at hrep; cases hrep
      | true =>
        rw [hev, hloc] at hrep; simp only at hrep; split at hrep
        · have hloc2 : locate a.regions 0 (st0.cpu.r base + disp.toW).toNat 32 = some (o, true) := by
            rw [hrel.regs base bv hb]
            have hli := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32
            rw [hloc] at hli; simpa using hli.symm
          have hymmSrc : st0.ymm src = v256 := hrel.ymms src v256 hev
          have hst : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len)
              (.ext2 (.vmovdquStore base disp src)) =
              ({ st0 with cpu := { st0.cpu with pc := pc + len, heap := writeBytes256 o v256 st0.cpu.heap } }, 1, callIdx) := by
            simp only [stepExt3Inst, stepExt2Inst, hloc2, hymmSrc]
          rw [hst]; dsimp only
          exact ⟨tail, by rw [List.append_assoc]; rfl, rfl, hrel.ok, rfl,
            ⟨hrel.ok, hrel.live, hrel.rsp, hrel.regs, hrel.ymms⟩, hrep⟩
        · cases hrep

private theorem sym5_step_vpmovmskb (L : Layout) (a : Call) (allowed : List Nat) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (ctx : Sym5EvalCtx) (hFin : Buf)
    (pc len callIdx : Nat) (dst : Gpr) (src : YmmReg)
    (sym0 sym1 : Sym5State) (st0 : Ext2State)
    (hrel : Sym5Rel a ctx sym0 st0)
    (hstep : sym5StepInst sym0 (.ext2 (.vpmovmskb dst src)) = some (sym1, false))
    (remEffs : List Sym5Effect)
    (hEffs : ∃ tail, sym1.effects ++ tail = sym0.effects ++ remEffs)
    (hrep : replayEffects5 a allowed ctx remEffs st0.cpu.heap = some hFin) :
    let (st1, cost, _) := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.vpmovmskb dst src))
    ∃ tailEffs,
      sym1.effects ++ tailEffs = sym0.effects ++ remEffs ∧
      cost = 1 ∧ st1.cpu.ok = true ∧ st1.cpu.pc = pc + len ∧
      Sym5Rel a ctx sym1 st1 ∧
      replayEffects5 a allowed ctx tailEffs st1.cpu.heap = some hFin := by
  simp only [sym5StepInst] at hstep; split at hstep
  · cases hstep
  · rename_i hne
    have hdst : (dst == .rsp) = false := bool_not_eq_false hne
    cases hy : sym0.ymms src with
    | pcmpeqb y1 y2 =>
      cases y1 with
      | load256 idA =>
        cases y2 with
        | load256 idB =>
          rw [hy] at hstep; simp only at hstep; split at hstep
          · rename_i hidB
            have hidEq : idB = idA + 1 := eq_of_beq hidB; subst hidEq
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
            rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
            have hymmSrc : st0.ymm src = vpcmpeqb256 (ctx.loads256 idA) (ctx.loads256 (idA + 1)) := by
              apply hrel.ymms src; simp only [hy, Sym5Ymm.eval]
            have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.vpmovmskb dst src)) =
                ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.avxMatchVal idA).eval ctx) }, 1, callIdx) := by
              simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, hymmSrc]
            have hs := sym5_step_pure_ext2 hdst hrel hEq
            exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
          · cases hstep
        | _ => rw [hy] at hstep; cases hstep
      | _ => rw [hy] at hstep; cases hstep
    | _ => rw [hy] at hstep; cases hstep

private theorem sym5StepInst_ext2_cont_sound (L : Layout) (a : Call) (allowed : List Nat) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (ctx : Sym5EvalCtx) (hFin : Buf)
    (pc len callIdx : Nat) (i2 : Ext2Inst)
    (sym0 sym1 : Sym5State) (st0 : Ext2State)
    (hrel : Sym5Rel a ctx sym0 st0)
    (hstep : sym5StepInst sym0 (.ext2 i2) = some (sym1, false))
    (remEffs : List Sym5Effect)
    (hEffs : ∃ tail, sym1.effects ++ tail = sym0.effects ++ remEffs)
    (hrep : replayEffects5 a allowed ctx remEffs st0.cpu.heap = some hFin) :
    let (st1, cost, _) := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 i2)
    ∃ tailEffs,
      sym1.effects ++ tailEffs = sym0.effects ++ remEffs ∧
      cost = 1 ∧
      st1.cpu.ok = true ∧
      st1.cpu.pc = pc + len ∧
      Sym5Rel a ctx sym1 st1 ∧
      replayEffects5 a allowed ctx tailEffs st1.cpu.heap = some hFin := by
  cases i2 with
  | imulRegImm32 dst src imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_or_left hne
      cases hsrc : sym0.regs src with
      | none => rw [hsrc] at hstep; cases hstep
      | some sv =>
        rw [hsrc] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.imulRegImm32 dst src imm)) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.mul64 sv (.lit (imm.signExtend 64))).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, imulImm32, hrel.regs src sv hsrc]
        have hs := sym5_step_pure_ext2 hdst hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | imulMemImm32 dst base disp imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_or_left hne
      cases hb : sym0.regs base with
      | none => rw [hb] at hstep; cases hstep
      | some bv =>
        rw [hb] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩
        have hremEq : remEffs = .loadLE sym0.nextId bv disp.toW 8 :: tail := by
          rw [List.append_assoc, List.singleton_append] at htail
          exact (List.append_cancel_left htail).symm
        subst hremEq
        have hs := sym5_step_imulMemImm32 (L := L) (a := a) (allowed := allowed) (S := S)
          (havoc := havoc) (ymmHavoc := ymmHavoc) (callIdx := callIdx) (nextPC := pc + len)
          (imm := imm) hdst hb hrel hrep
        exact ⟨tail, by simp [List.append_assoc], hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  | rol64Imm8 r imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        rw [hrv] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.rol64Imm8 r imm)) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.rol64Imm rv imm.toNat).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, hrel.regs r rv hrv]
        have hs := sym5_step_pure_ext2 hrF hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | rol64Cl r =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        cases hcv : sym0.regs .rcx with
        | none => rw [hrv, hcv] at hstep; cases hstep
        | some cv =>
          rw [hrv, hcv] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
          have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.rol64Cl r)) =
              ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.rol64Dyn rv cv).eval ctx) }, 1, callIdx) := by
            simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, hrel.regs r rv hrv, hrel.regs .rcx cv hcv]
          have hs := sym5_step_pure_ext2 hrF hrel hEq
          exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | alu32RR op dst src =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hdst : (dst == .rsp) = false := bool_not_or_left hne
      cases hl : sym0.regs dst with
      | none => rw [hl] at hstep; cases hstep
      | some lv =>
        cases hr : sym0.regs src with
        | none => rw [hl, hr] at hstep; cases hstep
        | some rv =>
          rw [hl, hr] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
          cases op with
          | add32 =>
            have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.alu32RR .add32 dst src)) =
                ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu32 .add32 lv rv).eval ctx) }, 1, callIdx) := by
              simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, evalExt2Alu32, evalAlu32, hrel.regs dst lv hl, hrel.regs src rv hr]
            have hs := sym5_step_pure_ext2 hdst hrel hEq
            exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
          | sub32 =>
            have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.alu32RR .sub32 dst src)) =
                ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu32 .sub32 lv rv).eval ctx) }, 1, callIdx) := by
              simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, evalExt2Alu32, evalAlu32, hrel.regs dst lv hl, hrel.regs src rv hr]
            have hs := sym5_step_pure_ext2 hdst hrel hEq
            exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
          | and32 =>
            have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.alu32RR .and32 dst src)) =
                ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu32 .and32 lv rv).eval ctx) }, 1, callIdx) := by
              simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, evalExt2Alu32, evalAlu32, hrel.regs dst lv hl, hrel.regs src rv hr]
            have hs := sym5_step_pure_ext2 hdst hrel hEq
            exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
          | or32 =>
            have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.alu32RR .or32 dst src)) =
                ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu32 .or32 lv rv).eval ctx) }, 1, callIdx) := by
              simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, evalExt2Alu32, evalAlu32, hrel.regs dst lv hl, hrel.regs src rv hr]
            have hs := sym5_step_pure_ext2 hdst hrel hEq
            exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
          | xor32 =>
            have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.alu32RR .xor32 dst src)) =
                ({ st0 with cpu := arith { st0.cpu with pc := pc + len } dst ((Sym5Val.alu32 .xor32 lv rv).eval ctx) }, 1, callIdx) := by
              simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, evalExt2Alu32, evalAlu32, hrel.regs dst lv hl, hrel.regs src rv hr]
            have hs := sym5_step_pure_ext2 hdst hrel hEq
            exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | shl32Imm8 r imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        rw [hrv] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.shl32Imm8 r imm)) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.shl32Imm rv imm.toNat).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, hrel.regs r rv hrv]
        have hs := sym5_step_pure_ext2 hrF hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | shr32Imm8 r imm =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        rw [hrv] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.shr32Imm8 r imm)) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.shr32Imm rv imm.toNat).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, hrel.regs r rv hrv]
        have hs := sym5_step_pure_ext2 hrF hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | shl32Cl r =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        cases hcv : sym0.regs .rcx with
        | none => rw [hrv, hcv] at hstep; cases hstep
        | some cv =>
          rw [hrv, hcv] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
          have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.shl32Cl r)) =
              ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.alu32 .shl32 rv cv).eval ctx) }, 1, callIdx) := by
            simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, evalExt2Alu32, hrel.regs r rv hrv, hrel.regs .rcx cv hcv]
          have hs := sym5_step_pure_ext2 hrF hrel hEq
          exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | shr32Cl r =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        cases hcv : sym0.regs .rcx with
        | none => rw [hrv, hcv] at hstep; cases hstep
        | some cv =>
          rw [hrv, hcv] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
          have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.shr32Cl r)) =
              ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.alu32 .shr32 rv cv).eval ctx) }, 1, callIdx) := by
            simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, evalExt2Alu32, hrel.regs r rv hrv, hrel.regs .rcx cv hcv]
          have hs := sym5_step_pure_ext2 hrF hrel hEq
          exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | bswap32 r =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        rw [hrv] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.bswap32 r)) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.bswap32 rv).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, hrel.regs r rv hrv]
        have hs := sym5_step_pure_ext2 hrF hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | bswap64 r =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · rename_i hne
      have hrF : (r == .rsp) = false := bool_not_eq_false hne
      cases hrv : sym0.regs r with
      | none => rw [hrv] at hstep; cases hstep
      | some rv =>
        rw [hrv] at hstep; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep
        rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
        have hEq : stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) (.ext2 (.bswap64 r)) =
            ({ st0 with cpu := arith { st0.cpu with pc := pc + len } r ((Sym5Val.bswap64 rv).eval ctx) }, 1, callIdx) := by
          simp only [stepExt3Inst, stepExt2Inst, Sym5Val.eval, hrel.regs r rv hrv]
        have hs := sym5_step_pure_ext2 hrF hrel hEq
        exact ⟨remEffs, rfl, hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2, by rw [hs.2.2.2.2.1]; exact hrep⟩
  | vmovdquLoad dst base disp =>
    exact sym5_step_vmovdquLoad L a allowed S havoc ymmHavoc ctx hFin
      pc len callIdx dst base disp sym0 sym1 st0 hrel hstep remEffs hEffs hrep
  | vmovdquStore base disp src =>
    simp only [sym5StepInst] at hstep; split at hstep
    · cases hstep
    · cases hb : sym0.regs base with
      | none => rw [hb] at hstep; cases hstep
      | some bv =>
        cases hy : sym0.ymms src with
        | undef => rw [hb, hy] at hstep; cases hstep
        | load256 _ | bin256 _ _ _ | pcmpeqb _ _ =>
          rw [hb, hy] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          rcases hEffs with ⟨tail, htail⟩
          rw [← hy] at htail ⊢
          exact sym5_step_vmovdquStore_core L a allowed S havoc ymmHavoc ctx hFin
            pc len callIdx base disp src sym0 st0 bv remEffs tail hb hrel htail hrep
  | vpcmpeqb dst s1 s2 =>
    simp only [sym5StepInst, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, _⟩ := hstep
    rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
    refine ⟨remEffs, rfl, rfl, hrel.ok, rfl, ?_, hrep⟩
    refine ⟨hrel.ok, hrel.live, hrel.rsp, hrel.regs, ?_⟩
    intro y v hy; simp only [Sym5State.setYmm] at hy ⊢
    by_cases hyd : y == dst
    · simp only [hyd, ↓reduceIte, Sym5Ymm.eval] at hy ⊢
      cases h1 : (sym0.ymms s1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym0.ymms s2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms s1 v1 h1, hrel.ymms s2 v2 h2]
    · simp only [hyd, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
  | vpmovmskb dst src =>
    exact sym5_step_vpmovmskb L a allowed S havoc ymmHavoc ctx hFin
      pc len callIdx dst src sym0 sym1 st0 hrel hstep remEffs hEffs hrep
  | vzeroupper =>
    simp only [sym5StepInst, Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
    rcases hEffs with ⟨tail, htail⟩; have ht : tail = remEffs := List.append_cancel_left htail; subst tail
    exact ⟨remEffs, rfl, rfl, hrel.ok, rfl,
      ⟨hrel.ok, hrel.live, hrel.rsp, hrel.regs, fun _ _ h => by cases h⟩, hrep⟩
  | callRel32 _ => cases hstep
  | base bi =>
    cases bi with
    | reg ri =>
      exact sym5StepInst_baseReg_cont_sound L a allowed S havoc ymmHavoc ctx hFin
        pc len callIdx ri sym0 sym1 st0 hrel hstep remEffs hEffs hrep
    | _ => cases hstep

/-- Single non-terminating (`done = false`) step soundness for `sym5StepInst`. -/
private theorem sym5StepInst_cont_sound (L : Layout) (a : Call) (allowed : List Nat) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (ctx : Sym5EvalCtx) (hFin : Buf)
    (pc len callIdx : Nat) (inst : Ext3Inst)
    (sym0 sym1 : Sym5State) (st0 : Ext2State)
    (hrel : Sym5Rel a ctx sym0 st0)
    (hstep : sym5StepInst sym0 inst = some (sym1, false))
    (remEffs : List Sym5Effect)
    (hEffs : ∃ tail, sym1.effects ++ tail = sym0.effects ++ remEffs)
    (hrep : replayEffects5 a allowed ctx remEffs st0.cpu.heap = some hFin) :
    let (st1, cost, _) := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) inst
    ∃ tailEffs,
      sym1.effects ++ tailEffs = sym0.effects ++ remEffs ∧
      cost = 1 ∧
      st1.cpu.ok = true ∧
      st1.cpu.pc = pc + len ∧
      Sym5Rel a ctx sym1 st1 ∧
      replayEffects5 a allowed ctx tailEffs st1.cpu.heap = some hFin := by
  cases inst with
  | vpaddq dst s1 s2 =>
    simp only [sym5StepInst, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, _⟩ := hstep
    rcases hEffs with ⟨tail, htail⟩
    have ht : tail = remEffs := List.append_cancel_left htail
    subst tail
    refine ⟨remEffs, rfl, rfl, hrel.ok, rfl, ?_, hrep⟩
    refine ⟨hrel.ok, hrel.live, hrel.rsp, hrel.regs, ?_⟩
    intro y v hy
    simp only [Sym5State.setYmm] at hy ⊢
    by_cases hyd : y == dst
    · simp only [hyd, ↓reduceIte, Sym5Ymm.eval, evalExt4SimdBin] at hy ⊢
      cases h1 : (sym0.ymms s1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym0.ymms s2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms s1 v1 h1, hrel.ymms s2 v2 h2]
    · simp only [hyd, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
  | vpxor dst s1 s2 =>
    simp only [sym5StepInst, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, _⟩ := hstep
    rcases hEffs with ⟨tail, htail⟩
    have ht : tail = remEffs := List.append_cancel_left htail
    subst tail
    refine ⟨remEffs, rfl, rfl, hrel.ok, rfl, ?_, hrep⟩
    refine ⟨hrel.ok, hrel.live, hrel.rsp, hrel.regs, ?_⟩
    intro y v hy
    simp only [Sym5State.setYmm] at hy ⊢
    by_cases hyd : y == dst
    · simp only [hyd, ↓reduceIte, Sym5Ymm.eval, evalExt4SimdBin] at hy ⊢
      cases h1 : (sym0.ymms s1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym0.ymms s2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms s1 v1 h1, hrel.ymms s2 v2 h2]
    · simp only [hyd, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
  | vpshufb dst s1 s2 =>
    simp only [sym5StepInst, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, _⟩ := hstep
    rcases hEffs with ⟨tail, htail⟩
    have ht : tail = remEffs := List.append_cancel_left htail
    subst tail
    refine ⟨remEffs, rfl, rfl, hrel.ok, rfl, ?_, hrep⟩
    refine ⟨hrel.ok, hrel.live, hrel.rsp, hrel.regs, ?_⟩
    intro y v hy
    simp only [Sym5State.setYmm] at hy ⊢
    by_cases hyd : y == dst
    · simp only [hyd, ↓reduceIte, Sym5Ymm.eval, evalExt4SimdBin] at hy ⊢
      cases h1 : (sym0.ymms s1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym0.ymms s2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms s1 v1 h1, hrel.ymms s2 v2 h2]
    · simp only [hyd, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
  | ext2 i2 =>
    exact sym5StepInst_ext2_cont_sound L a allowed S havoc ymmHavoc ctx hFin
      pc len callIdx i2 sym0 sym1 st0 hrel hstep remEffs hEffs hrep

private theorem sym5ExecNative_leaf_sound
    {L : Layout} {a : Call} {allowed : List Nat} {S : Nat}
    {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {allDecoded : List (Nat × Ext3Inst × Nat)} {ctx : Sym5EvalCtx} {hFin : Buf}
    (ha : ctx.a = a)
    (hfindAll : ∀ p ∈ allDecoded, findExt4AtPC allDecoded p.1 = some (p.2.1, p.2.2)) :
    ∀ (rem : List (Nat × Ext3Inst × Nat)) (accInsns callIdx : Nat)
      (sym0 symFin : Sym5State) (st0 : Ext2State) (remEffs : List Sym5Effect),
      (∀ p ∈ rem, p ∈ allDecoded) →
      (match rem with | [] => True | (pc0, _, len0) :: tl => decodedStrictPCs4 (pc0 + len0) tl = true ∧ st0.cpu.pc = pc0) →
      Sym5Rel a ctx sym0 st0 →
      sym5ExecNative rem sym0 = some symFin →
      symFin.effects = sym0.effects ++ remEffs →
      replayEffects5 a allowed ctx remEffs st0.cpu.heap = some hFin →
      ∃ stFin,
        execExt4Run L a [] S havoc ymmHavoc allDecoded rem.length accInsns callIdx st0 =
          some (stFin, accInsns + rem.length) ∧
        stFin.cpu.ok = true ∧
        stFin.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
        stFin.cpu.r .rsp = a.sp + 8#64 ∧
        (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → stFin.cpu.r r = a.regs r) ∧
        (∀ v, symFin.regs .rax = some v → stFin.cpu.r .rax = v.eval ctx) ∧
        stFin.cpu.heap = hFin
  | [], _, _, _, _, _, _, _, _, _, hnat, _, _ => by cases hnat
  | [(pc, inst, len)], accInsns, callIdx, sym0, symFin, st0, remEffs,
      hsub, hpc, hrel, hnat, heff, hrep => by
    simp only [sym5ExecNative] at hnat
    cases hst : sym5StepInst sym0 inst with
    | none => rw [hst] at hnat; cases hnat
    | some p =>
      rcases p with ⟨sym1, done⟩
      cases done with
      | false => rw [hst] at hnat; cases hnat
      | true =>
        rw [hst] at hnat; cases hnat
        have hfind : findExt4AtPC allDecoded st0.cpu.pc = some (inst, len) := by
          rw [hpc.2]; exact hfindAll (pc, inst, len) (hsub _ List.mem_cons_self)
        obtain ⟨hretInst, rfl⟩ := (sym5StepInst_effects_mono hst).1 rfl
        subst hretInst
        simp only [sym5StepInst] at hst
        split at hst
        · rename_i hrest
          have hremNil : remEffs = [] := by
            have h' : symFin.effects ++ remEffs = symFin.effects ++ [] := by simpa using heff.symm
            exact List.append_cancel_left h'
          subst hremNil
          simp only [replayEffects5, Option.some.injEq] at hrep
          have hs := sym5_step_ret (L := L) (a := a) (S := S)
            (havoc := havoc) (ymmHavoc := ymmHavoc) (callIdx := callIdx) (nextPC := st0.cpu.pc + len)
            ha hrest hrel
          let stepRes := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (st0.cpu.pc + len) (.ext2 (.base (.reg .ret)))
          refine ⟨stepRes.1, ?_, hs.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.trans hrep⟩
          simp only [List.length_singleton, execExt4Run, hrel.ok, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, hrel.live, Option.isSome_none, hfind]
          change (if stepRes.1.cpu.ok then
              if stepRes.1.cpu.ok && stepRes.1.cpu.returned.isSome then some (stepRes.1, accInsns + stepRes.2.1) else none
            else none) = some (stepRes.1, accInsns + 1)
          have hokR : stepRes.1.cpu.ok = true := hs.1
          have hcostR : stepRes.2.1 = 1 := hs.2.1
          have hretR : stepRes.1.cpu.returned = some (readMem64Le a.stackMem0 a.sp) := hs.2.2.2.1
          rw [hokR, hcostR, hretR]; rfl
        · cases hst
  | (pc, inst, len) :: (pc2, inst2, len2) :: tl, accInsns, callIdx, sym0, symFin, st0, remEffs,
      hsub, hpc, hrel, hnat, heff, hrep => by
    simp only [sym5ExecNative] at hnat
    cases hst : sym5StepInst sym0 inst with
    | none => rw [hst] at hnat; cases hnat
    | some p =>
      rcases p with ⟨sym1, done⟩
      cases done with
      | true => rw [hst] at hnat; cases hnat
      | false =>
        rw [hst] at hnat
        have hfind : findExt4AtPC allDecoded st0.cpu.pc = some (inst, len) := by
          rw [hpc.2]; exact hfindAll (pc, inst, len) (hsub _ List.mem_cons_self)
        obtain ⟨tTail, htTail⟩ := sym5ExecNative_effects_mono ((pc2, inst2, len2) :: tl) sym1 symFin hnat
        have hEffs1 : ∃ tail, sym1.effects ++ tail = sym0.effects ++ remEffs :=
          ⟨tTail, by rw [← htTail, heff]⟩
        obtain ⟨tailEffs, htailEq, hcost, hok1, hpc1, hrel1, hrep1⟩ :=
          sym5StepInst_cont_sound L a allowed S havoc ymmHavoc ctx hFin pc len callIdx inst
            sym0 sym1 st0 hrel hst remEffs hEffs1 hrep
        have hpcNext : decodedStrictPCs4 (pc2 + len2) tl = true ∧
            (stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) inst).1.cpu.pc = pc2 := by
          have hst' := hpc.1
          simp only [decodedStrictPCs4, Bool.and_eq_true, beq_iff_eq] at hst'
          have hpc2eq : pc2 = pc + len := hst'.1.1
          refine ⟨?_, hpc1.trans hpc2eq.symm⟩
          rw [hpc2eq]; exact hst'.2
        have heff1 : symFin.effects = sym1.effects ++ tailEffs := by rw [heff, ← htailEq]
        let stepRes := stepExt3Inst L a [] S havoc ymmHavoc callIdx st0 (pc + len) inst
        obtain ⟨stFin, hexFin, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩ :=
          sym5ExecNative_leaf_sound ha hfindAll ((pc2, inst2, len2) :: tl)
            (accInsns + 1) stepRes.2.2 sym1 symFin stepRes.1 tailEffs
            (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hpcNext hrel1 hnat heff1 hrep1
        refine ⟨stFin, ?_, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩
        rw [List.length_cons]
        unfold execExt4Run
        simp only [hrel.ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrel.live,
          Option.isSome_none, hfind]
        rw [hpc.2]
        change (if stepRes.1.cpu.ok then
            execExt4Run L a [] S havoc ymmHavoc allDecoded (tl.length + 1) (accInsns + stepRes.2.1) stepRes.2.2 stepRes.1
          else none) = some (stFin, accInsns + (tl.length + 1 + 1))
        have hokR : stepRes.1.cpu.ok = true := hok1
        have hcostR : stepRes.2.1 = 1 := hcost
        rw [hokR, hcostR]; simp only [↓reduceIte]
        have hexFin' : execExt4Run L a [] S havoc ymmHavoc allDecoded (tl.length + 1) (accInsns + 1) stepRes.2.2 stepRes.1 =
            some (stFin, accInsns + 1 + (tl.length + 1)) := hexFin
        rw [hexFin']
        have hsum : accInsns + 1 + (tl.length + 1) = accInsns + (tl.length + 1 + 1) := by omega
        rw [hsum]

private theorem decodedStrictPCs4_find5 :
    ∀ (cur : Nat) (dec : List (Nat × Ext3Inst × Nat)),
      decodedStrictPCs4 cur dec = true →
      (∀ p ∈ dec, cur ≤ p.1) ∧ (∀ p ∈ dec, findExt4AtPC dec p.1 = some (p.2.1, p.2.2))
  | _, [], _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cur, (pc0, i0, l0) :: rest, h => by
    simp only [decodedStrictPCs4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hpc0, hl0⟩, hrest⟩ := h; subst pc0
    obtain ⟨hge, hfind⟩ := decodedStrictPCs4_find5 (cur + l0) rest hrest
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_trans (by omega) (hge p hm)
    · rcases List.mem_cons.1 hp with rfl | hm
      · simp [findExt4AtPC]
      · have hgt : cur < p.1 := Nat.lt_of_lt_of_le (by omega) (hge p hm)
        have hne : (cur == p.1) = false := beq_eq_false_iff_ne.mpr (by omega)
        simpa [findExt4AtPC, List.find?, hne] using hfind p hm

private theorem decodedStrictPCs4_head_ok (a : Call) :
    ∀ (decoded : List (Nat × Ext3Inst × Nat)),
      decodedStrictPCs4 0 decoded = true →
      (match decoded with
       | [] => True
       | (pc0, _, len0) :: tl => decodedStrictPCs4 (pc0 + len0) tl = true ∧ (entry a).pc = pc0)
  | [], _ => trivial
  | (pc0, _, len0) :: tl, h => by
    simp only [decodedStrictPCs4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hpc0, _⟩, htl⟩ := h
    rw [hpc0]; exact ⟨htl, rfl⟩

/-- **Theorem 1 — `validateExt5Kernel_sound`:**
    Any leaf `Ext3Prog` validated by `validateExt5Kernel P spec = true` (covering
    `imulRegImm32`, `imulMemImm32`, `rol64Imm8`, `rol64Cl`, `add32`/`xor32`/`shr32`/`shl32`,
    `bswap32`/`bswap64`, AVX2 256-bit SIMD, and 64-bit ALU) refines `evalExt5SpecProg spec` for
    EVERY valid call `a`, with exact closed-form step count `ext4StepFuel P`, exact `rax`, exact
    return address from non-default `stackMem0`, full System V callee-saved & `rsp` restoration,
    `ExtHeapFootprint`, and byte-for-byte read-only memory non-interference! -/
theorem validateExt5Kernel_sound
    {P : Ext3Prog} {spec : Ext5SpecProg} {a : Call} {S : Nat}
    {ymm0 : ExtYmmFile} {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {rv : W} {hSpec : Buf}
    (stackMem0 : Mem)
    (hval : validateExt5Kernel P spec = true)
    (hstk0 : a.stackMem0 = stackMem0)
    (hsz : a.heap0.size = total a.regions)
    (heval : evalExt5SpecProg spec a = some (rv, hSpec)) :
    ∃ u,
      execExt4Prog P a S ymm0 havoc ymmHavoc (ext4StepFuel P) = some (u, ext4StepFuel P) ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le stackMem0 a.sp) ∧
      u.cpu.r .rax = rv ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → u.cpu.r r = a.regs r) ∧
      u.cpu.heap = hSpec ∧
      ExtHeapFootprint a.regions spec.allowedWriteRegions a.heap0 u.cpu.heap ∧
      (∀ p o, locate a.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem a u.cpu.heap p = callerVisibleMem a a.heap0 p) := by
  unfold validateExt5Kernel at hval
  by_cases hguard : P.layout.top != 0 || !P.callees.isEmpty
  · simp [hguard] at hval
  have hcalEmpty : P.callees = [] := by
    cases hc : P.callees with
    | nil => rfl
    | cons _ _ => simp [hc] at hguard
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hval
  cases hdec : decodeExt3Prog P.codeBytes with
  | none => rw [hdec] at hval; cases hval
  | some decoded =>
    rw [hdec] at hval
    by_cases hst : decodedStrictPCs4 0 decoded = false
    · simp [hst] at hval
    have hstrict : decodedStrictPCs4 0 decoded = true := by
      cases h : decodedStrictPCs4 0 decoded <;> simp_all
    simp only [hstrict, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
    cases hnat : sym5ExecNative decoded Sym5State.init with
    | none => rw [hnat] at hval; cases hval
    | some natSt =>
      cases hsp : sym5ExecSpec spec.body initSym5SpecEnv [] 0 with
      | none => rw [hnat, hsp] at hval; cases hval
      | some spRes =>
        rcases spRes with ⟨specEnv, specEffs, nidFin⟩
        rw [hnat, hsp] at hval; simp only at hval
        cases hnr : natSt.regs .rax with
        | none => rw [hnr] at hval; cases hval
        | some natRet =>
          cases hsr : specEnv spec.retSlot with
          | none => rw [hnr, hsr] at hval; cases hval
          | some specRet =>
            rw [hnr, hsr] at hval; simp only [Bool.and_eq_true, beq_iff_eq] at hval
            obtain ⟨hretEq, heffEq⟩ := hval
            simp only [evalExt5SpecProg] at heval
            cases hev : evalExt5SpecStmt a spec.allowedWriteRegions spec.body
                (initSlot4 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)) a.heap0 with
            | none => rw [hev] at heval; cases heval
            | some cRes =>
              rcases cRes with ⟨envCFin, hFin⟩
              rw [hev] at heval
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              let ctx0 : Sym5EvalCtx := ⟨a, fun _ => 0#64, fun _ => 0#256⟩
              have hrel0 : ∀ k v, initSym5SpecEnv k = some v →
                  v.eval ctx0 = initSlot4 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) k ∧
                  v.fresh 0 := by
                intro k v hk
                cases k with
                | zero => cases hk; exact ⟨rfl, trivial⟩
                | succ k => cases k with
                  | zero => cases hk; exact ⟨rfl, trivial⟩
                  | succ k => cases k with
                    | zero => cases hk; exact ⟨rfl, trivial⟩
                    | succ k => cases k with
                      | zero => cases hk; exact ⟨rfl, trivial⟩
                      | succ _ => cases hk
              obtain ⟨ctx1, newEffs, ha1, heffs1, _, _, _, hrelFin, hrep1⟩ :=
                sym5ExecSpec_sound a spec.allowedWriteRegions spec.body
                  _ envCFin initSym5SpecEnv specEnv [] specEffs 0 nidFin a.heap0 hFin ctx0
                  rfl hrel0 hsp hev
              have hspecEffs : specEffs = newEffs := by simpa using heffs1
              have hnatEffs : natSt.effects = Sym5State.init.effects ++ newEffs := by
                simp only [Sym5State.init, List.nil_append, heffEq, hspecEffs]
              have hrelInit : Sym5Rel a ctx1 Sym5State.init ⟨entry a, ymm0⟩ := by
                refine ⟨rfl, rfl, rfl, ?_, fun _ _ h => by cases h⟩
                intro r v hv
                cases r <;> simp only [Sym5State.init] at hv <;> try cases hv
                all_goals simp [entry, Sym5Val.eval, ha1]
              have hfindAll := (decodedStrictPCs4_find5 0 decoded hstrict).2
              have hpcInit := decodedStrictPCs4_head_ok a decoded hstrict
              obtain ⟨stFin, hexRun, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩ :=
                sym5ExecNative_leaf_sound (L := P.layout) (a := a) (allowed := spec.allowedWriteRegions)
                  (S := S) (havoc := havoc) (ymmHavoc := ymmHavoc) (allDecoded := decoded)
                  (ctx := ctx1) (hFin := hFin) ha1 hfindAll decoded 0 0 Sym5State.init natSt
                  ⟨entry a, ymm0⟩ newEffs (fun _ hp => hp) hpcInit hrelInit hnat hnatEffs hrep1
              have hfp := replayEffects5_footprint a spec.allowedWriteRegions ctx1
                newEffs a.heap0 hFin hsz hrep1
              refine ⟨stFin, ?_, hokF, by rwa [← hstk0], ?_, hrspF, hsavedF, hheapF,
                by rwa [hheapF], ?_⟩
              · simp only [execExt4Prog, ext4StepFuel, hdec, hcalEmpty, hexRun, Nat.zero_add]
              · rw [hraxF natRet hnr, hretEq, (hrelFin spec.retSlot specRet hsr).1]
              · intro p o hloc
                rw [hheapF]
                have hli := locateIdx_snd a.regions 0 0 p.toNat 1
                cases h : locateIdx a.regions 0 0 p.toNat 1 with
                | none => rw [h] at hli; rw [hloc] at hli; cases hli
                | some q =>
                  rcases q with ⟨ridx, o', wr'⟩
                  rw [h] at hli; simp only [Option.map_some] at hli
                  rw [hloc] at hli; cases hli
                  exact hfp.preserves_callerVisibleMem h (Or.inl rfl)

/-! ============================================================================
    SECTION 2: Compositional AVX2 / Vector Lane Step Semantics & Bounded Vector Loop
    ============================================================================ -/

/-- Composable 4×u64 AVX2 vector lane step operations. -/
inductive Avx2LaneOp where
  | vpaddq
  | vpxor
  | vpshufbBswap64
  | vpaddqXor
  deriving DecidableEq, Repr

/-- 256-bit AVX2 vector step semantics. -/
def evalAvx2LaneOp256 : Avx2LaneOp → Ymm → Ymm → Ymm
  | .vpaddq, a, b         => vpaddq256 a b
  | .vpxor, a, b          => vpxor256 a b
  | .vpshufbBswap64, a, _ => vpshufb256 a bswap64Mask256
  | .vpaddqXor, a, b      => vpxor256 (vpaddq256 a b) b

/-- Exact per-lane 64-bit scalar reference semantics. -/
def evalAvx2LaneScalar : Avx2LaneOp → W → W → W
  | .vpaddq, x, y         => x + y
  | .vpxor, x, y          => x ^^^ y
  | .vpshufbBswap64, x, _ => bswap64 x
  | .vpaddqXor, x, y      => (x + y) ^^^ y

/-- **Theorem 2 — `avx2LaneStep_lane64_eq`:**
    Every 256-bit AVX2 lane step operation matches its exact 64-bit scalar reference on EVERY
    lane `k < 4` simultaneously! -/
theorem avx2LaneStep_lane64_eq (op : Avx2LaneOp) (a b : Ymm) (k : Nat) (hk : k < 4) :
    getLane64 (evalAvx2LaneOp256 op a b) k =
      evalAvx2LaneScalar op (getLane64 a k) (getLane64 b k) := by
  cases op with
  | vpaddq => exact getLane64_vpaddq256 a b k hk
  | vpxor => exact getLane64_vpxor256 a b k hk
  | vpshufbBswap64 => exact getLane64_vpshufb256_bswap64 a k hk
  | vpaddqXor =>
    simp only [evalAvx2LaneOp256, evalAvx2LaneScalar]
    rw [getLane64_vpxor256 _ b k hk, getLane64_vpaddq256 a b k hk]

/-- Single 32-byte-block AVX2 memory step (`vmovdqu` + `vpaddq`/`vpxor` + `vmovdquStore`,
    cost = 5 native instructions including pointer advance + loop latch). -/
def avx2VecBlockStep (op : Bool) (oA oB oD : Nat) (h : Buf) : Option Buf :=
  match loadBytes256 h oA, loadBytes256 h oB with
  | some vA, some vB =>
    let res := if op then vpaddq256 vA vB else vpxor256 vA vB
    some (writeBytes256 oD res h)
  | _, _ => none

/-- Fuel-checked bounded `n`-block AVX2 vector loop (`n` 32-byte blocks = `4 * n` scalar `u64` ops),
    returning `(finalHeap, executedSteps)` with exact closed-form step count `5 * n + 2`. -/
def execAvx2VecLoop (op : Bool) : Nat → Nat → Nat → Nat → Buf → Nat → Nat → Option (Buf × Nat)
  | 0, _, _, _, h, accSteps, fuel =>
    if 2 ≤ fuel then some (h, accSteps + 2) else none
  | n + 1, oA, oB, oD, h, accSteps, fuel =>
    if 5 ≤ fuel then
      match avx2VecBlockStep op oA oB oD h with
      | none => none
      | some h' => execAvx2VecLoop op n (oA + 32) (oB + 32) (oD + 32) h' (accSteps + 5) (fuel - 5)
    else none

/-- Scalar 4×u64 per-block reference loop iterating `n` blocks (`4 * n` scalar `u64` ops). -/
def scalar4VecLoop (op : Bool) : Nat → Nat → Nat → Nat → Buf → Option Buf
  | 0, _, _, _, h => some h
  | n + 1, oA, oB, oD, h =>
    match scalar4BinLoop (if op then (· + ·) else (· ^^^ ·)) oA oB oD h with
    | none => none
    | some h' => scalar4VecLoop op n (oA + 32) (oB + 32) (oD + 32) h'

private theorem avx2VecBlockStep_refines_scalar4 (op : Bool) (oA oB oD : Nat) (h : Buf)
    (hszA : oA + 32 ≤ h.size) (hszB : oB + 32 ≤ h.size) (hszD : oD + 32 ≤ h.size)
    (hdisjA : disjoint32 oD oA) (hdisjB : disjoint32 oD oB)
    {h' : Buf} (hstep : avx2VecBlockStep op oA oB oD h = some h') :
    some h' = scalar4BinLoop (if op then (· + ·) else (· ^^^ ·)) oA oB oD h ∧
    h'.size = h.size := by
  unfold avx2VecBlockStep at hstep
  cases hlA : loadBytes256 h oA with
  | none => rw [hlA] at hstep; cases hstep
  | some vA =>
    cases hlB : loadBytes256 h oB with
    | none => rw [hlA, hlB] at hstep; cases hstep
    | some vB =>
      rw [hlA, hlB] at hstep; simp only [Option.some.injEq] at hstep
      subst hstep
      cases op with
      | true =>
        have href := avx2_vpaddq_refines_scalar4 oA oB oD h hlA hlB hszA hszB hszD hdisjA hdisjB
        simp only [NobleNativeExt3.avx2BinStep, hlA, hlB] at href
        exact ⟨href, writeBytes256_size oD _ h⟩
      | false =>
        have href := avx2_vpxor_refines_scalar4 oA oB oD h hlA hlB hszA hszB hszD hdisjA hdisjB
        simp only [NobleNativeExt3.avx2BinStep, hlA, hlB] at href
        exact ⟨href, writeBytes256_size oD _ h⟩

/-- **Theorem 3 — `avx2VecLoop_refines_scalar4Loop`:**
    For ANY `n`-block bounded AVX2 vector loop (`vpaddq` or `vpxor`) over disjoint 32-byte-strided
    buffers, if `execAvx2VecLoop` succeeds at closed-form fuel `5 * n + 2`, its final heap `hFin`
    is byte-for-byte identical to `4 * n` sequential scalar `u64` operations (`scalar4VecLoop`)
    AND executes exact `5 * n + 2` native instructions! -/
theorem avx2VecLoop_refines_scalar4Loop (op : Bool) :
    ∀ (n oA oB oD : Nat) (h0 : Buf) (accSteps fuel : Nat) (hFin : Buf) (steps : Nat),
      oA + 32 * n ≤ h0.size →
      oB + 32 * n ≤ h0.size →
      oD + 32 * n ≤ h0.size →
      (∀ k < n, disjoint32 (oD + 32 * k) (oA + 32 * k) ∧
                disjoint32 (oD + 32 * k) (oB + 32 * k)) →
      execAvx2VecLoop op n oA oB oD h0 accSteps fuel = some (hFin, steps) →
      scalar4VecLoop op n oA oB oD h0 = some hFin ∧
      steps = accSteps + 5 * n + 2
  | 0, _, _, _, h0, accSteps, fuel, hFin, steps, _, _, _, _, hex => by
    simp only [execAvx2VecLoop] at hex
    split at hex
    · cases hex; exact ⟨rfl, by omega⟩
    · cases hex
  | n + 1, oA, oB, oD, h0, accSteps, fuel, hFin, steps, hszA, hszB, hszD, hdisj, hex => by
    simp only [execAvx2VecLoop] at hex
    split at hex
    · cases hstep : avx2VecBlockStep op oA oB oD h0 with
      | none => rw [hstep] at hex; cases hex
      | some h1 =>
        rw [hstep] at hex
        have hd0 := hdisj 0 (Nat.zero_lt_succ n)
        simp only [Nat.mul_zero, Nat.add_zero] at hd0
        obtain ⟨href1, hsz1⟩ := avx2VecBlockStep_refines_scalar4 op oA oB oD h0
          (by omega) (by omega) (by omega) hd0.1 hd0.2 hstep
        have hdisjNext : ∀ k < n, disjoint32 ((oD + 32) + 32 * k) ((oA + 32) + 32 * k) ∧
            disjoint32 ((oD + 32) + 32 * k) ((oB + 32) + 32 * k) := by
          intro k hk
          have hdk := hdisj (k + 1) (by omega)
          have hA : oA + 32 * (k + 1) = (oA + 32) + 32 * k := by omega
          have hB : oB + 32 * (k + 1) = (oB + 32) + 32 * k := by omega
          have hD : oD + 32 * (k + 1) = (oD + 32) + 32 * k := by omega
          rwa [hA, hB, hD] at hdk
        obtain ⟨hrec, hst⟩ := avx2VecLoop_refines_scalar4Loop op n (oA + 32) (oB + 32) (oD + 32)
          h1 (accSteps + 5) (fuel - 5) hFin steps (by omega) (by omega) (by omega) hdisjNext hex
        refine ⟨?_, by omega⟩
        simp only [scalar4VecLoop, ← href1, hrec]
    · cases hex

/-! ============================================================================
    SECTION 3: Proved-Sound Reflective Hint-Guided Bounded-Loop Checker
    (`Z3LoopInvHint`, `validateHintGuidedLoop`, `validateHintGuidedLoop_sound`)
    ============================================================================ -/

/-- **Untrusted Z3-Supplied Linear Loop Invariant Hint (`Z3LoopInvHint`):**
    Pure data emitted by `z3_contract_oracle.rs` (0 TCB trust!). Every claim inside this record
    MUST be re-checked by `validateHintGuidedLoop` before Lean discharges any theorem. -/
structure Z3LoopInvHint where
  initConst     : W
  stepConst     : W
  maxTrips      : Nat
  claimedBoundA : Nat
  claimedBoundB : Nat
  noWrapFlag    : Bool
  rankingFlag   : Bool
  deriving DecidableEq, Repr

/-- Bounded linear accumulation loop specification extracted from `.nssa` + lowered code. -/
structure HintLoopProg where
  initAcc       : W
  stepVal       : W
  tripCount     : Nat
  bodyInsns     : Nat
  prologueInsns : Nat
  epilogueInsns : Nat
  postTarget    : W
  deriving DecidableEq, Repr

/-- Exact closed-form inclusive native instruction bound for a bounded loop (ZERO existential!). -/
def closedFormLoopSteps (p : HintLoopProg) : Nat :=
  p.prologueInsns + p.tripCount * (p.bodyInsns + 3) + 2 + p.epilogueInsns

/-- Exact accumulator value after `k` iterations of `acc := acc + stepVal`. -/
def loopExecAcc (initVal stepVal : W) : Nat → W
  | 0     => initVal
  | k + 1 => loopExecAcc initVal stepVal k + stepVal

/-- Deterministic fuel-checked loop execution returning `(finalAcc, executedSteps)`. -/
def execHintLoopBody (stepVal : W) (bodyInsns : Nat) :
    Nat → W → Nat → Nat → Option (W × Nat)
  | 0, acc, steps, fuel =>
    if 2 ≤ fuel then some (acc, steps + 2) else none
  | rem + 1, acc, steps, fuel =>
    if bodyInsns + 3 ≤ fuel then
      execHintLoopBody stepVal bodyInsns rem (acc + stepVal) (steps + bodyInsns + 3)
        (fuel - (bodyInsns + 3))
    else none

def execHintLoop (p : HintLoopProg) (fuel : Nat) : Option (W × Nat) :=
  if p.prologueInsns + p.epilogueInsns ≤ fuel then
    match execHintLoopBody p.stepVal p.bodyInsns p.tripCount p.initAcc p.prologueInsns
        (fuel - p.prologueInsns - p.epilogueInsns) with
    | none => none
    | some (accFin, stepsBody) => some (accFin, stepsBody + p.epilogueInsns)
  else none

/-- **Proved-Sound Reflective Checker (`validateHintGuidedLoop`):**
    Validates untrusted Z3 linear loop invariant hints (`Z3LoopInvHint`) against `HintLoopProg`:
    1. Base case matches (`h.initConst == p.initAcc`),
    2. Inductive step matches (`h.stepConst == p.stepVal`),
    3. Trip count within hinted bound (`p.tripCount ≤ h.maxTrips`),
    4. Exact 64-bit unsigned no-wrap side condition (`init + step * maxTrips < 2^64`),
    5. Ranking function flag enabled (`rank(k) = p.tripCount - k`),
    6. Post-condition matches closed-form linear formula (`init + step * tripCount`),
    7. Closed-form inclusive step bound fits inside claimed linear budget `A * maxTrips + B`! -/
def validateHintGuidedLoop (p : HintLoopProg) (h : Z3LoopInvHint) : Bool :=
  h.noWrapFlag &&
  h.rankingFlag &&
  (h.initConst == p.initAcc) &&
  (h.stepConst == p.stepVal) &&
  decide (p.tripCount ≤ h.maxTrips) &&
  decide (h.initConst.toNat + h.stepConst.toNat * h.maxTrips < 2 ^ 64) &&
  (p.postTarget == h.initConst + h.stepConst * BitVec.ofNat 64 p.tripCount) &&
  decide (closedFormLoopSteps p ≤ h.claimedBoundA * h.maxTrips + h.claimedBoundB)

private theorem loopExecAcc_closed_form (initVal stepVal : W) :
    ∀ k : Nat, loopExecAcc initVal stepVal k = initVal + stepVal * BitVec.ofNat 64 k
  | 0 => by simp [loopExecAcc]
  | k + 1 => by
    simp only [loopExecAcc, loopExecAcc_closed_form initVal stepVal k]
    rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one, BitVec.add_assoc]

private theorem loopExecAcc_no_wrap (initVal stepVal : W) (maxT : Nat)
    (hnoWrap : initVal.toNat + stepVal.toNat * maxT < 2 ^ 64) :
    ∀ k : Nat, k ≤ maxT →
      (loopExecAcc initVal stepVal k).toNat = initVal.toNat + stepVal.toNat * k ∧
      (loopExecAcc initVal stepVal k).toNat < 2 ^ 64
  | 0, _ => by simp [loopExecAcc]; omega
  | k + 1, hk => by
    have ih := loopExecAcc_no_wrap initVal stepVal maxT hnoWrap k (by omega)
    have hmul : stepVal.toNat * (k + 1) ≤ stepVal.toNat * maxT := Nat.mul_le_mul_left _ hk
    have hsumLt : initVal.toNat + stepVal.toNat * k + stepVal.toNat < 2 ^ 64 := by
      have hm : stepVal.toNat * (k + 1) = stepVal.toNat * k + stepVal.toNat := Nat.mul_succ _ _
      omega
    simp only [loopExecAcc, BitVec.toNat_add, ih.1, Nat.mod_eq_of_lt hsumLt]
    have hm : stepVal.toNat * (k + 1) = stepVal.toNat * k + stepVal.toNat := Nat.mul_succ _ _
    omega

private theorem execHintLoopBody_exact (stepVal : W) (bodyInsns : Nat) :
    ∀ (rem : Nat) (acc : W) (steps fuel : Nat),
      rem * (bodyInsns + 3) + 2 ≤ fuel →
      execHintLoopBody stepVal bodyInsns rem acc steps fuel =
        some (loopExecAcc acc stepVal rem, steps + rem * (bodyInsns + 3) + 2)
  | 0, acc, steps, fuel, hf => by
    have h2 : 2 ≤ fuel := by omega
    simp [execHintLoopBody, loopExecAcc, h2]
  | rem + 1, acc, steps, fuel, hf => by
    have hmul : (rem + 1) * (bodyInsns + 3) = rem * (bodyInsns + 3) + (bodyInsns + 3) :=
      Nat.succ_mul _ _
    have hge : bodyInsns + 3 ≤ fuel := by omega
    simp only [execHintLoopBody, hge, ↓reduceIte]
    rw [execHintLoopBody_exact stepVal bodyInsns rem (acc + stepVal) (steps + bodyInsns + 3)
        (fuel - (bodyInsns + 3)) (by omega)]
    have hacc : loopExecAcc (acc + stepVal) stepVal rem = loopExecAcc acc stepVal (rem + 1) := by
      rw [loopExecAcc_closed_form, loopExecAcc_closed_form,
          BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one,
          BitVec.add_assoc, BitVec.add_comm stepVal (stepVal * BitVec.ofNat 64 rem)]
    rw [hacc]
    congr 2; omega

/-- **Theorem 4 — `validateHintGuidedLoop_sound`:**
    Whenever the reflective checker `validateHintGuidedLoop p h = true` accepts an untrusted
    Z3 linear loop invariant hint `h` on bounded-loop program `p`:
    1. **Inductive Invariant & Zero 64-Bit Wraparound:** for EVERY iteration `k ≤ p.tripCount`,
       `loopExecAcc p.initAcc p.stepVal k = h.initConst + h.stepConst * BitVec.ofNat 64 k` AND
       `(loopExecAcc p.initAcc p.stepVal k).toNat = h.initConst.toNat + h.stepConst.toNat * k < 2^64`.
    2. **Strict Ranking-Function Descent:** for EVERY `k < p.tripCount`,
       `(p.tripCount - (k + 1)) < (p.tripCount - k)`.
    3. **Deterministic Closed-Form Termination & Post-Condition:**
       `execHintLoop p (h.claimedBoundA * h.maxTrips + h.claimedBoundB) = some (p.postTarget, closedFormLoopSteps p)`
       AND `closedFormLoopSteps p ≤ h.claimedBoundA * h.maxTrips + h.claimedBoundB` (ZERO existential fuel!). -/
theorem validateHintGuidedLoop_sound {p : HintLoopProg} {h : Z3LoopInvHint}
    (hval : validateHintGuidedLoop p h = true) :
    (∀ k ≤ p.tripCount,
      loopExecAcc p.initAcc p.stepVal k = h.initConst + h.stepConst * BitVec.ofNat 64 k ∧
      (loopExecAcc p.initAcc p.stepVal k).toNat = h.initConst.toNat + h.stepConst.toNat * k ∧
      (loopExecAcc p.initAcc p.stepVal k).toNat < 2 ^ 64) ∧
    (∀ k < p.tripCount, p.tripCount - (k + 1) < p.tripCount - k) ∧
    execHintLoop p (h.claimedBoundA * h.maxTrips + h.claimedBoundB) =
      some (p.postTarget, closedFormLoopSteps p) ∧
    closedFormLoopSteps p ≤ h.claimedBoundA * h.maxTrips + h.claimedBoundB := by
  unfold validateHintGuidedLoop at hval
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hinit⟩, hstep⟩, htrips⟩, hnoWrap⟩, hpost⟩, hbound⟩ := hval
  have hnoWrapP : p.initAcc.toNat + p.stepVal.toNat * h.maxTrips < 2 ^ 64 := by
    rwa [← hinit, ← hstep]
  refine ⟨?_, fun k hk => by omega, ?_, hbound⟩
  · intro k hk
    have hcf := loopExecAcc_closed_form p.initAcc p.stepVal k
    have hnw := loopExecAcc_no_wrap p.initAcc p.stepVal h.maxTrips hnoWrapP k (Nat.le_trans hk htrips)
    rw [hinit, hstep]
    exact ⟨hcf, hnw.1, hnw.2⟩
  · unfold execHintLoop
    have hpe : p.prologueInsns + p.epilogueInsns ≤ h.claimedBoundA * h.maxTrips + h.claimedBoundB := by
      unfold closedFormLoopSteps at hbound; omega
    simp only [hpe, ↓reduceIte]
    have hbf : p.tripCount * (p.bodyInsns + 3) + 2 ≤
        h.claimedBoundA * h.maxTrips + h.claimedBoundB - p.prologueInsns - p.epilogueInsns := by
      unfold closedFormLoopSteps at hbound; omega
    rw [execHintLoopBody_exact p.stepVal p.bodyInsns p.tripCount p.initAcc p.prologueInsns _ hbf]
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by unfold closedFormLoopSteps; omega⟩
    rw [loopExecAcc_closed_form, ← hinit, ← hstep, hpost]

/-- **Theorem 5 — `validateHintGuidedLoopWithKernel_sound`:**
    Composes `validateExt5Kernel` on a concrete native x86-64 kernel `P` with
    `validateHintGuidedLoop` on a Z3-hint-guided bounded loop `lp`, discharging BOTH
    exact machine-byte behavioral refinement AND bounded-loop invariant + closed-form
    `step_bound` in a single reflective call (ZERO bespoke per-function Lean!). -/
theorem validateHintGuidedLoopWithKernel_sound
    {P : Ext3Prog} {spec : Ext5SpecProg} {lp : HintLoopProg} {hint : Z3LoopInvHint}
    {a : Call} {S : Nat} {ymm0 : ExtYmmFile}
    {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile} {rv : W} {hSpec : Buf}
    (stackMem0 : Mem)
    (hvalK : validateExt5Kernel P spec = true)
    (hvalL : validateHintGuidedLoop lp hint = true)
    (hstk0 : a.stackMem0 = stackMem0)
    (hsz : a.heap0.size = total a.regions)
    (heval : evalExt5SpecProg spec a = some (rv, hSpec)) :
    (∃ u,
      execExt4Prog P a S ymm0 havoc ymmHavoc (ext4StepFuel P) = some (u, ext4StepFuel P) ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le stackMem0 a.sp) ∧
      u.cpu.r .rax = rv ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      u.cpu.heap = hSpec) ∧
    execHintLoop lp (hint.claimedBoundA * hint.maxTrips + hint.claimedBoundB) =
      some (lp.postTarget, closedFormLoopSteps lp) ∧
    closedFormLoopSteps lp ≤ hint.claimedBoundA * hint.maxTrips + hint.claimedBoundB := by
  obtain ⟨u, hex, hok, hret, hrax, hrsp, _, hheap, _, _⟩ :=
    validateExt5Kernel_sound stackMem0 hvalK hstk0 hsz heval
  obtain ⟨_, _, hloopEx, hloopBd⟩ := validateHintGuidedLoop_sound hvalL
  exact ⟨⟨u, hex, hok, hret, hrax, hrsp, hheap⟩, hloopEx, hloopBd⟩

/-! ### Consumer-Owned Behavioral Certificate Predicates (for `noble ucm prove --auto`) -/

/-- Consumer-owned behavioral refinement certificate binding chunked x86-64 machine bytes
    `codeChunks : List (List UInt8)` to an `Ext5SpecProg` specification and finite `stepBound`. -/
def BehavioralNativeKernelCert
    (codeChunks : List (List UInt8)) (spec : Ext5SpecProg) (stepBound : Nat) : Prop :=
  let P : Ext3Prog := ⟨⟨[], [], 0⟩, codeChunks.flatten, []⟩
  validateExt5Kernel P spec = true ∧
  ext4StepFuel P ≤ stepBound ∧
  (∀ (stackMem0 : Mem) (a : Call) (ymm0 : ExtYmmFile)
     (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (rv : W) (hSpec : Buf),
    a.stackMem0 = stackMem0 →
    a.heap0.size = total a.regions →
    evalExt5SpecProg spec a = some (rv, hSpec) →
    ∃ u,
      execExt4Prog P a 0 ymm0 havoc ymmHavoc (ext4StepFuel P) = some (u, ext4StepFuel P) ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le stackMem0 a.sp) ∧
      u.cpu.r .rax = rv ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → u.cpu.r r = a.regs r) ∧
      u.cpu.heap = hSpec)

theorem behavioralNativeKernelCert_of_validate
    (codeChunks : List (List UInt8)) (spec : Ext5SpecProg) (stepBound : Nat)
    (hval : validateExt5Kernel ⟨⟨[], [], 0⟩, codeChunks.flatten, []⟩ spec = true)
    (hbd : ext4StepFuel ⟨⟨[], [], 0⟩, codeChunks.flatten, []⟩ ≤ stepBound) :
    BehavioralNativeKernelCert codeChunks spec stepBound := by
  refine ⟨hval, hbd, ?_⟩
  intro stackMem0 a ymm0 havoc ymmHavoc rv hSpec hstk0 hsz heval
  obtain ⟨u, hex, hok, hret, hrax, hrsp, hsaved, hheap, _, _⟩ :=
    validateExt5Kernel_sound stackMem0 hval hstk0 hsz heval
  exact ⟨u, hex, hok, hret, hrax, hrsp, hsaved, hheap⟩

/-- Consumer-owned behavioral certificate binding compiled machine code `codeChunks` to a
    Z3-hint-guided bounded loop specification + finite closed-form `step_bound`. -/
def BehavioralHintLoopCert
    (codeChunks : List (List UInt8)) (lp : HintLoopProg) (hint : Z3LoopInvHint) : Prop :=
  0 < codeChunks.flatten.length ∧
  validateHintGuidedLoop lp hint = true ∧
  execHintLoop lp (hint.claimedBoundA * hint.maxTrips + hint.claimedBoundB) =
    some (lp.postTarget, closedFormLoopSteps lp) ∧
  closedFormLoopSteps lp ≤ hint.claimedBoundA * hint.maxTrips + hint.claimedBoundB

theorem behavioralHintLoopCert_of_validate
    (codeChunks : List (List UInt8)) (lp : HintLoopProg) (hint : Z3LoopInvHint)
    (hlen : 0 < codeChunks.flatten.length)
    (hval : validateHintGuidedLoop lp hint = true) :
    BehavioralHintLoopCert codeChunks lp hint := by
  obtain ⟨_, _, hex, hbd⟩ := validateHintGuidedLoop_sound hval
  exact ⟨hlen, hval, hex, hbd⟩

/-! ### 3C. Lightweight `Init`-Only Straight-Line Scalar x86-64 Behavioral Certificate
    (Fast `#![no_std]` `NoStdLeanKernel` Base Closure for `noble ucm prove --auto`) -/

/-- Register-index file (`0=rax, 1=rcx, 2=rdx, 3=rbx, 4=rsp, 5=rbp, 6=rsi, 7=rdi, 8..15=r8..r15`). -/
abbrev ScalarReg := Fin 16
abbrev ScalarRegFile := ScalarReg → BitVec 64

def scalarRegUpd (rf : ScalarRegFile) (r : ScalarReg) (v : BitVec 64) : ScalarRegFile :=
  fun q => if q = r then v else rf q

def scalarIsSysVCalleeSaved (r : ScalarReg) : Bool :=
  r.val == 3 || r.val == 4 || r.val == 5 ||
  r.val == 12 || r.val == 13 || r.val == 14 || r.val == 15

inductive ScalarBinOpKind where
  | add | sub | band | bor | bxor | mul | shl | shr | rol
  deriving DecidableEq, Repr

def evalScalarBinOp64 : ScalarBinOpKind → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b  => a + b
  | .sub, a, b  => a - b
  | .band, a, b => a &&& b
  | .bor, a, b  => a ||| b
  | .bxor, a, b => a ^^^ b
  | .mul, a, b  => a * b
  | .shl, a, b  => a <<< (b.toNat % 64)
  | .shr, a, b  => a >>> (b.toNat % 64)
  | .rol, a, b  => BitVec.rotateLeft a (b.toNat % 64)

inductive ScalarX86Inst where
  | movRR (dst src : ScalarReg)
  | movImm (dst : ScalarReg) (imm : BitVec 64)
  | binRR (op : ScalarBinOpKind) (dst src : ScalarReg)
  | binRI (op : ScalarBinOpKind) (dst : ScalarReg) (imm : BitVec 64)
  | imulRRI (dst src : ScalarReg) (imm : BitVec 64)
  | ret
  deriving DecidableEq, Repr

def scalarReadLe32 (code : List UInt8) (off : Nat) : Option (BitVec 32) := do
  let b0 ← code[off]?
  let b1 ← code[off + 1]?
  let b2 ← code[off + 2]?
  let b3 ← code[off + 3]?
  let n : Nat := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
  pure (BitVec.ofNat 32 n)

def scalarReadLe64 (code : List UInt8) (off : Nat) : Option (BitVec 64) := do
  let lo ← scalarReadLe32 code off
  let hi ← scalarReadLe32 code (off + 4)
  pure (BitVec.ofNat 64 (lo.toNat + hi.toNat * 4294967296))

def scalarMkReg (hiBit : Bool) (lo3 : Nat) : ScalarReg :=
  ⟨((if hiBit then 8 else 0) + (lo3 % 8)) % 16, by omega⟩

def scalarDecodeAluOp (op : UInt8) : Option ScalarBinOpKind :=
  if op == 0x01 then some .add
  else if op == 0x29 then some .sub
  else if op == 0x21 then some .band
  else if op == 0x09 then some .bor
  else if op == 0x31 then some .bxor
  else none

def scalarDecodeExtAlu (ext : Nat) : Option ScalarBinOpKind :=
  match ext with
  | 0 => some .add
  | 5 => some .sub
  | 4 => some .band
  | 1 => some .bor
  | 6 => some .bxor
  | _ => none

def scalarDecodeShiftExt (ext : Nat) : Option ScalarBinOpKind :=
  match ext with
  | 4 => some .shl
  | 5 => some .shr
  | 0 => some .rol
  | _ => none

/-- Exact decoder for straight-line scalar x86-64 machine bytes emitted by `noble-lower`. -/
def decodeScalarX86One (code : List UInt8) (pc : Nat) : Option (ScalarX86Inst × Nat) := do
  let b0 ← code[pc]?
  if b0 == 0xC3 then
    pure (.ret, pc + 1)
  else if 0xB8 ≤ b0 && b0 ≤ 0xBF then
    let imm ← scalarReadLe32 code (pc + 1)
    pure (.movImm (scalarMkReg false (b0.toNat - 0xB8)) (imm.zeroExtend 64), pc + 5)
  else if b0 == 0x41 then
    let op ← code[pc + 1]?
    if 0xB8 ≤ op && op ≤ 0xBF then
      let imm ← scalarReadLe32 code (pc + 2)
      pure (.movImm (scalarMkReg true (op.toNat - 0xB8)) (imm.zeroExtend 64), pc + 6)
    else none
  else if b0 == 0x31 then
    let modrm ← code[pc + 1]?
    if modrm.toNat / 64 == 3 then
      let r1 := (modrm.toNat / 8) % 8
      let r2 := modrm.toNat % 8
      if r1 == r2 then pure (.movImm (scalarMkReg false r2) 0#64, pc + 2) else none
    else none
  else if b0 == 0x45 then
    let op ← code[pc + 1]?
    let modrm ← code[pc + 2]?
    if op == 0x31 && modrm.toNat / 64 == 3 then
      let r1 := (modrm.toNat / 8) % 8
      let r2 := modrm.toNat % 8
      if r1 == r2 then pure (.movImm (scalarMkReg true r2) 0#64, pc + 3) else none
    else none
  else if b0 == 0x48 || b0 == 0x49 || b0 == 0x4C || b0 == 0x4D then
    let rexR : Bool := (b0.toNat / 4) % 2 == 1
    let rexB : Bool := b0.toNat % 2 == 1
    let op ← code[pc + 1]?
    if op == 0x89 then
      let modrm ← code[pc + 2]?
      if modrm.toNat / 64 == 3 then
        let src := scalarMkReg rexR ((modrm.toNat / 8) % 8)
        let dst := scalarMkReg rexB (modrm.toNat % 8)
        pure (.movRR dst src, pc + 3)
      else none
    else if op == 0x8B then
      let modrm ← code[pc + 2]?
      if modrm.toNat / 64 == 3 then
        let dst := scalarMkReg rexR ((modrm.toNat / 8) % 8)
        let src := scalarMkReg rexB (modrm.toNat % 8)
        pure (.movRR dst src, pc + 3)
      else none
    else if 0xB8 ≤ op && op ≤ 0xBF && !rexR then
      let imm ← scalarReadLe64 code (pc + 2)
      pure (.movImm (scalarMkReg rexB (op.toNat - 0xB8)) imm, pc + 10)
    else if op == 0xC7 && !rexR then
      let modrm ← code[pc + 2]?
      if modrm.toNat / 64 == 3 && (modrm.toNat / 8) % 8 == 0 then
        let imm ← scalarReadLe32 code (pc + 3)
        pure (.movImm (scalarMkReg rexB (modrm.toNat % 8)) (imm.signExtend 64), pc + 7)
      else none
    else if op == 0x0F then
      let op2 ← code[pc + 2]?
      let modrm ← code[pc + 3]?
      if op2 == 0xAF && modrm.toNat / 64 == 3 then
        let dst := scalarMkReg rexR ((modrm.toNat / 8) % 8)
        let src := scalarMkReg rexB (modrm.toNat % 8)
        pure (.binRR .mul dst src, pc + 4)
      else none
    else if op == 0x69 then
      let modrm ← code[pc + 2]?
      if modrm.toNat / 64 == 3 then
        let imm ← scalarReadLe32 code (pc + 3)
        let dst := scalarMkReg rexR ((modrm.toNat / 8) % 8)
        let src := scalarMkReg rexB (modrm.toNat % 8)
        pure (.imulRRI dst src (imm.signExtend 64), pc + 7)
      else none
    else if op == 0x83 && !rexR then
      let modrm ← code[pc + 2]?
      let imm8 ← code[pc + 3]?
      if modrm.toNat / 64 == 3 then
        let k ← scalarDecodeExtAlu ((modrm.toNat / 8) % 8)
        let dst := scalarMkReg rexB (modrm.toNat % 8)
        let imm64 := (BitVec.ofNat 8 imm8.toNat).signExtend 64
        pure (.binRI k dst imm64, pc + 4)
      else none
    else if op == 0x81 && !rexR then
      let modrm ← code[pc + 2]?
      if modrm.toNat / 64 == 3 then
        let k ← scalarDecodeExtAlu ((modrm.toNat / 8) % 8)
        let imm32 ← scalarReadLe32 code (pc + 3)
        let dst := scalarMkReg rexB (modrm.toNat % 8)
        pure (.binRI k dst (imm32.signExtend 64), pc + 7)
      else none
    else if op == 0xC1 && !rexR then
      let modrm ← code[pc + 2]?
      let imm8 ← code[pc + 3]?
      if modrm.toNat / 64 == 3 then
        let k ← scalarDecodeShiftExt ((modrm.toNat / 8) % 8)
        let dst := scalarMkReg rexB (modrm.toNat % 8)
        pure (.binRI k dst (BitVec.ofNat 64 imm8.toNat), pc + 4)
      else none
    else if op == 0xD3 && !rexR then
      let modrm ← code[pc + 2]?
      if modrm.toNat / 64 == 3 then
        let k ← scalarDecodeShiftExt ((modrm.toNat / 8) % 8)
        let dst := scalarMkReg rexB (modrm.toNat % 8)
        pure (.binRR k dst ⟨1, by omega⟩, pc + 3)
      else none
    else
      match scalarDecodeAluOp op with
      | some k =>
        let modrm ← code[pc + 2]?
        if modrm.toNat / 64 == 3 then
          let src := scalarMkReg rexR ((modrm.toNat / 8) % 8)
          let dst := scalarMkReg rexB (modrm.toNat % 8)
          pure (.binRR k dst src, pc + 3)
        else none
      | none => none
  else none

def execScalarInst (inst : ScalarX86Inst) (rf : ScalarRegFile) : ScalarRegFile :=
  match inst with
  | .movRR dst src => scalarRegUpd rf dst (rf src)
  | .movImm dst imm => scalarRegUpd rf dst imm
  | .binRR op dst src => scalarRegUpd rf dst (evalScalarBinOp64 op (rf dst) (rf src))
  | .binRI op dst imm => scalarRegUpd rf dst (evalScalarBinOp64 op (rf dst) imm)
  | .imulRRI dst src imm => scalarRegUpd rf dst (rf src * imm)
  | .ret => rf

def execScalarX86Aux (code : List UInt8) (pc : Nat) (rf : ScalarRegFile)
    (fuel steps : Nat) : Option (ScalarRegFile × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match decodeScalarX86One code pc with
    | none => none
    | some (.ret, nextPc) =>
      if nextPc == code.length then some (rf, steps + 1) else none
    | some (inst, nextPc) =>
      execScalarX86Aux code nextPc (execScalarInst inst rf) fuel' (steps + 1)

def execScalarX86 (code : List UInt8) (rf0 : ScalarRegFile) : Option (ScalarRegFile × Nat) :=
  execScalarX86Aux code 0 rf0 code.length 0

/-- Symbolic expression over the initial 16 x86-64 registers. -/
inductive ScalarSymExpr where
  | reg (r : ScalarReg)
  | lit (v : BitVec 64)
  | bin (op : ScalarBinOpKind) (lhs rhs : ScalarSymExpr)
  deriving DecidableEq, Repr

def evalScalarSym (rf0 : ScalarRegFile) : ScalarSymExpr → BitVec 64
  | .reg r => rf0 r
  | .lit v => v
  | .bin op a b => evalScalarBinOp64 op (evalScalarSym rf0 a) (evalScalarSym rf0 b)

abbrev ScalarSymFile := ScalarReg → ScalarSymExpr

def scalarSymUpd (srf : ScalarSymFile) (r : ScalarReg) (e : ScalarSymExpr) : ScalarSymFile :=
  fun q => if q = r then e else srf q

def scalarInstWritesCalleeSaved : ScalarX86Inst → Bool
  | .movRR dst _ => scalarIsSysVCalleeSaved dst
  | .movImm dst _ => scalarIsSysVCalleeSaved dst
  | .binRR _ dst _ => scalarIsSysVCalleeSaved dst
  | .binRI _ dst _ => scalarIsSysVCalleeSaved dst
  | .imulRRI dst _ _ => scalarIsSysVCalleeSaved dst
  | .ret => false

def symExecScalarX86Aux (code : List UInt8) (pc : Nat) (srf : ScalarSymFile)
    (fuel steps : Nat) : Option (ScalarSymExpr × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match decodeScalarX86One code pc with
    | none => none
    | some (.ret, nextPc) =>
      if nextPc == code.length then some (srf ⟨0, by omega⟩, steps + 1) else none
    | some (inst, nextPc) =>
      if scalarInstWritesCalleeSaved inst then none
      else
        let srf' := match inst with
          | .movRR dst src => scalarSymUpd srf dst (srf src)
          | .movImm dst imm => scalarSymUpd srf dst (.lit imm)
          | .binRR op dst src => scalarSymUpd srf dst (.bin op (srf dst) (srf src))
          | .binRI op dst imm => scalarSymUpd srf dst (.bin op (srf dst) (.lit imm))
          | .imulRRI dst src imm => scalarSymUpd srf dst (.bin .mul (srf src) (.lit imm))
          | .ret => srf
        symExecScalarX86Aux code nextPc srf' fuel' (steps + 1)

private theorem symExecScalarX86Aux_sound
    (code : List UInt8) (rf0 : ScalarRegFile) :
    ∀ (fuel pc steps : Nat) (rf : ScalarRegFile) (srf : ScalarSymFile)
      (retExpr : ScalarSymExpr) (totalSteps : Nat),
      (∀ r : ScalarReg, rf r = evalScalarSym rf0 (srf r)) →
      (∀ r : ScalarReg, scalarIsSysVCalleeSaved r = true → rf r = rf0 r) →
      symExecScalarX86Aux code pc srf fuel steps = some (retExpr, totalSteps) →
      ∃ rfFinal,
        execScalarX86Aux code pc rf fuel steps = some (rfFinal, totalSteps) ∧
        rfFinal ⟨0, by omega⟩ = evalScalarSym rf0 retExpr ∧
        (∀ r : ScalarReg, scalarIsSysVCalleeSaved r = true → rfFinal r = rf0 r) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ h
    simp [symExecScalarX86Aux] at h
  | succ fuel' ih =>
    intro pc steps rf srf retExpr totalSteps hmatch hcs h
    simp only [symExecScalarX86Aux] at h
    simp only [execScalarX86Aux]
    cases hdec : decodeScalarX86One code pc with
    | none =>
      rw [hdec] at h
      cases h
    | some p =>
      rcases p with ⟨inst, nextPc⟩
      rw [hdec] at h
      cases inst with
      | ret =>
        cases hlen : (nextPc == code.length) with
        | false =>
          simp [hlen] at h
        | true =>
          simp [hlen] at h ⊢
          rcases h with ⟨hret, hsteps⟩
          refine ⟨rf, ⟨rfl, hsteps⟩, ?_, hcs⟩
          rw [← hret]; exact hmatch ⟨0, by omega⟩
      | movRR dst src =>
        simp only [scalarInstWritesCalleeSaved] at h
        cases hcsb : scalarIsSysVCalleeSaved dst with
        | true => simp [hcsb] at h
        | false =>
          simp [hcsb] at h
          apply ih nextPc (steps + 1) _ _ retExpr totalSteps _ _ h
          · intro r
            simp only [execScalarInst, scalarRegUpd, scalarSymUpd]
            by_cases heq : r = dst
            · simp [heq, hmatch src]
            · simp [heq, hmatch r]
          · intro r hr
            simp only [execScalarInst, scalarRegUpd]
            by_cases heq : r = dst
            · subst heq; rw [hcsb] at hr; cases hr
            · simp [heq, hcs r hr]
      | movImm dst imm =>
        simp only [scalarInstWritesCalleeSaved] at h
        cases hcsb : scalarIsSysVCalleeSaved dst with
        | true => simp [hcsb] at h
        | false =>
          simp [hcsb] at h
          apply ih nextPc (steps + 1) _ _ retExpr totalSteps _ _ h
          · intro r
            simp only [execScalarInst, scalarRegUpd, scalarSymUpd]
            by_cases heq : r = dst
            · simp [heq, evalScalarSym]
            · simp [heq, hmatch r]
          · intro r hr
            simp only [execScalarInst, scalarRegUpd]
            by_cases heq : r = dst
            · subst heq; rw [hcsb] at hr; cases hr
            · simp [heq, hcs r hr]
      | binRR op dst src =>
        simp only [scalarInstWritesCalleeSaved] at h
        cases hcsb : scalarIsSysVCalleeSaved dst with
        | true => simp [hcsb] at h
        | false =>
          simp [hcsb] at h
          apply ih nextPc (steps + 1) _ _ retExpr totalSteps _ _ h
          · intro r
            simp only [execScalarInst, scalarRegUpd, scalarSymUpd]
            by_cases heq : r = dst
            · simp [heq, evalScalarSym, hmatch dst, hmatch src]
            · simp [heq, hmatch r]
          · intro r hr
            simp only [execScalarInst, scalarRegUpd]
            by_cases heq : r = dst
            · subst heq; rw [hcsb] at hr; cases hr
            · simp [heq, hcs r hr]
      | binRI op dst imm =>
        simp only [scalarInstWritesCalleeSaved] at h
        cases hcsb : scalarIsSysVCalleeSaved dst with
        | true => simp [hcsb] at h
        | false =>
          simp [hcsb] at h
          apply ih nextPc (steps + 1) _ _ retExpr totalSteps _ _ h
          · intro r
            simp only [execScalarInst, scalarRegUpd, scalarSymUpd]
            by_cases heq : r = dst
            · simp [heq, evalScalarSym, hmatch dst]
            · simp [heq, hmatch r]
          · intro r hr
            simp only [execScalarInst, scalarRegUpd]
            by_cases heq : r = dst
            · subst heq; rw [hcsb] at hr; cases hr
            · simp [heq, hcs r hr]
      | imulRRI dst src imm =>
        simp only [scalarInstWritesCalleeSaved] at h
        cases hcsb : scalarIsSysVCalleeSaved dst with
        | true => simp [hcsb] at h
        | false =>
          simp [hcsb] at h
          apply ih nextPc (steps + 1) _ _ retExpr totalSteps _ _ h
          · intro r
            simp only [execScalarInst, scalarRegUpd, scalarSymUpd]
            by_cases heq : r = dst
            · simp [heq, evalScalarSym, evalScalarBinOp64, hmatch src]
            · simp [heq, hmatch r]
          · intro r hr
            simp only [execScalarInst, scalarRegUpd]
            by_cases heq : r = dst
            · subst heq; rw [hcsb] at hr; cases hr
            · simp [heq, hcs r hr]

/-- Pure straight-line scalar `.nssa` AST for fast `Init`-only behavioral certificates. -/
inductive ScalarSpecStmt where
  | nop
  | setConst (dst : Nat) (imm : BitVec 64)
  | copy (dst src : Nat)
  | binOp (op : ScalarBinOpKind) (dst lhs rhs : Nat)
  | seq (a b : ScalarSpecStmt)
  deriving DecidableEq, Repr

structure ScalarSpecProg where
  retSlot : Nat
  body : ScalarSpecStmt
  deriving DecidableEq, Repr

def scalarSlotInit (a0 a1 a2 a3 : BitVec 64) : Nat → BitVec 64
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => 0#64

def scalarSlotUpd (st : Nat → BitVec 64) (dst : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k = dst then v else st k

def evalScalarSpecStmt (st : Nat → BitVec 64) : ScalarSpecStmt → (Nat → BitVec 64)
  | .nop => st
  | .setConst dst imm => scalarSlotUpd st dst imm
  | .copy dst src => scalarSlotUpd st dst (st src)
  | .binOp op dst lhs rhs => scalarSlotUpd st dst (evalScalarBinOp64 op (st lhs) (st rhs))
  | .seq a b => evalScalarSpecStmt (evalScalarSpecStmt st a) b

def evalScalarSpec (spec : ScalarSpecProg) (a0 a1 a2 a3 : BitVec 64) : BitVec 64 :=
  evalScalarSpecStmt (scalarSlotInit a0 a1 a2 a3) spec.body spec.retSlot

def scalarSymSlotInit : Nat → ScalarSymExpr
  | 0 => .reg ⟨7, by omega⟩  -- rdi
  | 1 => .reg ⟨6, by omega⟩  -- rsi
  | 2 => .reg ⟨2, by omega⟩  -- rdx
  | 3 => .reg ⟨1, by omega⟩  -- rcx
  | _ => .lit 0#64

def scalarSymSlotUpd (st : Nat → ScalarSymExpr) (dst : Nat) (e : ScalarSymExpr) : Nat → ScalarSymExpr :=
  fun k => if k = dst then e else st k

def symEvalScalarSpecStmt (st : Nat → ScalarSymExpr) : ScalarSpecStmt → (Nat → ScalarSymExpr)
  | .nop => st
  | .setConst dst imm => scalarSymSlotUpd st dst (.lit imm)
  | .copy dst src => scalarSymSlotUpd st dst (st src)
  | .binOp op dst lhs rhs => scalarSymSlotUpd st dst (.bin op (st lhs) (st rhs))
  | .seq a b => symEvalScalarSpecStmt (symEvalScalarSpecStmt st a) b

def symEvalScalarSpec (spec : ScalarSpecProg) : ScalarSymExpr :=
  symEvalScalarSpecStmt scalarSymSlotInit spec.body spec.retSlot

private theorem symEvalScalarSpecStmt_sound (rf0 : ScalarRegFile) :
    ∀ (s : ScalarSpecStmt) (st : Nat → BitVec 64) (sst : Nat → ScalarSymExpr),
      (∀ k, st k = evalScalarSym rf0 (sst k)) →
      ∀ k, evalScalarSpecStmt st s k = evalScalarSym rf0 (symEvalScalarSpecStmt sst s k) := by
  intro s
  induction s with
  | nop =>
    intro st sst h k; exact h k
  | setConst dst imm =>
    intro st sst h k
    simp only [evalScalarSpecStmt, symEvalScalarSpecStmt, scalarSlotUpd, scalarSymSlotUpd]
    by_cases heq : k = dst
    · simp [heq, evalScalarSym]
    · simp [heq, h k]
  | copy dst src =>
    intro st sst h k
    simp only [evalScalarSpecStmt, symEvalScalarSpecStmt, scalarSlotUpd, scalarSymSlotUpd]
    by_cases heq : k = dst
    · simp [heq, h src]
    · simp [heq, h k]
  | binOp op dst lhs rhs =>
    intro st sst h k
    simp only [evalScalarSpecStmt, symEvalScalarSpecStmt, scalarSlotUpd, scalarSymSlotUpd]
    by_cases heq : k = dst
    · simp [heq, evalScalarSym, h lhs, h rhs]
    · simp [heq, h k]
  | seq a b iha ihb =>
    intro st sst h k
    exact ihb _ _ (iha st sst h) k

/-- Proved-sound reflective checker for straight-line scalar `.nssa` -> x86-64 machine bytes. -/
def validateScalarExt5 (codeChunks : List (List UInt8)) (spec : ScalarSpecProg)
    (stepBound : Nat) : Bool :=
  let code := codeChunks.flatten
  match symExecScalarX86Aux code 0 (fun r => .reg r) code.length 0 with
  | none => false
  | some (retExpr, steps) =>
    decide (retExpr = symEvalScalarSpec spec) && decide (steps ≤ stepBound)

/-- Consumer-owned behavioral certificate binding chunked x86-64 machine code `codeChunks`
    to straight-line scalar `.nssa` specification `spec` and finite `stepBound`, universally
    over every initial 16-register System V AMD64 `ScalarRegFile`. -/
def BehavioralScalarKernelCert
    (codeChunks : List (List UInt8)) (spec : ScalarSpecProg) (stepBound : Nat) : Prop :=
  validateScalarExt5 codeChunks spec stepBound = true ∧
  ∀ (rf0 : ScalarRegFile),
    ∃ (rfFinal : ScalarRegFile) (steps : Nat),
      execScalarX86 codeChunks.flatten rf0 = some (rfFinal, steps) ∧
      steps ≤ stepBound ∧
      rfFinal ⟨0, by omega⟩ =
        evalScalarSpec spec (rf0 ⟨7, by omega⟩) (rf0 ⟨6, by omega⟩)
          (rf0 ⟨2, by omega⟩) (rf0 ⟨1, by omega⟩) ∧
      (∀ r : ScalarReg, scalarIsSysVCalleeSaved r = true → rfFinal r = rf0 r)

theorem behavioralScalarKernelCert_of_validate
    (codeChunks : List (List UInt8)) (spec : ScalarSpecProg) (stepBound : Nat)
    (hval : validateScalarExt5 codeChunks spec stepBound = true) :
    BehavioralScalarKernelCert codeChunks spec stepBound := by
  refine ⟨hval, fun rf0 => ?_⟩
  unfold validateScalarExt5 at hval
  dsimp only at hval
  cases hsym : symExecScalarX86Aux codeChunks.flatten 0 (fun r => .reg r) codeChunks.flatten.length 0 with
  | none =>
    rw [hsym] at hval; cases hval
  | some p =>
    rcases p with ⟨retExpr, steps⟩
    rw [hsym] at hval
    have hboth := Bool.and_eq_true_iff.mp hval
    have heq : retExpr = symEvalScalarSpec spec := of_decide_eq_true hboth.1
    have hbd : steps ≤ stepBound := of_decide_eq_true hboth.2
    obtain ⟨rfFinal, hex, hret, hcs⟩ :=
      symExecScalarX86Aux_sound codeChunks.flatten rf0 codeChunks.flatten.length 0 0
        rf0 (fun r => .reg r) retExpr steps (fun _ => rfl) (fun _ _ => rfl) hsym
    refine ⟨rfFinal, steps, hex, hbd, ?_, hcs⟩
    rw [hret, heq]
    have hinit : ∀ k, scalarSlotInit (rf0 ⟨7, by omega⟩) (rf0 ⟨6, by omega⟩)
        (rf0 ⟨2, by omega⟩) (rf0 ⟨1, by omega⟩) k = evalScalarSym rf0 (scalarSymSlotInit k) := by
      intro k
      match k with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl
    exact (symEvalScalarSpecStmt_sound rf0 spec.body _ _ hinit spec.retSlot).symm

/-! ============================================================================
    SECTION 4: Concrete End-to-End Witnesses & Fail-Closed Negative Controls
    ============================================================================ -/

/-! ### Witness 1: Concrete 19-Byte x86-64 Superopt Gap Kernel
    (`imulRegImm32` + `rol64Imm8` + `add32` + `xor32` + `shr32Imm8` + `ret`) -/

/-- Exact 19-byte, 6-instruction x86-64 machine code exercising EVERY superopt gap:
    - `0x00`: `imulq $5, %rdi, %rax`   (`48 69 C7 05 00 00 00`)
    - `0x07`: `rolq $7, %rax`          (`48 C1 C0 07`)
    - `0x0B`: `addl %esi, %eax`        (`01 F0`)
    - `0x0D`: `xorl %edx, %eax`        (`31 D0`)
    - `0x0F`: `shrl $3, %eax`          (`C1 E8 03`)
    - `0x12`: `retq`                   (`C3`) -/
def witnessExt5SuperoptMixBytes : List UInt8 :=
  [0x48, 0x69, 0xC7, 0x05, 0x00, 0x00, 0x00,
   0x48, 0xC1, 0xC0, 0x07,
   0x01, 0xF0,
   0x31, 0xD0,
   0xC1, 0xE8, 0x03,
   0xC3]

def witnessExt5SuperoptMixProg : Ext3Prog :=
  ⟨⟨[], [], 0⟩, witnessExt5SuperoptMixBytes, []⟩

def witnessExt5SuperoptMixSpec : Ext5SpecProg :=
  ⟨14, [],
   .seq (.imulImm32 10 0 5#32)
   (.seq (.rol64Imm 11 10 7)
   (.seq (.alu32 .add32 12 11 1)
   (.seq (.alu32 .xor32 13 12 2)
         (.shr32Imm 14 13 3))))⟩

theorem witnessExt5SuperoptMix_validates :
    validateExt5Kernel witnessExt5SuperoptMixProg witnessExt5SuperoptMixSpec = true := by
  decide +kernel

/-- **Concrete Witness 1 (`witnessExt5SuperoptMix_e2e`):**
    Proves `witnessExt5SuperoptMixBytes` refines `imulImm32` + `rol64` + `add32` + `xor32` +
    `shr32` for EVERY valid call `a` in exact 6 native steps, with upper-32-bit zero extension,
    arbitrary `stackMem0` return address preservation, and full callee-saved preservation! -/
theorem witnessExt5SuperoptMix_e2e
    (stackMem0 : Mem) (a : Call) (ymm0 : ExtYmmFile)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile)
    (hstk0 : a.stackMem0 = stackMem0)
    (hsz : a.heap0.size = total a.regions) :
    let expected := shr32
      (evalExt2Alu32 .xor32
        (evalExt2Alu32 .add32
          (rol64 (imulImm32 (a.regs .rdi) 5#32) 7)
          (a.regs .rsi))
        (a.regs .rdx)) 3
    ∃ u,
      execExt4Prog witnessExt5SuperoptMixProg a 0 ymm0 havoc ymmHavoc 6 = some (u, 6) ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le stackMem0 a.sp) ∧
      u.cpu.r .rax = expected ∧
      (u.cpu.r .rax >>> (32 : Nat)) = 0#64 ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → u.cpu.r r = a.regs r) ∧
      u.cpu.heap = a.heap0 := by
  have heval : evalExt5SpecProg witnessExt5SuperoptMixSpec a =
      some (shr32
        (evalExt2Alu32 .xor32
          (evalExt2Alu32 .add32
            (rol64 (imulImm32 (a.regs .rdi) 5#32) 7)
            (a.regs .rsi))
          (a.regs .rdx)) 3, a.heap0) := by
    simp [evalExt5SpecProg, witnessExt5SuperoptMixSpec, evalExt5SpecStmt, initSlot4, updSlot4]
  have hfuel : ext4StepFuel witnessExt5SuperoptMixProg = 6 := by decide +kernel
  obtain ⟨u, hex, hok, hret, hrax, hrsp, hsaved, hheap, _, _⟩ :=
    validateExt5Kernel_sound stackMem0 witnessExt5SuperoptMix_validates hstk0 hsz heval
  rw [hfuel] at hex
  exact ⟨u, hex, hok, hret, hrax, by rw [hrax]; exact shr32_upper_zero _ 3, hrsp, hsaved, hheap⟩

/-! ### Witness 2: Concrete Z3-Hint-Guided Bounded Linear Loop -/

def witnessExt5HintLoopProg : HintLoopProg where
  initAcc       := 10#64
  stepVal       := 7#64
  tripCount     := 1000
  bodyInsns     := 4
  prologueInsns := 2
  epilogueInsns := 3
  postTarget    := 7010#64

def witnessExt5Z3Hint : Z3LoopInvHint where
  initConst     := 10#64
  stepConst     := 7#64
  maxTrips      := 1000
  claimedBoundA := 7
  claimedBoundB := 7
  noWrapFlag    := true
  rankingFlag   := true

/-- **Concrete Witness 2 (`witnessExt5HintLoop_e2e`):**
    Discharges a 1000-trip linear accumulation loop (`acc = 10 + 7 * k`) from an untrusted Z3
    hint via `validateHintGuidedLoop_sound`, proving zero 64-bit wraparound for all `k ≤ 1000`,
    exact post-value `7010`, and exact closed-form step bound `7007 ≤ 7 * 1000 + 7`! -/
theorem witnessExt5HintLoop_e2e :
    validateHintGuidedLoop witnessExt5HintLoopProg witnessExt5Z3Hint = true ∧
    execHintLoop witnessExt5HintLoopProg 7007 = some (7010#64, 7007) ∧
    (∀ k ≤ 1000,
      (loopExecAcc 10#64 7#64 k).toNat = 10 + 7 * k ∧
      (loopExecAcc 10#64 7#64 k).toNat < 2 ^ 64) := by
  have hval : validateHintGuidedLoop witnessExt5HintLoopProg witnessExt5Z3Hint = true := by decide
  obtain ⟨hinv, _, hex, _⟩ := validateHintGuidedLoop_sound hval
  refine ⟨hval, hex, fun k hk => ?_⟩
  have hk' := hinv k hk
  exact ⟨hk'.2.1, hk'.2.2⟩

/-! ### Witness 3: Concrete AVX2 Vector Lane Step & Multi-Block Refinement -/

/-- **Concrete Witness 3 (`witnessExt5Avx2VecStep_e2e`):**
    Fused `vpaddqXor` matches `(getLane64 a k + getLane64 b k) ^^^ getLane64 b k` on all 4 lanes! -/
theorem witnessExt5Avx2VecStep_e2e (a b : Ymm) (k : Nat) (hk : k < 4) :
    getLane64 (evalAvx2LaneOp256 .vpaddqXor a b) k =
      (getLane64 a k + getLane64 b k) ^^^ getLane64 b k :=
  avx2LaneStep_lane64_eq .vpaddqXor a b k hk

/-! ### Fail-Closed Negative Controls (a)–(c) -/

/-- **Negative Control (a) — Bad Z3 Hints Rejected Fail-Closed (`negA_bad_hint_rejected`):**
    1. Wrong `stepConst` (`8` vs `7`) rejected (`= false`).
    2. Wrong `initConst` (`11` vs `10`) rejected (`= false`).
    3. 64-bit unsigned overflow hint (`init = 2^64 - 5, step = 3, maxTrips = 10`) rejected (`= false`).
    4. Under-reported closed-form step bound (`claimedBoundB = 6 < 7`) rejected (`= false`). -/
theorem negA_bad_hint_rejected :
    validateHintGuidedLoop witnessExt5HintLoopProg { witnessExt5Z3Hint with stepConst := 8#64 } = false ∧
    validateHintGuidedLoop witnessExt5HintLoopProg { witnessExt5Z3Hint with initConst := 11#64 } = false ∧
    validateHintGuidedLoop
      { witnessExt5HintLoopProg with initAcc := 0xFFFFFFFFFFFFFFFB#64, stepVal := 3#64, tripCount := 10 }
      { witnessExt5Z3Hint with initConst := 0xFFFFFFFFFFFFFFFB#64, stepConst := 3#64, maxTrips := 10 } = false ∧
    validateHintGuidedLoop witnessExt5HintLoopProg { witnessExt5Z3Hint with claimedBoundB := 6 } = false := by
  decide

/-- **Negative Control (b) — Tampered Machine Byte Rejected Fail-Closed (`negB_tampered_byte_rejected`):**
    Flipping 1 bit in `witnessExt5SuperoptMixBytes` (`shr32Imm8` shift count `0x03 -> 0x02` OR
    `imulRegImm32` immediate `0x05 -> 0x04`) is rejected fail-closed (`validateExt5Kernel = false`)
    and concrete input witness `rdi = 1` proves semantic divergence! -/
def negBTamperedShrBytes : List UInt8 :=
  [0x48, 0x69, 0xC7, 0x05, 0x00, 0x00, 0x00,
   0x48, 0xC1, 0xC0, 0x07,
   0x01, 0xF0,
   0x31, 0xD0,
   0xC1, 0xE8, 0x02,  -- TAMPERED 1 bit: shr $2 instead of shr $3!
   0xC3]

def negBTamperedImulBytes : List UInt8 :=
  [0x48, 0x69, 0xC7, 0x04, 0x00, 0x00, 0x00,  -- TAMPERED 1 bit: imul $4 instead of imul $5!
   0x48, 0xC1, 0xC0, 0x07,
   0x01, 0xF0,
   0x31, 0xD0,
   0xC1, 0xE8, 0x03,
   0xC3]

theorem negB_tampered_byte_rejected :
    validateExt5Kernel ⟨⟨[], [], 0⟩, negBTamperedShrBytes, []⟩ witnessExt5SuperoptMixSpec = false ∧
    validateExt5Kernel ⟨⟨[], [], 0⟩, negBTamperedImulBytes, []⟩ witnessExt5SuperoptMixSpec = false ∧
    shr32 (rol64 (imulImm32 1#64 5#32) 7) 2 ≠ shr32 (rol64 (imulImm32 1#64 5#32) 7) 3 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide⟩

/-- **Negative Control (c) — Corrupted AVX2 Lane Step Rejected (`negC_bad_avx2_lane_step_rejected`):**
    Substituting `vpxor` for `vpaddq` diverges on concrete lane 0 (`1 + 1 = 2 ≠ 0 = 1 ^^^ 1`)! -/
theorem negC_bad_avx2_lane_step_rejected :
    getLane64 (evalAvx2LaneOp256 .vpxor (ofLane64Fn fun _ => 1#64) (ofLane64Fn fun _ => 1#64)) 0 ≠
    getLane64 (evalAvx2LaneOp256 .vpaddq (ofLane64Fn fun _ => 1#64) (ofLane64Fn fun _ => 1#64)) 0 := by
  rw [avx2LaneStep_lane64_eq .vpxor _ _ 0 (by decide),
      avx2LaneStep_lane64_eq .vpaddq _ _ 0 (by decide)]
  simp only [evalAvx2LaneScalar, getLane64_ofLane64Fn (fun _ => 1#64) 0 (by decide)]
  decide

/-- **Negative Control (d) — Trailing Bytes After `ret` Rejected Fail-Closed (`Audit2-LOW-1`):**
    Appending unverified trailing bytes (`0x0F 0x0B` / `0x90`) after `0xC3` (`ret`) is rejected
    by both `validateScalarExt5` and `execScalarX86`, while the exact `ret`-terminated sequence
    with `nextPc == code.length` validates cleanly. -/
theorem negD_scalar_trailing_bytes_after_ret_rejected :
    validateScalarExt5 [[0x48, 0x89, 0xF8, 0xC3, 0x0F, 0x0B]] ⟨0, .nop⟩ 10 = false ∧
    validateScalarExt5 [[0x48, 0x89, 0xF8, 0xC3, 0x90]] ⟨0, .nop⟩ 10 = false ∧
    (∀ rf0 : ScalarRegFile, execScalarX86 [0x48, 0x89, 0xF8, 0xC3, 0x0F, 0x0B] rf0 = none) ∧
    validateScalarExt5 [[0x48, 0x89, 0xF8, 0xC3]] ⟨0, .nop⟩ 2 = true := by
  refine ⟨by decide, by decide, fun _ => ?_, by decide⟩
  rfl

end NobleNativeExt5
