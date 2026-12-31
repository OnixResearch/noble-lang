import NobleNativeRefineExt3

/-!
# Composed Non-Leaf `call_sw` + Big-Endian + SIMD Validator & Closed-Form Bound Synthesis (`NobleNativeRefineExt4`)

Pure Lean 4.35 (`0 sorry`, `0 axiom`, `0 partial`, `0 unsafe`, `0 native_decide`, `0 bv_decide`;
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`) extension over
`NobleNativeRefineExt3` discharging the remaining general-purpose compiler-refinement boundaries:

1. **Composed Non-Leaf `call_sw` + Big-Endian (`loadBE`/`storeBE`/`bswap`) + AVX2 SIMD Validator
   (`validateComposedExt4`, `validateComposedExt4_sound`):**
   - Lifts translation validation beyond `L.frame = 0` leaf programs to **non-leaf callers with
     non-zero stack frames** (`pushReg`/`popReg` saving and restoring System V callee-saved
     registers across `callRel32` sites while enforcing 16-byte System V stack alignment
     `(a.sp - w L.frame).toNat % 16 = 0` and volatile `ymm0..ymm15` havoc!).
   - Unifies `Ext3Inst` machine execution (`vpaddq`, `vpxor`, `vpshufb`, `vmovdquLoad`,
     `vmovdquStore`, `vpcmpeqb`, `vpmovmskb`, `vzeroupper`, `bswap32`, `bswap64`, `rol64`,
     `imul`, 32/64-bit ALU, `pushReg`/`popReg`, `callRel32`) with exact source semantics,
     caller-frame & callee-saved restoration, explicit non-default `stackMem0 : Mem` return
     address preservation, `ExtHeapFootprint`, and byte-for-byte read-only memory non-interference.
2. **Closed-Form Step-Bound & Stack-Bound Synthesis (`synthStepBound`, `synthStackBound`,
   `synthClosedFormBounds_sound`):**
   - Eliminates existential fuel (`∃ fuel, ...`) completely via explicit computable closed-form
     functions `synthStepBound` and `synthStackBound` over straight-line, conditional, bounded-loop,
     and stratified depth-2 `call_sw` call graphs (`top -> mid -> leaf`).
   - Proves deterministic termination at exact fuel `synthStepBound cg p S`, executed steps
     `≤ synthStepBound cg p S`, and observed peak stack `≤ synthStackBound cg p`, plus affine
     closed-form correspondence (`A * S + B`) matching `native_refine_cli.rs`.
3. **Concrete End-to-End Witnesses & Fail-Closed Negative Controls:**
   - **Witness A:** 40-byte, 16-instruction non-leaf x86-64 big-endian wire-framing caller
     (`L.frame = 24`, `push/pop rbx, r12, r13`, `loadBE64`, certified `call_sw`, `xor`, `storeBE64`,
     verified bit-exact by `llvm-mc 21.1.8`) with exact closed-form bounds `29 + 4 * S` inclusive
     instructions and `96 + 8 * S` peak stack bytes.
   - **Witness B:** 21-byte AVX2 `vmovdqu` + `vpaddq` + `vmovdquStore` + `vzeroupper` kernel
     validated end-to-end by `validateComposedExt4_sound`.
   - **Witness C:** Stratified depth-2 `call_sw` + bounded-loop program with exact closed-form
     `synthStepBound` and `synthStackBound`.
   - **Negative Controls (a)–(c):** (a) under-reported step bound rejected fail-closed,
     (b) uncertified/clobbering callee rejected fail-closed, (c) mismatched `bswap` endianness
     rejected fail-closed.

Zero core types (`Region`, `Layout`, `Call`, `Cpu`, `Mem`, `X86Flags`, `Gpr`, `AluOp`, `ShiftOp`,
`CondCode`, `RegFile`, `Buf`, `Ymm`, `YmmReg`, `Ext2Inst`, `Ext3Inst`, `CalleeRegionContract`)
are re-declared here.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleNativeExt4

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le evalAluOp applyRel32)
open X86_64ScalarSuperoptSem (W Address Width Inst)
open NobleNative (Layout Region Call Cpu Buf w locate total entry put save arith
  callerVisibleMem w_toNat writeBytes writeBytes_size loadBytes)
open NobleNativeExt (ExtAlu32Op ExtDispKind ExtHeapFootprint ExtYmmFile
  bswap32 bswap64 rol64 imulImm32 evalAlu32 locateIdx locateIdx_snd
  regionsWritable loadBytes256 writeBytes256 writeBytes_footprint writeBytes256_footprint)
open X86_64Avx2Sem (Ymm YmmReg)
open NobleNativeExt2 (Ext2Alu32Op evalExt2Alu32 Ext2Inst CalleeRegionContract
  CalleeRegionCertified Ext2State findCallee2ByPC stepExt2Inst vpcmpeqb256 vpmovmskb256
  witness4Callee witness4Callee_certified)
open NobleNativeExt3 (Ext3Inst Ext3Callee Ext3Prog decodeExt3Prog stepExt3Inst
  stepCallSwContract vpaddq256 vpxor256 vpshufb256 getLane64 avx2_vpaddq_refines_scalar4
  scalar4BinLoop disjoint32)

/-! ============================================================================
    SECTION 1: Non-Leaf `Ext4` Machine Execution & Composed Symbolic Validator
    ============================================================================ -/

def findExt4AtPC (decoded : List (Nat × Ext3Inst × Nat)) (pc : Nat) : Option (Ext3Inst × Nat) :=
  match decoded.find? (fun p => p.1 == pc) with
  | some (_, inst, len) => some (inst, len)
  | none => none

/-- Deterministic machine execution of a decoded `Ext3Prog` accumulating exact
    `ResourceUnit.InclusiveNativeInstructions` with full SysV GPR & volatile YMM havoc. -/
def execExt4Run (L : Layout) (a : Call) (callees : List Ext3Callee) (S : Nat)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile)
    (decoded : List (Nat × Ext3Inst × Nat)) :
    Nat → Nat → Nat → Ext2State → Option (Ext2State × Nat)
  | 0, accInsns, _, st =>
    if st.cpu.ok && st.cpu.returned.isSome then some (st, accInsns) else none
  | fuel + 1, accInsns, callIdx, st =>
    if !st.cpu.ok then none
    else if st.cpu.returned.isSome then some (st, accInsns)
    else
      match findExt4AtPC decoded st.cpu.pc with
      | none => none
      | some (inst, len) =>
        let (st', cost, callIdx') :=
          stepExt3Inst L a callees S havoc ymmHavoc callIdx st (st.cpu.pc + len) inst
        if st'.cpu.ok then
          execExt4Run L a callees S havoc ymmHavoc decoded fuel (accInsns + cost) callIdx' st'
        else none

def execExt4Prog (P : Ext3Prog) (a : Call) (S : Nat) (ymm0 : ExtYmmFile)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) (fuel : Nat) :
    Option (Ext2State × Nat) :=
  match decodeExt3Prog P.codeBytes with
  | none => none
  | some decoded =>
    execExt4Run P.layout a P.callees S havoc ymmHavoc decoded fuel 0 0 ⟨entry a, ymm0⟩

/-- Exact computable inclusive instruction bound over decoded `Ext3Inst` stream (ZERO existential). -/
def sumExt4InstBounds (callees : List Ext3Callee) (S : Nat) :
    List (Nat × Ext3Inst × Nat) → Nat
  | [] => 0
  | (pc, .ext2 (.callRel32 rel), len) :: rest =>
    let cost := match applyRel32 (pc + len) rel with
      | some target =>
        match findCallee2ByPC callees 0 target with
        | some (_, c) => 1 + c.stepBoundFn S + 1
        | none => 0
      | none => 0
    cost + sumExt4InstBounds callees S rest
  | _ :: rest => 1 + sumExt4InstBounds callees S rest

/-- Exact computable peak stack bytes required across caller frame `L.frame` and all `call_sw` sites. -/
def maxExt4PeakStack (L : Layout) (callees : List Ext3Callee) (S : Nat) :
    List (Nat × Ext3Inst × Nat) → Nat
  | [] => L.frame
  | (pc, .ext2 (.callRel32 rel), len) :: rest =>
    let cPeak := match applyRel32 (pc + len) rel with
      | some target =>
        match findCallee2ByPC callees 0 target with
        | some (_, c) => L.frame + 8 + c.peakStackFn S
        | none => L.frame
      | none => L.frame
    max cPeak (maxExt4PeakStack L callees S rest)
  | _ :: rest => maxExt4PeakStack L callees S rest

def ext4InclusiveBound (P : Ext3Prog) (S : Nat) : Nat :=
  match decodeExt3Prog P.codeBytes with
  | none => 0
  | some decoded => sumExt4InstBounds P.callees S decoded

def ext4PeakStack (P : Ext3Prog) (S : Nat) : Nat :=
  match decodeExt3Prog P.codeBytes with
  | none => P.layout.frame
  | some decoded => maxExt4PeakStack P.layout P.callees S decoded

def ext4StepFuel (P : Ext3Prog) : Nat :=
  match decodeExt3Prog P.codeBytes with
  | none => 0
  | some decoded => decoded.length

/-! ### Composed Source Specification IR (`Ext4SpecStmt`, `Ext4SpecProg`) -/

inductive Ext4SimdBinOp where
  | vpaddq | vpxor | vpshufb
  deriving DecidableEq, Repr

def evalExt4SimdBin : Ext4SimdBinOp → Ymm → Ymm → Ymm
  | .vpaddq, a, b  => vpaddq256 a b
  | .vpxor, a, b   => vpxor256 a b
  | .vpshufb, a, b => vpshufb256 a b

/-- Composed source specification statements unifying 64-bit/32-bit ALU, big-endian wire ops,
    AVX2 256-bit SIMD memory-to-memory ops (`vpaddq`/`vpxor`/`vpshufb`/`vpcmpeqb`+`vpmovmskb`),
    and certified non-leaf `call_sw`. -/
inductive Ext4SpecStmt where
  | nop
  | setConst    (dst : Nat) (imm : W)
  | copy        (dst src : Nat)
  | alu64       (op : AluOp) (dst lhs rhs : Nat)
  | imulImm32   (dst src : Nat) (imm : BitVec 32)
  | rol64       (dst src : Nat) (n : Nat)
  | alu32       (op : Ext2Alu32Op) (dst lhs rhs : Nat)
  | bswap32     (dst src : Nat)
  | bswap64     (dst src : Nat)
  | loadBE32    (dst base : Nat) (disp : W)
  | loadBE64    (dst base : Nat) (disp : W)
  | storeBE32   (base : Nat) (disp : W) (val : Nat)
  | storeBE64   (base : Nat) (disp : W) (val : Nat)
  | avx2BinMem  (op : Ext4SimdBinOp) (dstBase : Nat) (dstDisp : W)
                (srcABase : Nat) (srcADisp : W) (srcBBase : Nat) (srcBDisp : W)
  | avx2Match32 (dst baseA : Nat) (dispA : W) (baseB : Nat) (dispB : W)
  | callSW      (dst calleeIdx : Nat) (args : List Nat)
  | seq         (s1 s2 : Ext4SpecStmt)
  deriving DecidableEq, Repr

structure Ext4SpecProg where
  retSlot             : Nat
  allowedWriteRegions : List Nat
  body                : Ext4SpecStmt
  deriving DecidableEq, Repr

def updSlot4 (env : Nat → W) (k : Nat) (v : W) : Nat → W :=
  fun i => if i == k then v else env i

def initSlot4 (a0 a1 a2 a3 : W) : Nat → W
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => 0#64

def getArg4 (env : Nat → W) (args : List Nat) (i : Nat) : W :=
  match args[i]? with | some s => env s | none => 0#64

/-- Fail-closed concrete source evaluator for `Ext4SpecStmt`. -/
def evalExt4SpecStmt (a : Call) (callees : List Ext3Callee) (allowed : List Nat) :
    Ext4SpecStmt → (Nat → W) → Buf → Option ((Nat → W) × Buf)
  | .nop, env, h => some (env, h)
  | .setConst dst imm, env, h => some (updSlot4 env dst imm, h)
  | .copy dst src, env, h => some (updSlot4 env dst (env src), h)
  | .alu64 op dst lhs rhs, env, h =>
    some (updSlot4 env dst (evalAluOp op (env lhs) (env rhs)), h)
  | .imulImm32 dst src imm, env, h =>
    some (updSlot4 env dst (imulImm32 (env src) imm), h)
  | .rol64 dst src n, env, h =>
    some (updSlot4 env dst (rol64 (env src) n), h)
  | .alu32 op dst lhs rhs, env, h =>
    some (updSlot4 env dst (evalExt2Alu32 op (env lhs) (env rhs)), h)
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
  | .callSW dst cIdx args, env, h =>
    match callees[cIdx]? with
    | none => none
    | some c =>
      if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
         regionsWritable a.regions c.writableRegions &&
         c.writableRegions.all allowed.contains then
        (c.execSpec (getArg4 env args 0) (getArg4 env args 1)
          (getArg4 env args 2) (getArg4 env args 3) h).map fun (rv, h') => (updSlot4 env dst rv, h')
      else none
  | .seq s1 s2, env, h =>
    match evalExt4SpecStmt a callees allowed s1 env h with
    | none => none
    | some (env1, h1) => evalExt4SpecStmt a callees allowed s2 env1 h1

def evalExt4SpecProg (spec : Ext4SpecProg) (a : Call) (callees : List Ext3Callee) :
    Option (W × Buf) :=
  let env0 := initSlot4 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
  (evalExt4SpecStmt a callees spec.allowedWriteRegions spec.body env0 a.heap0).map fun (env1, h1) =>
    (env1 spec.retSlot, h1)

/-! ### Composed Non-Leaf Symbolic Validator (`Sym4State`, `validateComposedExt4`) -/

inductive Sym4Val where
  | arg         (idx : Nat)
  | savedReg    (r : Gpr)
  | lit         (v : W)
  | alu64       (op : AluOp) (x y : Sym4Val)
  | imulImm32   (x : Sym4Val) (imm : BitVec 32)
  | rol64       (x : Sym4Val) (n : Nat)
  | alu32       (op : Ext2Alu32Op) (x y : Sym4Val)
  | bswap32     (x : Sym4Val)
  | bswap64     (x : Sym4Val)
  | loadVal     (id : Nat)
  | avxMatchVal (id : Nat)
  | callRet     (id : Nat)
  deriving DecidableEq, Repr

inductive Sym4Ymm where
  | undef
  | load256 (id : Nat)
  | bin256  (op : Ext4SimdBinOp) (a b : Sym4Ymm)
  | pcmpeqb (a b : Sym4Ymm)
  deriving DecidableEq, Repr

inductive Sym4Effect where
  | loadLE   (id : Nat) (addr : Sym4Val) (disp : W) (width : Nat)
  | load256  (id : Nat) (addr : Sym4Val) (disp : W)
  | storeLE  (addr : Sym4Val) (disp : W) (val : Sym4Val) (width : Nat)
  | store256 (addr : Sym4Val) (disp : W) (val : Sym4Ymm)
  | callSite (id : Nat) (calleeIdx : Nat) (a0 a1 a2 a3 : Sym4Val)
  deriving DecidableEq, Repr

/-- Symbolic state supporting non-leaf caller stack frames (`spOff`, `stack`) alongside
    all System V callee-saved registers, YMM vectors, and ordered memory/call effects. -/
structure Sym4State where
  regs    : Gpr → Option Sym4Val
  spOff   : Nat
  stack   : Nat → Option Sym4Val
  ymms    : YmmReg → Sym4Ymm
  effects : List Sym4Effect
  nextId  : Nat

def sysVCalleeSavedNonRsp : List Gpr := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def Sym4State.init : Sym4State :=
  { regs := fun
      | .rdi => some (.arg 0) | .rsi => some (.arg 1)
      | .rdx => some (.arg 2) | .rcx => some (.arg 3)
      | .rbx => some (.savedReg .rbx) | .rbp => some (.savedReg .rbp)
      | .r12 => some (.savedReg .r12) | .r13 => some (.savedReg .r13)
      | .r14 => some (.savedReg .r14) | .r15 => some (.savedReg .r15)
      | _ => none
    spOff := 0
    stack := fun _ => none
    ymms := fun _ => .undef
    effects := []
    nextId := 0 }

def Sym4State.setReg (st : Sym4State) (r : Gpr) (v : Option Sym4Val) : Sym4State :=
  { st with regs := fun q => if q == r then v else st.regs q }

def Sym4State.setYmm (st : Sym4State) (y : YmmReg) (v : Sym4Ymm) : Sym4State :=
  { st with ymms := fun q => if q == y then v else st.ymms q }

def Sym4State.setStack (st : Sym4State) (d : Nat) (v : Option Sym4Val) : Sym4State :=
  { st with stack := fun q => if q == d then v else st.stack q }

def allCalleeSavedRestored (st : Sym4State) : Bool :=
  sysVCalleeSavedNonRsp.all fun r => st.regs r == some (.savedReg r)

/-- Single symbolic step for `Ext3Inst` supporting non-leaf `pushReg`/`popReg`,
    64-bit & 32-bit ALU, `bswap32`/`bswap64`, `loadBE`/`storeBE`, AVX2 `vmovdqu`/
    `vpaddq`/`vpxor`/`vpshufb`/`vpcmpeqb`/`vpmovmskb`/`vzeroupper`, and `callRel32`
    with non-zero 16-byte aligned caller frames and volatile `ymm0..15` havoc! -/
def sym4StepInst (L : Layout) (callees : List Ext3Callee) (allowed : List Nat)
    (st : Sym4State) (pc len : Nat) : Ext3Inst → Option (Sym4State × Bool)
  | .ext2 (.base (.reg (.pushReg r))) =>
    if r == .rsp then none
    else
      let d := st.spOff + 8
      if d ≤ L.top && d % 8 == 0 then
        (st.regs r).map fun v =>
          ({ st.setStack d (some v) with spOff := d }, false)
      else none
  | .ext2 (.base (.reg (.popReg r))) =>
    if r == .rsp then none
    else
      let d := st.spOff
      if 8 ≤ d && d ≤ L.top && d % 8 == 0 then
        (st.stack d).map fun v =>
          ({ st.setReg r (some v) with spOff := d - 8 }, false)
      else none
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
  | .ext2 (.base (.reg (.aluRR op dst src))) =>
    if dst == .rsp then none
    else match st.regs dst, st.regs src with
    | some lhs, some rhs => some (st.setReg dst (some (.alu64 op lhs rhs)), false)
    | _, _ => none
  | .ext2 (.base (.load false dst ⟨base, none, disp⟩)) =>
    if dst == .rsp || base == .rbp || base == .rsp then none
    else (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setReg dst (some (.loadVal id)) with
         effects := st.effects ++ [.loadLE id b disp 8], nextId := id + 1 }, false)
  | .ext2 (.base (.loadZ .w32 dst ⟨base, none, disp⟩)) =>
    if dst == .rsp || base == .rsp then none
    else (st.regs base).map fun b =>
      let id := st.nextId
      ({ st.setReg dst (some (.loadVal id)) with
         effects := st.effects ++ [.loadLE id b disp 4], nextId := id + 1 }, false)
  | .ext2 (.base (.store false ⟨base, none, disp⟩ src)) =>
    if base == .rbp || base == .rsp || src == .rsp then none
    else match st.regs base, st.regs src with
    | some b, some v =>
      some ({ st with effects := st.effects ++ [.storeLE b disp v 8] }, false)
    | _, _ => none
  | .ext2 (.base (.storeN .w32 ⟨base, none, disp⟩ src)) =>
    if base == .rsp || src == .rsp then none
    else match st.regs base, st.regs src with
    | some b, some v =>
      some ({ st with effects := st.effects ++ [.storeLE b disp v 4] }, false)
    | _, _ => none
  | .ext2 (.base (.reg .ret)) =>
    if st.spOff == 0 && allCalleeSavedRestored st then some (st, true) else none
  | .ext2 (.imulRegImm32 dst src imm) =>
    if dst == .rsp || src == .rsp then none
    else (st.regs src).map fun v => (st.setReg dst (some (.imulImm32 v imm)), false)
  | .ext2 (.rol64Imm8 r imm) =>
    if r == .rsp then none
    else (st.regs r).map fun v => (st.setReg r (some (.rol64 v imm.toNat)), false)
  | .ext2 (.alu32RR op dst src) =>
    if dst == .rsp || src == .rsp then none
    else match st.regs dst, st.regs src with
    | some lhs, some rhs =>
      let op2 : Ext2Alu32Op := match op with
        | .add32 => .add32 | .sub32 => .sub32 | .and32 => .and32 | .or32 => .or32 | .xor32 => .xor32
      some (st.setReg dst (some (.alu32 op2 lhs rhs)), false)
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
  | .ext2 (.callRel32 rel) =>
    if st.spOff != L.frame || L.frame % 16 != 8 then none
    else match applyRel32 (pc + len) rel with
    | none => none
    | some target =>
      match findCallee2ByPC callees 0 target with
      | none => none
      | some (cIdx, c) =>
        if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
           c.writableRegions.all allowed.contains &&
           (st.regs .rdi).isSome && (st.regs .rsi).isSome &&
           (st.regs .rdx).isSome && (st.regs .rcx).isSome then
          let a0 := (st.regs .rdi).getD (.lit 0#64)
          let a1 := (st.regs .rsi).getD (.lit 0#64)
          let a2 := (st.regs .rdx).getD (.lit 0#64)
          let a3 := (st.regs .rcx).getD (.lit 0#64)
          let id := st.nextId
          let regs' : Gpr → Option Sym4Val := fun q =>
            if q == .rax then some (.callRet id)
            else if q.isSysVPreserved then st.regs q
            else none
          some ({ st with
            regs := regs',
            ymms := fun _ => .undef,
            effects := st.effects ++ [.callSite id cIdx a0 a1 a2 a3],
            nextId := id + 1 }, false)
        else none
  | _ => none

def sym4ExecNative (L : Layout) (callees : List Ext3Callee) (allowed : List Nat) :
    List (Nat × Ext3Inst × Nat) → Sym4State → Option Sym4State
  | [], _ => none
  | [(pc, inst, len)], st =>
    match sym4StepInst L callees allowed st pc len inst with
    | some (st', true) => some st'
    | _ => none
  | (pc, inst, len) :: rest, st =>
    match sym4StepInst L callees allowed st pc len inst with
    | some (st', false) => sym4ExecNative L callees allowed rest st'
    | _ => none

def sym4ExecSpec (callees : List Ext3Callee) (allowed : List Nat) :
    Ext4SpecStmt → (Nat → Option Sym4Val) → List Sym4Effect → Nat →
    Option ((Nat → Option Sym4Val) × List Sym4Effect × Nat)
  | .nop, env, effs, nid => some (env, effs, nid)
  | .setConst dst imm, env, effs, nid =>
    some (fun k => if k == dst then some (.lit imm) else env k, effs, nid)
  | .copy dst src, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some v else env k, effs, nid)
  | .alu64 op dst lhs rhs, env, effs, nid =>
    match env lhs, env rhs with
    | some x, some y => some (fun k => if k == dst then some (.alu64 op x y) else env k, effs, nid)
    | _, _ => none
  | .imulImm32 dst src imm, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.imulImm32 v imm) else env k, effs, nid)
  | .rol64 dst src n, env, effs, nid =>
    (env src).map fun v => (fun k => if k == dst then some (.rol64 v n) else env k, effs, nid)
  | .alu32 op dst lhs rhs, env, effs, nid =>
    match env lhs, env rhs with
    | some x, some y => some (fun k => if k == dst then some (.alu32 op x y) else env k, effs, nid)
    | _, _ => none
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
  | .callSW dst cIdx args, env, effs, nid =>
    match callees[cIdx]? with
    | none => none
    | some c =>
      if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
         c.writableRegions.all allowed.contains &&
         args.all (fun s => (env s).isSome) then
        let g (i : Nat) : Sym4Val :=
          match args[i]? with | some s => (env s).getD (.lit 0#64) | none => .lit 0#64
        some (fun k => if k == dst then some (.callRet nid) else env k,
              effs ++ [.callSite nid cIdx (g 0) (g 1) (g 2) (g 3)], nid + 1)
      else none
  | .seq s1 s2, env, effs, nid =>
    match sym4ExecSpec callees allowed s1 env effs nid with
    | none => none
    | some (env1, effs1, nid1) => sym4ExecSpec callees allowed s2 env1 effs1 nid1

def initSym4SpecEnv : Nat → Option Sym4Val
  | 0 => some (.arg 0) | 1 => some (.arg 1) | 2 => some (.arg 2) | 3 => some (.arg 3) | _ => none

def decodedStrictPCs4 : Nat → List (Nat × Ext3Inst × Nat) → Bool
  | _, [] => true
  | cur, (pc, _, len) :: rest => (pc == cur) && (0 < len) && decodedStrictPCs4 (cur + len) rest

/-- **Composed Non-Leaf + Big-Endian + AVX2 SIMD Validator (`validateComposedExt4`):**
    Validates arbitrary leaf OR non-leaf (`L.frame = L.top > 0`, `L.locals = 0`) `Ext3Prog`
    binaries against `Ext4SpecProg`! -/
def validateComposedExt4 (P : Ext3Prog) (spec : Ext4SpecProg) : Bool :=
  if P.layout.locals != 0 then false
  else match decodeExt3Prog P.codeBytes with
  | none => false
  | some decoded =>
    if !decodedStrictPCs4 0 decoded then false
    else match sym4ExecNative P.layout P.callees spec.allowedWriteRegions decoded Sym4State.init,
               sym4ExecSpec P.callees spec.allowedWriteRegions spec.body initSym4SpecEnv [] 0 with
    | some natSt, some (specEnv, specEffs, _) =>
      match natSt.regs .rax, specEnv spec.retSlot with
      | some natRet, some specRet =>
        (natRet == specRet) && (natSt.effects == specEffs)
      | _, _ => false
    | _, _ => false

/-! ### Soundness Proof for `validateComposedExt4_sound` -/

structure Sym4EvalCtx where
  a        : Call
  loads    : Nat → W
  loads256 : Nat → Ymm
  calls    : Nat → W

def Sym4Val.eval (ctx : Sym4EvalCtx) : Sym4Val → W
  | .arg 0 => ctx.a.regs .rdi
  | .arg 1 => ctx.a.regs .rsi
  | .arg 2 => ctx.a.regs .rdx
  | .arg 3 => ctx.a.regs .rcx
  | .arg _ => 0#64
  | .savedReg r => ctx.a.regs r
  | .lit v => v
  | .alu64 op x y => evalAluOp op (x.eval ctx) (y.eval ctx)
  | .imulImm32 x imm => NobleNativeExt.imulImm32 (x.eval ctx) imm
  | .rol64 x n => NobleNativeExt.rol64 (x.eval ctx) n
  | .alu32 op x y => evalExt2Alu32 op (x.eval ctx) (y.eval ctx)
  | .bswap32 x => NobleNativeExt.bswap32 (x.eval ctx)
  | .bswap64 x => NobleNativeExt.bswap64 (x.eval ctx)
  | .loadVal id => ctx.loads id
  | .avxMatchVal id => vpmovmskb256 (vpcmpeqb256 (ctx.loads256 id) (ctx.loads256 (id + 1)))
  | .callRet id => ctx.calls id

def Sym4Ymm.eval (ctx : Sym4EvalCtx) : Sym4Ymm → Option Ymm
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

def replayEffects4 (a : Call) (callees : List Ext3Callee) (allowed : List Nat)
    (ctx : Sym4EvalCtx) : List Sym4Effect → Buf → Option Buf
  | [], h => some h
  | .loadLE id base disp wd :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
    | some (_, o, _) =>
      match loadBytes h o wd with
      | some v => if v == ctx.loads id then replayEffects4 a callees allowed ctx rest h else none
      | none => none
    | none => none
  | .load256 id base disp :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
    | some (_, o, _) =>
      match loadBytes256 h o with
      | some v => if v == ctx.loads256 id then replayEffects4 a callees allowed ctx rest h else none
      | none => none
    | none => none
  | .storeLE base disp val wd :: rest, h =>
    match locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
    | some (ridx, o, true) =>
      if allowed.contains ridx then
        replayEffects4 a callees allowed ctx rest (writeBytes o (val.eval ctx) wd h)
      else none
    | _ => none
  | .store256 base disp val :: rest, h =>
    match val.eval ctx, locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
    | some v256, some (ridx, o, true) =>
      if allowed.contains ridx then
        replayEffects4 a callees allowed ctx rest (writeBytes256 o v256 h)
      else none
    | _, _ => none
  | .callSite id cIdx a0 a1 a2 a3 :: rest, h =>
    match callees[cIdx]? with
    | none => none
    | some c =>
      if c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
         regionsWritable a.regions c.writableRegions &&
         c.writableRegions.all allowed.contains then
        match c.execSpec (a0.eval ctx) (a1.eval ctx) (a2.eval ctx) (a3.eval ctx) h with
        | some (rv, h') =>
          if rv == ctx.calls id then replayEffects4 a callees allowed ctx rest h' else none
        | none => none
      else none

private theorem replayEffects4_append (a : Call) (callees : List Ext3Callee)
    (allowed : List Nat) (ctx : Sym4EvalCtx) :
    ∀ (e1 e2 : List Sym4Effect) (h0 h2 : Buf),
      replayEffects4 a callees allowed ctx (e1 ++ e2) h0 = some h2 ↔
      ∃ h1, replayEffects4 a callees allowed ctx e1 h0 = some h1 ∧
            replayEffects4 a callees allowed ctx e2 h1 = some h2
  | [], e2, h0, h2 => by simp [replayEffects4]
  | eff :: e1, e2, h0, h2 => by
    cases eff with
    | loadLE id base disp wd =>
      simp only [List.cons_append, replayEffects4]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes h0 o wd with
        | none => simp
        | some v => simp only; split <;> simp [replayEffects4_append]
    | load256 id base disp =>
      simp only [List.cons_append, replayEffects4]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes256 h0 o with
        | none => simp
        | some v => simp only; split <;> simp [replayEffects4_append]
    | storeLE base disp val wd =>
      simp only [List.cons_append, replayEffects4]
      cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat wd with
      | none => simp
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => simp
        | true => simp only; split <;> simp [replayEffects4_append]
    | store256 base disp val =>
      simp only [List.cons_append, replayEffects4]
      cases val.eval ctx with
      | none => simp
      | some v256 =>
        cases locateIdx a.regions 0 0 (base.eval ctx + disp).toNat 32 with
        | none => simp
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => simp
          | true => simp only; split <;> simp [replayEffects4_append]
    | callSite id cIdx a0 a1 a2 a3 =>
      simp only [List.cons_append, replayEffects4]
      cases callees[cIdx]? with
      | none => simp
      | some c =>
        simp only; split
        · cases c.execSpec (a0.eval ctx) (a1.eval ctx) (a2.eval ctx) (a3.eval ctx) h0 with
          | none => simp
          | some rh => simp only; split <;> simp [replayEffects4_append]
        · simp

def Sym4Val.fresh (nid : Nat) : Sym4Val → Prop
  | .arg _ | .savedReg _ | .lit _ => True
  | .imulImm32 x _ | .rol64 x _ | .bswap32 x | .bswap64 x => x.fresh nid
  | .alu64 _ x y | .alu32 _ x y => x.fresh nid ∧ y.fresh nid
  | .loadVal id | .callRet id => id < nid
  | .avxMatchVal id => id + 1 < nid

def Sym4Ymm.fresh (nid : Nat) : Sym4Ymm → Prop
  | .undef => True
  | .load256 id => id < nid
  | .bin256 _ a b | .pcmpeqb a b => a.fresh nid ∧ b.fresh nid

def Sym4Effect.fresh (nid : Nat) : Sym4Effect → Prop
  | .loadLE id b _ _ => id < nid ∧ b.fresh nid
  | .load256 id b _ => id < nid ∧ b.fresh nid
  | .storeLE b _ v _ => b.fresh nid ∧ v.fresh nid
  | .store256 b _ y => b.fresh nid ∧ y.fresh nid
  | .callSite id _ a0 a1 a2 a3 =>
    id < nid ∧ a0.fresh nid ∧ a1.fresh nid ∧ a2.fresh nid ∧ a3.fresh nid

private theorem Sym4Val.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {v : Sym4Val}, v.fresh n1 → v.fresh n2
  | .arg _, _ => trivial
  | .savedReg _, _ => trivial
  | .lit _, _ => trivial
  | .imulImm32 v _, h => Sym4Val.fresh_mono hle (v := v) h
  | .rol64 v _, h => Sym4Val.fresh_mono hle (v := v) h
  | .bswap32 v, h => Sym4Val.fresh_mono hle (v := v) h
  | .bswap64 v, h => Sym4Val.fresh_mono hle (v := v) h
  | .alu64 _ v1 v2, ⟨h1, h2⟩ => ⟨Sym4Val.fresh_mono hle (v := v1) h1, Sym4Val.fresh_mono hle (v := v2) h2⟩
  | .alu32 _ v1 v2, ⟨h1, h2⟩ => ⟨Sym4Val.fresh_mono hle (v := v1) h1, Sym4Val.fresh_mono hle (v := v2) h2⟩
  | .loadVal _, h => Nat.lt_of_lt_of_le h hle
  | .callRet _, h => Nat.lt_of_lt_of_le h hle
  | .avxMatchVal _, h => Nat.lt_of_lt_of_le h hle

private theorem Sym4Ymm.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {y : Sym4Ymm}, y.fresh n1 → y.fresh n2
  | .undef, _ => trivial
  | .load256 _, h => Nat.lt_of_lt_of_le h hle
  | .bin256 _ a b, ⟨h1, h2⟩ => ⟨Sym4Ymm.fresh_mono hle (y := a) h1, Sym4Ymm.fresh_mono hle (y := b) h2⟩
  | .pcmpeqb a b, ⟨h1, h2⟩ => ⟨Sym4Ymm.fresh_mono hle (y := a) h1, Sym4Ymm.fresh_mono hle (y := b) h2⟩

private theorem Sym4Effect.fresh_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {e : Sym4Effect}, e.fresh n1 → e.fresh n2
  | .loadLE _ _ _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Sym4Val.fresh_mono hle h2⟩
  | .load256 _ _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Sym4Val.fresh_mono hle h2⟩
  | .storeLE _ _ _ _, ⟨h1, h2⟩ => ⟨Sym4Val.fresh_mono hle h1, Sym4Val.fresh_mono hle h2⟩
  | .store256 _ _ _, ⟨h1, h2⟩ => ⟨Sym4Val.fresh_mono hle h1, Sym4Ymm.fresh_mono hle h2⟩
  | .callSite _ _ _ _ _ _, ⟨h0, h1, h2, h3, h4⟩ =>
    ⟨Nat.lt_of_lt_of_le h0 hle, Sym4Val.fresh_mono hle h1, Sym4Val.fresh_mono hle h2,
      Sym4Val.fresh_mono hle h3, Sym4Val.fresh_mono hle h4⟩

private theorem Sym4Val.eval_congr_lt {ctx0 ctx1 : Sym4EvalCtx} {nid : Nat}
    (ha : ctx1.a = ctx0.a)
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
      ctx1.calls i = ctx0.calls i) :
    ∀ {v : Sym4Val}, v.fresh nid → v.eval ctx1 = v.eval ctx0
  | .arg i, _ => by
    cases i with | zero => simp [Sym4Val.eval, ha] | succ i =>
      cases i with | zero => simp [Sym4Val.eval, ha] | succ i =>
        cases i with | zero => simp [Sym4Val.eval, ha] | succ i =>
          cases i <;> simp [Sym4Val.eval, ha]
  | .savedReg _, _ => by simp [Sym4Val.eval, ha]
  | .lit _, _ => rfl
  | .alu64 _ v1 v2, ⟨h1, h2⟩ => by
    simp [Sym4Val.eval, Sym4Val.eval_congr_lt ha hagree (v := v1) h1,
      Sym4Val.eval_congr_lt ha hagree (v := v2) h2]
  | .imulImm32 v _, h => by simp [Sym4Val.eval, Sym4Val.eval_congr_lt ha hagree (v := v) h]
  | .rol64 v _, h => by simp [Sym4Val.eval, Sym4Val.eval_congr_lt ha hagree (v := v) h]
  | .bswap32 v, h => by simp [Sym4Val.eval, Sym4Val.eval_congr_lt ha hagree (v := v) h]
  | .bswap64 v, h => by simp [Sym4Val.eval, Sym4Val.eval_congr_lt ha hagree (v := v) h]
  | .alu32 _ v1 v2, ⟨h1, h2⟩ => by
    simp [Sym4Val.eval, Sym4Val.eval_congr_lt ha hagree (v := v1) h1,
      Sym4Val.eval_congr_lt ha hagree (v := v2) h2]
  | .loadVal id, h => (hagree id h).1
  | .callRet id, h => (hagree id h).2.2
  | .avxMatchVal id, h => by
    have hlt : id + 1 < nid := h
    simp only [Sym4Val.eval, (hagree id (by omega)).2.1, (hagree (id + 1) hlt).2.1]

private theorem Sym4Ymm.eval_congr_lt {ctx0 ctx1 : Sym4EvalCtx} {nid : Nat}
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
      ctx1.calls i = ctx0.calls i) :
    ∀ {y : Sym4Ymm}, y.fresh nid → y.eval ctx1 = y.eval ctx0
  | .undef, _ => rfl
  | .load256 id, h => by simp [Sym4Ymm.eval, (hagree id h).2.1]
  | .bin256 _ a b, ⟨h1, h2⟩ => by
    simp [Sym4Ymm.eval, Sym4Ymm.eval_congr_lt hagree (y := a) h1,
      Sym4Ymm.eval_congr_lt hagree (y := b) h2]
  | .pcmpeqb a b, ⟨h1, h2⟩ => by
    simp [Sym4Ymm.eval, Sym4Ymm.eval_congr_lt hagree (y := a) h1,
      Sym4Ymm.eval_congr_lt hagree (y := b) h2]

private theorem replayEffects4_congr_lt {a : Call} {callees : List Ext3Callee}
    {allowed : List Nat} {ctx0 ctx1 : Sym4EvalCtx} {nid : Nat}
    (ha : ctx1.a = ctx0.a)
    (hagree : ∀ i < nid, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
      ctx1.calls i = ctx0.calls i) :
    ∀ {effs : List Sym4Effect} (h : Buf),
      (∀ e ∈ effs, e.fresh nid) →
      replayEffects4 a callees allowed ctx1 effs h = replayEffects4 a callees allowed ctx0 effs h
  | [], _, _ => rfl
  | eff :: rest, h, hfr => by
    have h0 := hfr eff List.mem_cons_self
    have hr : ∀ e ∈ rest, e.fresh nid := fun e he => hfr e (List.mem_cons_of_mem _ he)
    cases eff with
    | loadLE id b disp wd =>
      simp only [replayEffects4, Sym4Val.eval_congr_lt ha hagree h0.2, (hagree id h0.1).1]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat wd with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes h o wd with
        | none => rfl
        | some v =>
          simp only
          split
          · exact replayEffects4_congr_lt ha hagree h hr
          · rfl
    | load256 id b disp =>
      simp only [replayEffects4, Sym4Val.eval_congr_lt ha hagree h0.2, (hagree id h0.1).2.1]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat 32 with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; simp only
        cases loadBytes256 h o with
        | none => rfl
        | some v =>
          simp only
          split
          · exact replayEffects4_congr_lt ha hagree h hr
          · rfl
    | storeLE b disp v wd =>
      simp only [replayEffects4, Sym4Val.eval_congr_lt ha hagree h0.1, Sym4Val.eval_congr_lt ha hagree h0.2]
      cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat wd with
      | none => rfl
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => rfl
        | true =>
          simp only
          split
          · exact replayEffects4_congr_lt ha hagree _ hr
          · rfl
    | store256 b disp y =>
      simp only [replayEffects4, Sym4Val.eval_congr_lt ha hagree h0.1, Sym4Ymm.eval_congr_lt hagree h0.2]
      cases y.eval ctx0 with
      | none => rfl
      | some v256 =>
        cases locateIdx a.regions 0 0 (b.eval ctx0 + disp).toNat 32 with
        | none => rfl
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => rfl
          | true =>
            simp only
            split
            · exact replayEffects4_congr_lt ha hagree _ hr
            · rfl
    | callSite id cIdx a0 a1 a2 a3 =>
      simp only [replayEffects4,
        Sym4Val.eval_congr_lt ha hagree h0.2.1, Sym4Val.eval_congr_lt ha hagree h0.2.2.1,
        Sym4Val.eval_congr_lt ha hagree h0.2.2.2.1, Sym4Val.eval_congr_lt ha hagree h0.2.2.2.2,
        (hagree id h0.1).2.2]
      cases callees[cIdx]? with
      | none => rfl
      | some c =>
        cases hcond : (c.calleeSavedPreserved && c.framePreserved && decide (c.arity ≤ 4) &&
            regionsWritable a.regions c.writableRegions && c.writableRegions.all allowed.contains)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        · simp only [hcond, ↓reduceIte]
          cases c.execSpec (a0.eval ctx0) (a1.eval ctx0) (a2.eval ctx0) (a3.eval ctx0) h with
          | none => rfl
          | some rh =>
            simp only
            split
            · exact replayEffects4_congr_lt ha hagree rh.2 hr
            · rfl

private theorem sym4ExecSpec_sound (a : Call) (callees : List Ext3Callee) (allowed : List Nat) :
    ∀ (s : Ext4SpecStmt) (envC envC' : Nat → W) (envS envS' : Nat → Option Sym4Val)
      (effs0 effs' : List Sym4Effect) (nid0 nid' : Nat) (h0 h' : Buf) (ctx0 : Sym4EvalCtx),
      ctx0.a = a →
      (∀ k v, envS k = some v → v.eval ctx0 = envC k ∧ v.fresh nid0) →
      sym4ExecSpec callees allowed s envS effs0 nid0 = some (envS', effs', nid') →
      evalExt4SpecStmt a callees allowed s envC h0 = some (envC', h') →
      ∃ ctx1 : Sym4EvalCtx, ∃ newEffs : List Sym4Effect,
        ctx1.a = a ∧
        effs' = effs0 ++ newEffs ∧
        nid0 ≤ nid' ∧
        (∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
          ctx1.calls i = ctx0.calls i) ∧
        (∀ e ∈ newEffs, e.fresh nid') ∧
        (∀ k v, envS' k = some v → v.eval ctx1 = envC' k ∧ v.fresh nid') ∧
        replayEffects4 a callees allowed ctx1 newEffs h0 = some h' := by
  intro s
  induction s with
  | nop =>
    intro _ _ _ _ _ _ _ _ _ _ ctx0 ha hrel hs he; cases hs; cases he
    exact ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
      (fun _ h => by cases h), hrel, rfl⟩
  | setConst dst imm =>
    intro _ _ _ _ _ _ _ _ _ _ ctx0 ha hrel hs he; cases hs; cases he
    refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
      (fun _ h => by cases h), ?_, rfl⟩
    intro k v hk; by_cases hkd : k == dst
    · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
      exact ⟨by simp [updSlot4, hkd, Sym4Val.eval], trivial⟩
    · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
      simpa [updSlot4, hkd] using hrel k v hk
  | copy dst src =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        simpa [updSlot4, hkd] using hrel src sv hsrc
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | alu64 op dst lhs rhs =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs
    cases hl : envS lhs with
    | none => rw [hl] at hs; cases hs
    | some lv =>
      cases hr : envS rhs with
      | none => rw [hl, hr] at hs; cases hs
      | some rv =>
        rw [hl, hr] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, (hrel lhs lv hl).1, (hrel rhs rv hr).1],
            ⟨(hrel lhs lv hl).2, (hrel rhs rv hr).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot4, hkd] using hrel k v hk
  | imulImm32 dst src imm =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | rol64 dst src n =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | alu32 op dst lhs rhs =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs
    cases hl : envS lhs with
    | none => rw [hl] at hs; cases hs
    | some lv =>
      cases hr : envS rhs with
      | none => rw [hl, hr] at hs; cases hs
      | some rv =>
        rw [hl, hr] at hs; cases hs; cases he
        refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
          (fun _ h => by cases h), ?_, rfl⟩
        intro k v hk; by_cases hkd : k == dst
        · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, (hrel lhs lv hl).1, (hrel rhs rv hr).1],
            ⟨(hrel lhs lv hl).2, (hrel rhs rv hr).2⟩⟩
        · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
          simpa [updSlot4, hkd] using hrel k v hk
  | bswap32 dst src =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | bswap64 dst src =>
    intro _ _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; cases hsrc : envS src with
    | none => rw [hsrc] at hs; cases hs
    | some sv =>
      rw [hsrc] at hs; cases hs; cases he
      refine ⟨ctx0, [], ha, by simp, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩,
        (fun _ h => by cases h), ?_, rfl⟩
      intro k v hk; by_cases hkd : k == dst
      · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
        exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, (hrel src sv hsrc).1], (hrel src sv hsrc).2⟩
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
        simpa [updSlot4, hkd] using hrel k v hk
  | loadBE32 dst base disp =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 4 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 4 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym4EvalCtx := { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
              ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
          have hbv := Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 4], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym4Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, ctx1], by simp [Sym4Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym4Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects4, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | loadBE64 dst base disp =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
    cases hb : envS base with
    | none => rw [hb] at hs; cases hs
    | some bv =>
      rw [hb] at hs; cases hs
      cases hloc : locateIdx a.regions 0 0 (envC base + disp).toNat 8 with
      | none => rw [hloc] at he; cases he
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; rw [hloc] at he; simp only at he
        cases hl : loadBytes h0 o 8 with
        | none => rw [hl] at he; cases he
        | some lv =>
          rw [hl] at he; cases he
          let ctx1 : Sym4EvalCtx := { ctx0 with loads := fun i => if i < nid0 then ctx0.loads i else lv }
          have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
              ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
          have hbv := Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel base bv hb).2
          refine ⟨ctx1, [.loadLE nid0 bv disp 8], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
          · intro e he'; simp at he'; subst he'
            exact ⟨by omega, Sym4Val.fresh_mono (by omega) (hrel base bv hb).2⟩
          · intro k v hk; by_cases hkd : k == dst
            · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
              exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, ctx1], by simp [Sym4Val.fresh]⟩
            · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
              exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                        rw [Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                     Sym4Val.fresh_mono (by omega) (hrel k v hk).2⟩
          · simp only [replayEffects4, hbv, (hrel base bv hb).1, hloc, hl, ctx1, Nat.lt_irrefl,
              ↓reduceIte, beq_self_eq_true]
  | storeBE32 base disp val =>
    intro envC _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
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
                fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, hrel, ?_⟩
              · intro e he'; simp at he'; subst he'
                exact ⟨(hrel base bv hb).2, (hrel val vv hv).2⟩
              · simp only [replayEffects4, (hrel base bv hb).1, (hrel val vv hv).1, hloc, hallow,
                  ↓reduceIte, Sym4Val.eval]
            · cases he
  | storeBE64 base disp val =>
    intro envC _ envS _ _ _ _ _ _ _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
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
                fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, hrel, ?_⟩
              · intro e he'; simp at he'; subst he'
                exact ⟨(hrel base bv hb).2, (hrel val vv hv).2⟩
              · simp only [replayEffects4, (hrel base bv hb).1, (hrel val vv hv).1, hloc, hallow,
                  ↓reduceIte, Sym4Val.eval]
            · cases he
  | avx2BinMem op dB dD aB aD bB bD =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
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
                        let ctx1 : Sym4EvalCtx :=
                          { ctx0 with loads256 := fun i =>
                              if i < nid0 then ctx0.loads256 i else if i == nid0 then vA else vB }
                        have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧
                            ctx1.loads256 i = ctx0.loads256 i ∧ ctx1.calls i = ctx0.calls i :=
                          fun i hi => by simp [ctx1, hi]
                        have hba := Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel aB bav ha').2
                        have hbb := Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel bB bbv hb').2
                        have hbd := Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel dB bdv hd).2
                        have hne : (nid0 + 1 == nid0) = false := by simp [beq_eq_false_iff_ne]
                        refine ⟨ctx1,
                          [.load256 nid0 bav aD, .load256 (nid0 + 1) bbv bD,
                           .store256 bdv dD (.bin256 op (.load256 nid0) (.load256 (nid0 + 1)))],
                          ha, rfl, by omega, hag, ?_, ?_, ?_⟩
                        · intro e he'
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                          rcases he' with rfl | rfl | rfl
                          · exact ⟨by omega, Sym4Val.fresh_mono (by omega) (hrel aB bav ha').2⟩
                          · exact ⟨by omega, Sym4Val.fresh_mono (by omega) (hrel bB bbv hb').2⟩
                          · exact ⟨Sym4Val.fresh_mono (by omega) (hrel dB bdv hd).2, by simp [Sym4Ymm.fresh]⟩
                        · intro k v hk
                          exact ⟨(Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2).trans (hrel k v hk).1,
                                 Sym4Val.fresh_mono (by omega) (hrel k v hk).2⟩
                        · simp only [replayEffects4, Sym4Ymm.eval, hba, hbb, hbd,
                            (hrel aB bav ha').1, (hrel bB bbv hb').1, (hrel dB bdv hd).1,
                            hlocA, hlocB, hlocD, hlA, hlB, hallow, ctx1, Nat.lt_irrefl,
                            beq_self_eq_true, show ¬ (nid0 + 1 < nid0) by omega, hne,
                            Bool.false_eq_true, ↓reduceIte]
                  · cases he
  | avx2Match32 dst baseA dispA baseB dispB =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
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
                let ctx1 : Sym4EvalCtx :=
                  { ctx0 with loads256 := fun i =>
                      if i < nid0 then ctx0.loads256 i else if i == nid0 then vA else vB }
                have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
                    ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
                have hbAv := Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel baseA bAv hbA).2
                have hbBv := Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel baseB bBv hbB).2
                have hne : (nid0 + 1 == nid0) = false := by simp [beq_eq_false_iff_ne]
                refine ⟨ctx1, [.load256 nid0 bAv dispA, .load256 (nid0 + 1) bBv dispB], ha, rfl,
                  by omega, hag, ?_, ?_, ?_⟩
                · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                  rcases he' with rfl | rfl
                  · exact ⟨by omega, Sym4Val.fresh_mono (by omega) (hrel baseA bAv hbA).2⟩
                  · exact ⟨by omega, Sym4Val.fresh_mono (by omega) (hrel baseB bBv hbB).2⟩
                · intro k v hk; by_cases hkd : k == dst
                  · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
                    exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, ctx1, show ¬ (nid0 + 1 < nid0) by omega, hne],
                           by simp [Sym4Val.fresh]⟩
                  · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
                    exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                              rw [Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                           Sym4Val.fresh_mono (by omega) (hrel k v hk).2⟩
                · simp only [replayEffects4, hbAv, hbBv, (hrel baseA bAv hbA).1, (hrel baseB bBv hbB).1,
                    hlocA, hlocB, hlA, hlB, ctx1, Nat.lt_irrefl, beq_self_eq_true,
                    show ¬ (nid0 + 1 < nid0) by omega, hne, Bool.false_eq_true, ↓reduceIte]
  | callSW dst cIdx args =>
    intro envC _ envS _ _ _ nid0 _ h0 _ ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
    cases hc : callees[cIdx]? with
    | none => rw [hc] at hs; cases hs
    | some c =>
      rw [hc] at hs he; simp only at hs he
      split at hs
      · rename_i hcondS
        split at he
        · rename_i hcondE
          cases hs
          cases hsp : c.execSpec (getArg4 envC args 0) (getArg4 envC args 1)
              (getArg4 envC args 2) (getArg4 envC args 3) h0 with
          | none => rw [hsp] at he; cases he
          | some rh =>
            rw [hsp] at he; cases he
            simp only [Bool.and_eq_true, List.all_eq_true] at hcondS
            have hargs_def : ∀ s ∈ args, (envS s).isSome = true := hcondS.2
            let ctx1 : Sym4EvalCtx :=
              { ctx0 with calls := fun i => if i < nid0 then ctx0.calls i else rh.1 }
            have hag : ∀ i < nid0, ctx1.loads i = ctx0.loads i ∧ ctx1.loads256 i = ctx0.loads256 i ∧
                ctx1.calls i = ctx0.calls i := fun i hi => by simp [ctx1, hi]
            let g (i : Nat) : Sym4Val :=
              match args[i]? with | some s => (envS s).getD (.lit 0#64) | none => .lit 0#64
            have hg_ok : ∀ i, (g i).eval ctx1 = getArg4 envC args i ∧ (g i).fresh nid0 := by
              intro i; simp only [g, getArg4]
              cases hget : args[i]? with
              | none => exact ⟨rfl, trivial⟩
              | some s =>
                have hdef := hargs_def s (List.mem_of_getElem? hget)
                cases hes : envS s with
                | none => rw [hes] at hdef; cases hdef
                | some sv =>
                  simp only [hes, Option.getD_some]
                  exact ⟨(Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel s sv hes).2).trans (hrel s sv hes).1,
                    (hrel s sv hes).2⟩
            refine ⟨ctx1, [.callSite nid0 cIdx (g 0) (g 1) (g 2) (g 3)], ha, rfl, by omega, hag, ?_, ?_, ?_⟩
            · intro e he'; simp at he'; subst he'
              exact ⟨by omega, Sym4Val.fresh_mono (by omega) (hg_ok 0).2, Sym4Val.fresh_mono (by omega) (hg_ok 1).2,
                Sym4Val.fresh_mono (by omega) (hg_ok 2).2, Sym4Val.fresh_mono (by omega) (hg_ok 3).2⟩
            · intro k v hk; by_cases hkd : k == dst
              · simp only [hkd, ↓reduceIte, Option.some.injEq] at hk; subst hk
                exact ⟨by simp [updSlot4, hkd, Sym4Val.eval, ctx1], by simp [Sym4Val.fresh]⟩
              · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hk
                exact ⟨by simp only [updSlot4, hkd, Bool.false_eq_true, ↓reduceIte]
                          rw [Sym4Val.eval_congr_lt (ctx0 := ctx0) (ctx1 := ctx1) rfl hag (hrel k v hk).2]; exact (hrel k v hk).1,
                       Sym4Val.fresh_mono (by omega) (hrel k v hk).2⟩
            · simp only [replayEffects4, hc, hcondE, ↓reduceIte, (hg_ok 0).1, (hg_ok 1).1,
                (hg_ok 2).1, (hg_ok 3).1, hsp, ctx1, Nat.lt_irrefl, beq_self_eq_true]
        · cases he
      · cases hs
  | seq s1 s2 ih1 ih2 =>
    intro envC envC' envS envS' effs0 effs' nid0 nid' h0 h' ctx0 ha hrel hs he
    simp only [sym4ExecSpec] at hs; simp only [evalExt4SpecStmt] at he
    cases hs1 : sym4ExecSpec callees allowed s1 envS effs0 nid0 with
    | none => rw [hs1] at hs; cases hs
    | some p1 =>
      rcases p1 with ⟨envS1, effs1, nid1⟩; rw [hs1] at hs
      cases he1 : evalExt4SpecStmt a callees allowed s1 envC h0 with
      | none => rw [he1] at he; cases he
      | some q1 =>
        rcases q1 with ⟨envC1, h1⟩; rw [he1] at he
        obtain ⟨ctx1, new1, ha1, heffs1, hle1, hag1, hfr1, hrel1, hrep1⟩ :=
          ih1 envC envC1 envS envS1 effs0 effs1 nid0 nid1 h0 h1 ctx0 ha hrel hs1 he1
        obtain ⟨ctx2, new2, ha2, heffs2, hle2, hag2, hfr2, hrel2, hrep2⟩ :=
          ih2 envC1 envC' envS1 envS' effs1 effs' nid1 nid' h1 h' ctx1 ha1 hrel1 hs he
        have hag12 : ∀ i < nid0, ctx2.loads i = ctx0.loads i ∧ ctx2.loads256 i = ctx0.loads256 i ∧
            ctx2.calls i = ctx0.calls i := fun i hi => by
          have a1 := hag1 i hi; have a2 := hag2 i (by omega)
          exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩
        have hrep1' : replayEffects4 a callees allowed ctx2 new1 h0 = some h1 := by
          rw [replayEffects4_congr_lt (ctx0 := ctx1) (nid := nid1) (ha2.trans ha1.symm) hag2 h0 hfr1]
          exact hrep1
        refine ⟨ctx2, new1 ++ new2, ha2, by rw [heffs2, heffs1, List.append_assoc], by omega, hag12, ?_, hrel2, ?_⟩
        · intro e he'; rcases List.mem_append.mp he' with h | h
          · exact Sym4Effect.fresh_mono hle2 (hfr1 e h)
          · exact hfr2 e h
        · exact (replayEffects4_append a callees allowed ctx2 new1 new2 h0 h').mpr ⟨h1, hrep1', hrep2⟩

private structure Sym4Rel (L : Layout) (a : Call) (ctx : Sym4EvalCtx) (sym : Sym4State) (st : Ext2State) : Prop where
  ok      : st.cpu.ok = true
  live    : st.cpu.returned = none
  spLe    : sym.spOff ≤ L.top
  rsp     : st.cpu.r .rsp = a.sp - w sym.spOff
  rspNone : sym.regs .rsp = none
  regs    : ∀ r v, sym.regs r = some v → st.cpu.r r = v.eval ctx
  stack   : ∀ d v, sym.stack d = some v → st.cpu.stack d = some (v.eval ctx)
  ymms    : ∀ y v, (sym.ymms y).eval ctx = some v → st.ymm y = v

private theorem findCallee2ByPC_getElem4 :
    ∀ (cs : List Ext3Callee) (base target idx : Nat) (c : Ext3Callee),
      findCallee2ByPC cs base target = some (idx, c) →
      base ≤ idx ∧ cs[idx - base]? = some c ∧ c.targetPC = target
  | [], _, _, _, _, h => by cases h
  | _ :: cs, base, target, idx, c, h => by
    simp only [findCallee2ByPC] at h
    split at h
    · rename_i heq; cases h; rw [beq_iff_eq] at heq; exact ⟨Nat.le_refl _, by simp, heq⟩
    · obtain ⟨hle, hget, ht⟩ := findCallee2ByPC_getElem4 cs (base + 1) target idx c h
      refine ⟨by omega, ?_, ht⟩
      rw [show idx - base = (idx - (base + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact hget

private theorem decodedStrictPCs4_find :
    ∀ (cur : Nat) (l : List (Nat × Ext3Inst × Nat)),
      decodedStrictPCs4 cur l = true →
      (∀ p ∈ l, cur ≤ p.1) ∧
      (∀ p ∈ l, findExt4AtPC l p.1 = some (p.2.1, p.2.2))
  | _, [], _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cur, (pc, inst, len) :: tl, h => by
    simp only [decodedStrictPCs4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hlen⟩, htl⟩ := h
    obtain ⟨hge, hfind⟩ := decodedStrictPCs4_find (pc + len) tl htl
    refine ⟨?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.le_refl _
      · have := hge p hm; omega
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hm
      · simp [findExt4AtPC]
      · have hgt : p.1 ≥ pc + len := hge p hm
        have hne : (pc == p.1) = false := beq_eq_false_iff_ne.mpr (by omega)
        simpa [findExt4AtPC, List.find?, hne] using hfind p hm

private theorem replayEffects4_footprint (a : Call) (callees : List Ext3Callee)
    (allowed : List Nat) (ctx : Sym4EvalCtx)
    (hcert : ∀ c ∈ callees, CalleeRegionCertified a.regions c) :
    ∀ (effs : List Sym4Effect) (h0 h1 : Buf),
      h0.size = total a.regions →
      replayEffects4 a callees allowed ctx effs h0 = some h1 →
      ExtHeapFootprint a.regions allowed h0 h1
  | [], _, _, _, hr => by cases hr; exact ExtHeapFootprint.refl _ _ _
  | eff :: rest, h0, h1, hsz, hr => by
    cases eff with
    | loadLE id b disp wd =>
      simp only [replayEffects4] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat wd with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hr; simp only at hr
        cases hl : loadBytes h0 o wd with
        | none => rw [hl] at hr; cases hr
        | some v =>
          rw [hl] at hr; simp only at hr; split at hr
          · exact replayEffects4_footprint a callees allowed ctx hcert rest h0 h1 hsz hr
          · cases hr
    | load256 id b disp =>
      simp only [replayEffects4] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat 32 with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hr; simp only at hr
        cases hl : loadBytes256 h0 o with
        | none => rw [hl] at hr; cases hr
        | some v =>
          rw [hl] at hr; simp only at hr; split at hr
          · exact replayEffects4_footprint a callees allowed ctx hcert rest h0 h1 hsz hr
          · cases hr
    | storeLE b disp v wd =>
      simp only [replayEffects4] at hr
      cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat wd with
      | none => rw [hloc] at hr; cases hr
      | some p =>
        rcases p with ⟨ridx, o, wr⟩
        cases wr with
        | false => rw [hloc] at hr; cases hr
        | true =>
          rw [hloc] at hr; simp only at hr; split at hr
          · rename_i hallow
            have hfp1 := writeBytes_footprint (h := h0) (v := v.eval ctx) hloc (List.contains_iff_mem.mp hallow)
            have hfp2 := replayEffects4_footprint a callees allowed ctx hcert rest _ h1
              (by rw [writeBytes_size]; exact hsz) hr
            exact hfp1.trans hfp2
          · cases hr
    | store256 b disp y =>
      simp only [replayEffects4] at hr
      cases hy : y.eval ctx with
      | none => rw [hy] at hr; cases hr
      | some v256 =>
        rw [hy] at hr
        cases hloc : locateIdx a.regions 0 0 (b.eval ctx + disp).toNat 32 with
        | none => rw [hloc] at hr; cases hr
        | some p =>
          rcases p with ⟨ridx, o, wr⟩
          cases wr with
          | false => rw [hloc] at hr; cases hr
          | true =>
            rw [hloc] at hr; simp only at hr; split at hr
            · rename_i hallow
              have hfp1 := writeBytes256_footprint (h := h0) (v := v256) hloc (List.contains_iff_mem.mp hallow)
              have hfp2 := replayEffects4_footprint a callees allowed ctx hcert rest _ h1
                (by rw [NobleNativeExt.writeBytes256_size]; exact hsz) hr
              exact hfp1.trans hfp2
            · cases hr
    | callSite id cIdx a0 a1 a2 a3 =>
      simp only [replayEffects4] at hr
      cases hc : callees[cIdx]? with
      | none => rw [hc] at hr; cases hr
      | some c =>
        rw [hc] at hr; simp only at hr; split at hr
        · rename_i hcond
          simp only [Bool.and_eq_true, List.all_eq_true] at hcond
          cases hsp : c.execSpec (a0.eval ctx) (a1.eval ctx) (a2.eval ctx) (a3.eval ctx) h0 with
          | none => rw [hsp] at hr; cases hr
          | some rh =>
            rw [hsp] at hr; simp only at hr; split at hr
            · have hfp1 := ((hcert c (List.mem_of_getElem? hc)).spec_footprint _ _ _ _ h0 rh.1 rh.2 hsz hsp).mono
                (fun x hx => List.contains_iff_mem.mp (hcond.2 x hx))
              have hfp2 := replayEffects4_footprint a callees allowed ctx hcert rest rh.2 h1
                (hfp1.1.trans hsz) hr
              exact hfp1.trans hfp2
            · cases hr
        · cases hr

private theorem sym4StepInst_effects_append (L : Layout) (callees : List Ext3Callee) (allowed : List Nat)
    (st st' : Sym4State) (pc len : Nat) (inst : Ext3Inst) (ret : Bool)
    (hstep : sym4StepInst L callees allowed st pc len inst = some (st', ret)) :
    ∃ stepEffs, st'.effects = st.effects ++ stepEffs := by
  cases inst with
  | vpaddq _ _ _ | vpxor _ _ _ | vpshufb _ _ _ =>
    cases hstep; exact ⟨[], by simp [Sym4State.setYmm]⟩
  | ext2 ei =>
    cases ei with
    | base bi =>
      cases bi with
      | reg ri =>
        cases ri with
        | pushReg r =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          split at hstep
          · cases h : st.regs r <;> simp [h] at hstep
            rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym4State.setStack]⟩
          · cases hstep
        | popReg r =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          split at hstep
          · cases h : st.stack st.spOff <;> simp [h] at hstep
            rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym4State.setReg]⟩
          · cases hstep
        | movRR dst src =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          cases h : st.regs src <;> simp [h] at hstep
          rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym4State.setReg]⟩
        | movImm32Z _ _ | movImm32S _ _ | movImm64 _ _ =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          cases hstep; exact ⟨[], by simp [Sym4State.setReg]⟩
        | aluRR _ dst src =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          cases h1 : st.regs dst <;> cases h2 : st.regs src <;> simp [h1, h2] at hstep
          rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym4State.setReg]⟩
        | ret =>
          simp only [sym4StepInst] at hstep; split at hstep
          · cases hstep; exact ⟨[], by simp⟩
          · cases hstep
        | _ => simp only [sym4StepInst] at hstep; cases hstep
      | load b dst addr =>
        rcases addr with ⟨base, idx, disp⟩
        cases b <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        cases h : st.regs base <;> simp [h] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl⟩
      | loadZ wd dst addr =>
        rcases addr with ⟨base, idx, disp⟩
        cases wd <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        cases h : st.regs base <;> simp [h] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl⟩
      | store b addr src =>
        rcases addr with ⟨base, idx, disp⟩
        cases b <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        cases h1 : st.regs base <;> cases h2 : st.regs src <;> simp [h1, h2] at hstep
        rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl⟩
      | storeN wd addr src =>
        rcases addr with ⟨base, idx, disp⟩
        cases wd <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        cases h1 : st.regs base <;> cases h2 : st.regs src <;> simp [h1, h2] at hstep
        rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl⟩
      | _ => simp only [sym4StepInst] at hstep; cases hstep
    | imulRegImm32 _ src _ =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases h : st.regs src <;> simp [h] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym4State.setReg]⟩
    | rol64Imm8 r _ | bswap32 r | bswap64 r =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases h : st.regs r <;> simp [h] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym4State.setReg]⟩
    | alu32RR _ dst src =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases h1 : st.regs dst <;> cases h2 : st.regs src <;> simp [h1, h2] at hstep
      rcases hstep with ⟨rfl, rfl⟩; exact ⟨[], by simp [Sym4State.setReg]⟩
    | vmovdquLoad _ base _ =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases h : st.regs base <;> simp [h] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl⟩
    | vmovdquStore base _ src =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases h1 : st.regs base <;> cases h2 : st.ymms src <;> simp [h1, h2] at hstep
      all_goals (rcases hstep with ⟨rfl, rfl⟩; exact ⟨[_], rfl⟩)
    | vpcmpeqb _ _ _ => cases hstep; exact ⟨[], by simp [Sym4State.setYmm]⟩
    | vpmovmskb _ src =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases hy : st.ymms src with
      | pcmpeqb y1 y2 =>
        cases y1 with
        | load256 id1 =>
          cases y2 with
          | load256 id2 =>
            simp only [hy] at hstep
            split at hstep
            · cases hstep; exact ⟨[], by simp [Sym4State.setReg]⟩
            · cases hstep
          | _ => simp [hy] at hstep
        | _ => simp [hy] at hstep
      | _ => simp [hy] at hstep
    | vzeroupper => cases hstep; exact ⟨[], by simp⟩
    | callRel32 rel =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases hr : applyRel32 (pc + len) rel with
      | none => simp [hr] at hstep
      | some target =>
        cases hf : findCallee2ByPC callees 0 target with
        | none => simp [hr, hf] at hstep
        | some p =>
          simp only [hr, hf] at hstep
          split at hstep
          · cases hstep; exact ⟨[_], rfl⟩
          · cases hstep
    | _ => simp only [sym4StepInst] at hstep; cases hstep

private def peakInstOk4 (L : Layout) (callees : List Ext3Callee) (S : Nat) (a : Call)
    (pc len : Nat) : Ext3Inst → Prop
  | .ext2 (.callRel32 rel) =>
    match applyRel32 (pc + len) rel with
    | some target =>
      match findCallee2ByPC callees 0 target with
      | some (_, c) => L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat
      | none => True
    | none => True
  | _ => True

private def instCostExt4 (callees : List Ext3Callee) (S : Nat) (pc len : Nat) : Ext3Inst → Nat
  | .ext2 (.callRel32 rel) =>
    match applyRel32 (pc + len) rel with
    | some target =>
      match findCallee2ByPC callees 0 target with
      | some (_, c) => 1 + c.stepBoundFn S + 1
      | none => 0
    | none => 0
  | _ => 1

private theorem sub_w_toNat_eq (sp : W) (k : Nat) (hle : k ≤ sp.toNat) :
    (sp - w k).toNat = sp.toNat - k := by
  have hklt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hle sp.isLt
  have hwk : (w k).toNat = k := w_toNat k hklt
  rw [BitVec.toNat_sub, hwk]
  omega

private theorem sub_w_sub8 (sp : W) (k : Nat) :
    sp - w k - 8#64 = sp - w (k + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [w, BitVec.toNat_sub, BitVec.toNat_ofNat]

private theorem sub_w_add8 (sp : W) (k : Nat) (h8 : 8 ≤ k) (hle : k ≤ sp.toNat) :
    sp - w k + 8#64 = sp - w (k - 8) := by
  have h1 := sub_w_toNat_eq sp k hle
  have h2 := sub_w_toNat_eq sp (k - 8) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1, h2]
  have hlt : sp.toNat - k + 8 < 2 ^ 64 := by have := sp.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide)]
  rw [Nat.mod_eq_of_lt hlt]; omega

private theorem align16_of_mod8 (sp : W) (f : Nat) (hsp8 : sp.toNat % 16 = 8)
    (hf8 : f % 16 = 8) (hle : f ≤ sp.toNat) :
    (sp - w f).toNat % 16 = 0 := by
  rw [sub_w_toNat_eq sp f hle]; omega

private theorem allCalleeSavedRestored_elim (st : Sym4State)
    (h : allCalleeSavedRestored st = true) (r : Gpr)
    (hr : r.isSysVPreserved = true) (hne : r ≠ .rsp) :
    st.regs r = some (.savedReg r) := by
  simp only [allCalleeSavedRestored, sysVCalleeSavedNonRsp, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  cases r <;> simp [Gpr.isSysVPreserved] at hr hne
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

/-- Single-step soundness of `sym4StepInst` w.r.t. `stepExt3Inst`. -/
private theorem sym4StepInst_sound {L : Layout} {a : Call} {callees : List Ext3Callee}
    {allowed : List Nat} {S : Nat} {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {callIdx pc len : Nat} {ctx : Sym4EvalCtx} {sym sym' : Sym4State} {st : Ext2State}
    {inst : Ext3Inst} {ret : Bool} {stepEffs restEffs : List Sym4Effect} {hFin : Buf}
    (hloc0 : L.locals = 0) (ha : ctx.a = a)
    (hspAlign : a.sp.toNat % 16 = 8) (hspGe : L.frame ≤ a.sp.toNat)
    (hpeak : peakInstOk4 L callees S a pc len inst)
    (hrel : Sym4Rel L a ctx sym st)
    (hstep : sym4StepInst L callees allowed sym pc len inst = some (sym', ret))
    (heffs : sym'.effects = sym.effects ++ stepEffs)
    (hrep : replayEffects4 a callees allowed ctx (stepEffs ++ restEffs) st.cpu.heap = some hFin) :
    let (st', cost, _) := stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len) inst
    st'.cpu.ok = true ∧
    cost = instCostExt4 callees S pc len inst ∧
    (ret = false →
      st'.cpu.pc = pc + len ∧
      Sym4Rel L a ctx sym' st' ∧
      replayEffects4 a callees allowed ctx restEffs st'.cpu.heap = some hFin) ∧
    (ret = true →
      st'.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      st'.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → st'.cpu.r r = a.regs r) ∧
      (∀ v, sym'.regs .rax = some v → st'.cpu.r .rax = v.eval ctx) ∧
      replayEffects4 a callees allowed ctx restEffs st'.cpu.heap = some hFin) := by
  have hLframeEq : L.frame = L.top := by simp [Layout.frame, hloc0]
  have hspTop : L.top ≤ a.sp.toNat := by omega
  have hnil_step : sym'.effects = sym.effects → stepEffs = [] := fun h => by
    have : sym.effects ++ [] = sym.effects ++ stepEffs := (List.append_nil _).trans (h.symm.trans heffs)
    exact (List.append_cancel_left this).symm
  have hsing_step : ∀ e, sym'.effects = sym.effects ++ [e] → stepEffs = [e] := fun e h =>
    List.append_cancel_left (heffs.symm.trans h)
  have hput_rel : ∀ (dst : Gpr) (sv : Sym4Val) (cv : W) (f : Option X86Flags)
      (effs' : List Sym4Effect) (nid' : Nat),
      dst ≠ .rsp → cv = sv.eval ctx →
      Sym4Rel L a ctx { sym.setReg dst (some sv) with effects := effs', nextId := nid' }
        { st with cpu := { put {st.cpu with pc := pc + len} dst cv with flags := f } } := by
    intro dst sv cv f _ _ hneSp hcv
    refine ⟨hrel.ok, hrel.live, hrel.spLe, ?_, ?_, ?_, hrel.stack, hrel.ymms⟩
    · simp only [put, updateReg_ne _ _ (Ne.symm hneSp)]; exact hrel.rsp
    · simp only [Sym4State.setReg, beq_eq_false_iff_ne.mpr (Ne.symm hneSp), Bool.false_eq_true, ↓reduceIte]
      exact hrel.rspNone
    · intro r v hv; simp only [Sym4State.setReg] at hv
      by_cases hrd : r = dst
      · subst hrd; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
        subst hv; simp only [put, updateReg_eq, hcv]
      · have hne : (r == dst) = false := beq_eq_false_iff_ne.mpr hrd
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hv
        simp only [put, updateReg_ne _ _ hrd]; exact hrel.regs r v hv
  cases inst with
  | vpaddq dst src1 src2 =>
    cases hstep; have hse := hnil_step rfl; subst hse
    refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, ?_⟩, hrep⟩, fun h => by cases h⟩
    intro y v hy; simp only [Sym4State.setYmm] at hy
    by_cases hyd : y = dst
    · subst hyd; simp only [beq_self_eq_true, ↓reduceIte, Sym4Ymm.eval] at hy ⊢
      cases h1 : (sym.ymms src1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym.ymms src2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms src1 v1 h1, hrel.ymms src2 v2 h2]; rfl
    · have hbf : (y == dst) = false := beq_eq_false_iff_ne.mpr hyd
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
  | vpxor dst src1 src2 =>
    cases hstep; have hse := hnil_step rfl; subst hse
    refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, ?_⟩, hrep⟩, fun h => by cases h⟩
    intro y v hy; simp only [Sym4State.setYmm] at hy
    by_cases hyd : y = dst
    · subst hyd; simp only [beq_self_eq_true, ↓reduceIte, Sym4Ymm.eval] at hy ⊢
      cases h1 : (sym.ymms src1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym.ymms src2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms src1 v1 h1, hrel.ymms src2 v2 h2]; rfl
    · have hbf : (y == dst) = false := beq_eq_false_iff_ne.mpr hyd
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
  | vpshufb dst src1 src2 =>
    cases hstep; have hse := hnil_step rfl; subst hse
    refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, ?_⟩, hrep⟩, fun h => by cases h⟩
    intro y v hy; simp only [Sym4State.setYmm] at hy
    by_cases hyd : y = dst
    · subst hyd; simp only [beq_self_eq_true, ↓reduceIte, Sym4Ymm.eval] at hy ⊢
      cases h1 : (sym.ymms src1).eval ctx with
      | none => rw [h1] at hy; cases hy
      | some v1 =>
        cases h2 : (sym.ymms src2).eval ctx with
        | none => rw [h1, h2] at hy; cases hy
        | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms src1 v1 h1, hrel.ymms src2 v2 h2]; rfl
    · have hbf : (y == dst) = false := beq_eq_false_iff_ne.mpr hyd
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
  | ext2 ei =>
    cases ei with
    | base bi =>
      cases bi with
      | reg ri =>
        cases ri with
        | pushReg r =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          split at hstep
          · rename_i hdOk
            cases hr : sym.regs r with
            | none => simp [hr] at hstep
            | some rv =>
              simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have hse := hnil_step rfl; subst hse
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdOk
              have hdLeTop : sym.spOff + 8 ≤ L.top := hdOk.1
              have hdMod : (sym.spOff + 8) % 8 = 0 := hdOk.2
              have hspNew : st.cpu.r .rsp - (8 : W) = a.sp - w (sym.spOff + 8) := by
                rw [hrel.rsp]; exact sub_w_sub8 a.sp sym.spOff
              have hdist : a.sp.toNat - (a.sp - w (sym.spOff + 8)).toNat = sym.spOff + 8 := by
                rw [sub_w_toNat_eq a.sp (sym.spOff + 8) (by omega)]; omega
              have hstepEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                  (.ext2 (.base (.reg (.pushReg r)))) =
                  ({ st with cpu := (save (put {st.cpu with pc := pc + len} .rsp (a.sp - w (sym.spOff + 8)))
                      (sym.spOff + 8) (st.cpu.r r)) }, 1, callIdx) := by
                simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp,
                  NobleNative.requireB, put, save, hrel.ok, hspNew, hdist,
                  decide_eq_true (show 8 ≤ sym.spOff + 8 by omega),
                  decide_eq_true hdLeTop, hdMod, beq_self_eq_true, Bool.and_self]
              rw [hstepEq]; dsimp only
              refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, (fun h => by cases h)⟩
              refine ⟨hrel.ok, hrel.live, hdLeTop, by simp [save, put, updateReg_eq], hrel.rspNone, ?_, ?_, hrel.ymms⟩
              · intro q v hq
                have hqne : q ≠ .rsp := fun heq => by
                  subst heq; simp only [Sym4State.setStack] at hq; rw [hrel.rspNone] at hq; cases hq
                simp only [save, put, updateReg_ne _ _ hqne]; exact hrel.regs q v hq
              · intro d v hd; simp only [Sym4State.setStack] at hd
                by_cases hdeq : d = sym.spOff + 8
                · subst hdeq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hd
                  subst hd; simp [save, hrel.regs r rv hr]
                · have hne : (d == sym.spOff + 8) = false := beq_eq_false_iff_ne.mpr hdeq
                  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hd
                  simp only [save, hne, Bool.false_eq_true, ↓reduceIte]; exact hrel.stack d v hd
          · cases hstep
        | popReg r =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          rename_i hneSp
          have hneSp' : r ≠ .rsp := by simpa using hneSp
          split at hstep
          · rename_i hdOk
            cases hs : sym.stack sym.spOff with
            | none => simp [hs] at hstep
            | some sv =>
              simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have hse := hnil_step rfl; subst hse
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdOk
              have h8 : 8 ≤ sym.spOff := hdOk.1.1
              have hTop : sym.spOff ≤ L.top := hdOk.1.2
              have hMod : sym.spOff % 8 = 0 := hdOk.2
              have hdist : a.sp.toNat - (st.cpu.r .rsp).toNat = sym.spOff := by
                rw [hrel.rsp, sub_w_toNat_eq a.sp sym.spOff (by omega)]; omega
              have hstk : st.cpu.stack sym.spOff = some (sv.eval ctx) := hrel.stack sym.spOff sv hs
              have hspNew : st.cpu.r .rsp + (8 : W) = a.sp - w (sym.spOff - 8) := by
                rw [hrel.rsp]; exact sub_w_add8 a.sp sym.spOff h8 (by omega)
              have hstepEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                  (.ext2 (.base (.reg (.popReg r)))) =
                  ({ st with cpu := (put (put {st.cpu with pc := pc + len} .rsp (a.sp - w (sym.spOff - 8)))
                      r (sv.eval ctx)) }, 1, callIdx) := by
                simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, NobleNative.regOp,
                  NobleNative.requireB, put, hrel.ok, hdist, hstk, hspNew,
                  decide_eq_true h8, decide_eq_true hTop, hMod, beq_self_eq_true,
                  Option.isSome_some, Option.getD_some, Bool.and_self]
              rw [hstepEq]; dsimp only
              refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ?_, hrep⟩, (fun h => by cases h)⟩
              refine ⟨hrel.ok, hrel.live, show sym.spOff - 8 ≤ L.top by omega, ?_, ?_, ?_, hrel.stack, hrel.ymms⟩
              · simp only [put, updateReg_ne _ _ (Ne.symm hneSp'), updateReg_eq]
              · simp only [Sym4State.setReg, beq_eq_false_iff_ne.mpr (Ne.symm hneSp'), Bool.false_eq_true, ↓reduceIte]
                exact hrel.rspNone
              · intro q v hq; simp only [Sym4State.setReg] at hq
                by_cases hqr : q = r
                · subst hqr; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hq
                  subst hq; simp only [put, updateReg_eq]
                · have hne : (q == r) = false := beq_eq_false_iff_ne.mpr hqr
                  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hq
                  have hqSp : q ≠ .rsp := fun heq => by subst heq; rw [hrel.rspNone] at hq; cases hq
                  simp only [put, updateReg_ne _ _ hqr, updateReg_ne _ _ hqSp]; exact hrel.regs q v hq
          · cases hstep
        | movRR dst src =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          rename_i hneSp
          cases hs : sym.regs src with
          | none => simp [hs] at hstep
          | some sv =>
            simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩; have hse := hnil_step rfl; subst hse
            exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst sv (st.cpu.r src) st.cpu.flags sym.effects sym.nextId
              (by simpa using hneSp) (hrel.regs src sv hs), hrep⟩, fun h => by cases h⟩
        | movImm32Z dst imm =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          rename_i hneSp; cases hstep; have hse := hnil_step rfl; subst hse
          exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.lit (imm.setWidth 64)) (imm.setWidth 64)
            st.cpu.flags sym.effects sym.nextId (by simpa using hneSp) rfl, hrep⟩, fun h => by cases h⟩
        | movImm32S dst imm =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          rename_i hneSp; cases hstep; have hse := hnil_step rfl; subst hse
          exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.lit (imm.signExtend 64)) (imm.signExtend 64)
            st.cpu.flags sym.effects sym.nextId (by simpa using hneSp) rfl, hrep⟩, fun h => by cases h⟩
        | movImm64 dst imm =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          rename_i hneSp; cases hstep; have hse := hnil_step rfl; subst hse
          exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.lit imm) imm st.cpu.flags sym.effects sym.nextId
            (by simpa using hneSp) rfl, hrep⟩, fun h => by cases h⟩
        | aluRR op dst src =>
          simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
          rename_i hneSp
          cases hd : sym.regs dst with
          | none => simp [hd] at hstep
          | some dv =>
            cases hs : sym.regs src with
            | none => simp [hd, hs] at hstep
            | some sv =>
              simp only [hd, hs, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩; have hse := hnil_step rfl; subst hse
              exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.alu64 op dv sv)
                (evalAluOp op (st.cpu.r dst) (st.cpu.r src)) none sym.effects sym.nextId
                (by simpa using hneSp) (by simp [Sym4Val.eval, hrel.regs dst dv hd, hrel.regs src sv hs]), hrep⟩,
                fun h => by cases h⟩
        | ret =>
          simp only [sym4StepInst] at hstep; split at hstep
          · rename_i hretCond
            cases hstep; have hse := hnil_step rfl; subst hse
            simp only [Bool.and_eq_true, beq_iff_eq] at hretCond
            have hsp0 : st.cpu.r .rsp = a.sp := by rw [hrel.rsp, hretCond.1]; simp [w]
            refine ⟨by simp [NobleNative.step, NobleNative.regOp, hrel.ok, hsp0],
              rfl, (fun h => by cases h), fun _ => ?_⟩
            refine ⟨by simp [NobleNative.step, NobleNative.regOp, hsp0],
              by simp [NobleNative.step, NobleNative.regOp, put, updateReg_eq, hsp0],
              ?_, ?_, hrep⟩
            · intro r hr hne
              have hreg := allCalleeSavedRestored_elim sym hretCond.2 r hr hne
              have hval := hrel.regs r (.savedReg r) hreg
              simp only [Sym4Val.eval, ha] at hval
              simp only [NobleNative.step, NobleNative.regOp, put,
                updateReg_ne _ _ hne, hval]
            · intro v hv
              have hne : (Gpr.rax : Gpr) ≠ .rsp := by decide
              simp only [NobleNative.step, NobleNative.regOp, put,
                updateReg_ne _ _ hne, hrel.regs .rax v hv]
          · cases hstep
        | _ => simp only [sym4StepInst] at hstep; cases hstep
      | load b dst addr =>
        rcases addr with ⟨base, idx, disp⟩
        cases b <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        rename_i hbad
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        obtain ⟨⟨hDstNeRsp, hBaseNeRbp⟩, _⟩ := hbad
        cases hb : sym.regs base with
        | none => simp [hb] at hstep
        | some bv =>
          simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have hse := hsing_step _ rfl; subst hse
          simp only [List.cons_append, List.nil_append, replayEffects4] at hrep
          cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 8 with
          | none => rw [hloc] at hrep; cases hrep
          | some p =>
            rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hrep; simp only at hrep
            cases hl : loadBytes st.cpu.heap o 8 with
            | none => rw [hl] at hrep; cases hrep
            | some lv =>
              rw [hl] at hrep; simp only at hrep; split at hrep
              · rename_i heqv; rw [beq_iff_eq] at heqv
                have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 8 = some (o, wr) := by
                  have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 8
                  rw [hloc] at this; exact this.symm
                have heff : NobleNative.effective {st.cpu with pc := pc + len} ⟨base, none, disp⟩ = bv.eval ctx + disp := by
                  simp only [NobleNative.effective, hrel.regs base bv hb]
                  split
                  · rename_i h0; rw [beq_iff_eq] at h0; simp [h0]
                  · rfl
                have hloadAt : NobleNative.loadAt a {st.cpu with pc := pc + len} (bv.eval ctx + disp) 8 = some lv := by
                  simp only [NobleNative.loadAt, hloc', hl]
                have hrbp : (base == .rbp) = false := beq_eq_false_iff_ne.mpr hBaseNeRbp
                have hstEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                    (.ext2 (.base (.load false dst ⟨base, none, disp⟩))) =
                    ({ st with cpu := put {st.cpu with pc := pc + len} dst lv }, 1, callIdx) := by
                  simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, hrbp, Bool.false_and,
                    Bool.false_eq_true, ↓reduceIte, heff, hloadAt, NobleNative.requireB,
                    Option.isSome_some, Option.getD_some, Bool.and_true]
                rw [hstEq]; dsimp only
                exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.loadVal sym.nextId) lv st.cpu.flags
                  (sym.effects ++ [.loadLE sym.nextId bv disp 8]) (sym.nextId + 1) hDstNeRsp (by simp [Sym4Val.eval, heqv]), hrep⟩,
                  fun h => by cases h⟩
              · cases hrep
      | loadZ wd dst addr =>
        rcases addr with ⟨base, idx, disp⟩
        cases wd <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        rename_i hbad
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        cases hb : sym.regs base with
        | none => simp [hb] at hstep
        | some bv =>
          simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have hse := hsing_step _ rfl; subst hse
          simp only [List.cons_append, List.nil_append, replayEffects4] at hrep
          cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 4 with
          | none => rw [hloc] at hrep; cases hrep
          | some p =>
            rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hrep; simp only at hrep
            cases hl : loadBytes st.cpu.heap o 4 with
            | none => rw [hl] at hrep; cases hrep
            | some lv =>
              rw [hl] at hrep; simp only at hrep; split at hrep
              · rename_i heqv; rw [beq_iff_eq] at heqv
                have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 4 = some (o, wr) := by
                  have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 4
                  rw [hloc] at this; exact this.symm
                have heff : NobleNative.effective {st.cpu with pc := pc + len} ⟨base, none, disp⟩ = bv.eval ctx + disp := by
                  simp only [NobleNative.effective, hrel.regs base bv hb]
                  split
                  · rename_i h0; rw [beq_iff_eq] at h0; simp [h0]
                  · rfl
                have hloadAt : NobleNative.loadAt a {st.cpu with pc := pc + len} (bv.eval ctx + disp) 4 = some lv := by
                  simp only [NobleNative.loadAt, hloc', hl]
                have hstEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                    (.ext2 (.base (.loadZ .w32 dst ⟨base, none, disp⟩))) =
                    ({ st with cpu := put {st.cpu with pc := pc + len} dst lv }, 1, callIdx) := by
                  simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, Width.bytes, heff, hloadAt,
                    NobleNative.requireB, Option.isSome_some, Option.getD_some, Bool.and_true]
                rw [hstEq]; dsimp only
                exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.loadVal sym.nextId) lv st.cpu.flags
                  (sym.effects ++ [.loadLE sym.nextId bv disp 4]) (sym.nextId + 1) hbad.1 (by simp [Sym4Val.eval, heqv]), hrep⟩,
                  fun h => by cases h⟩
              · cases hrep
      | store b addr src =>
        rcases addr with ⟨base, idx, disp⟩
        cases b <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        rename_i hbad
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        obtain ⟨⟨hBaseNeRbp, _⟩, _⟩ := hbad
        cases hb : sym.regs base with
        | none => simp [hb] at hstep
        | some bv =>
          cases hs : sym.regs src with
          | none => simp [hb, hs] at hstep
          | some sv =>
            simp only [hb, hs, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have hse := hsing_step _ rfl; subst hse
            simp only [List.cons_append, List.nil_append, replayEffects4] at hrep
            cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 8 with
            | none => rw [hloc] at hrep; cases hrep
            | some p =>
              rcases p with ⟨ridx, o, wr⟩
              cases wr with
              | false => rw [hloc] at hrep; cases hrep
              | true =>
                rw [hloc] at hrep; simp only at hrep; split at hrep
                · have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 8 = some (o, true) := by
                    have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 8
                    rw [hloc] at this; exact this.symm
                  have heff : NobleNative.effective {st.cpu with pc := pc + len} ⟨base, none, disp⟩ = bv.eval ctx + disp := by
                    simp only [NobleNative.effective, hrel.regs base bv hb]
                    split
                    · rename_i h0; rw [beq_iff_eq] at h0; simp [h0]
                    · rfl
                  have hrbp : (base == .rbp) = false := beq_eq_false_iff_ne.mpr hBaseNeRbp
                  have hstEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                      (.ext2 (.base (.store false ⟨base, none, disp⟩ src))) =
                      ({ st with cpu := {st.cpu with pc := pc + len, heap := writeBytes o (sv.eval ctx) 8 st.cpu.heap} }, 1, callIdx) := by
                    simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, hrbp, Bool.false_and,
                      Bool.false_eq_true, ↓reduceIte, NobleNative.storeAt, heff, hloc', hrel.regs src sv hs]
                  rw [hstEq]; dsimp only
                  exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, hrel.ymms⟩, hrep⟩,
                    fun h => by cases h⟩
                · cases hrep
      | storeN wd addr src =>
        rcases addr with ⟨base, idx, disp⟩
        cases wd <;> cases idx <;> simp only [sym4StepInst] at hstep <;> try cases hstep
        split at hstep; · cases hstep
        cases hb : sym.regs base with
        | none => simp [hb] at hstep
        | some bv =>
          cases hs : sym.regs src with
          | none => simp [hb, hs] at hstep
          | some sv =>
            simp only [hb, hs, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have hse := hsing_step _ rfl; subst hse
            simp only [List.cons_append, List.nil_append, replayEffects4] at hrep
            cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp).toNat 4 with
            | none => rw [hloc] at hrep; cases hrep
            | some p =>
              rcases p with ⟨ridx, o, wr⟩
              cases wr with
              | false => rw [hloc] at hrep; cases hrep
              | true =>
                rw [hloc] at hrep; simp only at hrep; split at hrep
                · have hloc' : locate a.regions 0 (bv.eval ctx + disp).toNat 4 = some (o, true) := by
                    have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp).toNat 4
                    rw [hloc] at this; exact this.symm
                  have heff : NobleNative.effective {st.cpu with pc := pc + len} ⟨base, none, disp⟩ = bv.eval ctx + disp := by
                    simp only [NobleNative.effective, hrel.regs base bv hb]
                    split
                    · rename_i h0; rw [beq_iff_eq] at h0; simp [h0]
                    · rfl
                  have hstEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                      (.ext2 (.base (.storeN .w32 ⟨base, none, disp⟩ src))) =
                      ({ st with cpu := {st.cpu with pc := pc + len, heap := writeBytes o (sv.eval ctx) 4 st.cpu.heap} }, 1, callIdx) := by
                    simp only [stepExt3Inst, stepExt2Inst, NobleNative.step, Width.bytes,
                      NobleNative.storeAt, heff, hloc', hrel.regs src sv hs]
                  rw [hstEq]; dsimp only
                  exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, hrel.ymms⟩, hrep⟩,
                    fun h => by cases h⟩
                · cases hrep
      | _ => simp only [sym4StepInst] at hstep; cases hstep
    | imulRegImm32 dst src imm =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      rename_i hbad; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
      cases hs : sym.regs src with
      | none => simp [hs] at hstep
      | some sv =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩; have hse := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.imulImm32 sv imm) (imulImm32 (st.cpu.r src) imm)
          none sym.effects sym.nextId hbad.1 (by simp [Sym4Val.eval, hrel.regs src sv hs]), hrep⟩, fun h => by cases h⟩
    | rol64Imm8 r imm =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      rename_i hneSp
      cases hr : sym.regs r with
      | none => simp [hr] at hstep
      | some rv =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩; have hse := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel r (.rol64 rv imm.toNat) (rol64 (st.cpu.r r) imm.toNat)
          none sym.effects sym.nextId (by simpa using hneSp) (by simp [Sym4Val.eval, hrel.regs r rv hr]), hrep⟩, fun h => by cases h⟩
    | alu32RR op dst src =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      rename_i hbad; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
      cases hd : sym.regs dst with
      | none => simp [hd] at hstep
      | some dv =>
        cases hs : sym.regs src with
        | none => simp [hd, hs] at hstep
        | some sv =>
          simp only [hd, hs, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩; have hse := hnil_step rfl; subst hse
          cases op <;> exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst _ (evalAlu32 _ (st.cpu.r dst) (st.cpu.r src))
            none sym.effects sym.nextId hbad.1 (by simp [Sym4Val.eval, evalExt2Alu32, hrel.regs dst dv hd, hrel.regs src sv hs]), hrep⟩,
            fun h => by cases h⟩
    | bswap32 r =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      rename_i hneSp
      cases hr : sym.regs r with
      | none => simp [hr] at hstep
      | some rv =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩; have hse := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel r (.bswap32 rv) (bswap32 (st.cpu.r r))
          none sym.effects sym.nextId (by simpa using hneSp) (by simp [Sym4Val.eval, hrel.regs r rv hr]), hrep⟩, fun h => by cases h⟩
    | bswap64 r =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      rename_i hneSp
      cases hr : sym.regs r with
      | none => simp [hr] at hstep
      | some rv =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩; have hse := hnil_step rfl; subst hse
        exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel r (.bswap64 rv) (bswap64 (st.cpu.r r))
          none sym.effects sym.nextId (by simpa using hneSp) (by simp [Sym4Val.eval, hrel.regs r rv hr]), hrep⟩, fun h => by cases h⟩
    | vmovdquLoad dst base disp =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases hb : sym.regs base with
      | none => simp [hb] at hstep
      | some bv =>
        simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hse := hsing_step _ rfl; subst hse
        simp only [List.cons_append, List.nil_append, replayEffects4] at hrep
        cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32 with
        | none => rw [hloc] at hrep; cases hrep
        | some p =>
          rcases p with ⟨ridx, o, wr⟩; rw [hloc] at hrep; simp only at hrep
          cases hl : loadBytes256 st.cpu.heap o with
          | none => rw [hl] at hrep; cases hrep
          | some v256 =>
            rw [hl] at hrep; simp only at hrep; split at hrep
            · rename_i heqv; rw [beq_iff_eq] at heqv
              have hloc' : locate a.regions 0 (bv.eval ctx + disp.toW).toNat 32 = some (o, wr) := by
                have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32
                rw [hloc] at this; exact this.symm
              have hstEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                  (.ext2 (.vmovdquLoad dst base disp)) =
                  ({ cpu := {st.cpu with pc := pc + len}, ymm := fun q => if q == dst then v256 else st.ymm q }, 1, callIdx) := by
                simp only [stepExt3Inst, stepExt2Inst, hrel.regs base bv hb, hloc', hl]
              rw [hstEq]; dsimp only
              refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, ?_⟩, hrep⟩, fun h => by cases h⟩
              intro y v hy; simp only [Sym4State.setYmm] at hy
              by_cases hyd : y = dst
              · subst hyd; simp only [beq_self_eq_true, ↓reduceIte, Sym4Ymm.eval, Option.some.injEq] at hy ⊢; rw [← hy, heqv]
              · have hbf : (y == dst) = false := beq_eq_false_iff_ne.mpr hyd
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
            · cases hrep
    | vmovdquStore base disp src =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      cases hb : sym.regs base with
      | none => simp [hb] at hstep
      | some bv =>
        cases hy : sym.ymms src with
        | undef => simp [hb, hy] at hstep
        | load256 id | bin256 op y1 y2 | pcmpeqb y1 y2 =>
          simp only [hb, hy, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have hse := hsing_step _ rfl; subst hse
          simp only [List.cons_append, List.nil_append, replayEffects4] at hrep
          cases hevY : (sym.ymms src).eval ctx with
          | none => rw [hy] at hevY; rw [hevY] at hrep; cases hrep
          | some v256 =>
            have hv256 : st.ymm src = v256 := hrel.ymms src v256 hevY
            rw [hy] at hevY; rw [hevY] at hrep
            cases hloc : locateIdx a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32 with
            | none => rw [hloc] at hrep; cases hrep
            | some p =>
              rcases p with ⟨ridx, o, wr⟩
              cases wr with
              | false => rw [hloc] at hrep; cases hrep
              | true =>
                rw [hloc] at hrep; simp only at hrep; split at hrep
                · have hloc' : locate a.regions 0 (bv.eval ctx + disp.toW).toNat 32 = some (o, true) := by
                    have := locateIdx_snd a.regions 0 0 (bv.eval ctx + disp.toW).toNat 32
                    rw [hloc] at this; exact this.symm
                  have hstEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len)
                      (.ext2 (.vmovdquStore base disp src)) =
                      ({ st with cpu := {st.cpu with pc := pc + len, heap := writeBytes256 o v256 st.cpu.heap} }, 1, callIdx) := by
                    simp only [stepExt3Inst, stepExt2Inst, hrel.regs base bv hb, hloc', hv256]
                  rw [hstEq]; dsimp only
                  exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, hrel.ymms⟩, hrep⟩,
                    fun h => by cases h⟩
                · cases hrep
    | vpcmpeqb dst src1 src2 =>
      cases hstep; have hse := hnil_step rfl; subst hse
      refine ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack, ?_⟩, hrep⟩, fun h => by cases h⟩
      intro y v hy; simp only [Sym4State.setYmm] at hy
      by_cases hyd : y = dst
      · subst hyd; simp only [beq_self_eq_true, ↓reduceIte, Sym4Ymm.eval] at hy ⊢
        cases h1 : (sym.ymms src1).eval ctx with
        | none => rw [h1] at hy; cases hy
        | some v1 =>
          cases h2 : (sym.ymms src2).eval ctx with
          | none => rw [h1, h2] at hy; cases hy
          | some v2 => rw [h1, h2] at hy; cases hy; rw [hrel.ymms src1 v1 h1, hrel.ymms src2 v2 h2]
      · have hbf : (y == dst) = false := beq_eq_false_iff_ne.mpr hyd
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hrel.ymms y v hy
    | vpmovmskb dst src =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      rename_i hneSp
      cases hy : sym.ymms src with
      | pcmpeqb y1 y2 =>
        cases y1 with
        | load256 idA =>
          cases y2 with
          | load256 idB =>
            simp only [hy] at hstep; split at hstep
            · rename_i hid; rw [beq_iff_eq] at hid; subst hid; cases hstep
              have hse := hnil_step rfl; subst hse
              have hysrc : st.ymm src = vpcmpeqb256 (ctx.loads256 idA) (ctx.loads256 (idA + 1)) :=
                hrel.ymms src _ (by simp [hy, Sym4Ymm.eval])
              exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, hput_rel dst (.avxMatchVal idA) (vpmovmskb256 (st.ymm src))
                none sym.effects sym.nextId (by simpa using hneSp) (by simp [Sym4Val.eval, hysrc]), hrep⟩, fun h => by cases h⟩
            · cases hstep
          | _ => simp [hy] at hstep
        | _ => simp [hy] at hstep
      | _ => simp [hy] at hstep
    | vzeroupper =>
      cases hstep; have hse := hnil_step rfl; subst hse
      exact ⟨hrel.ok, rfl, fun _ => ⟨rfl, ⟨hrel.ok, hrel.live, hrel.spLe, hrel.rsp, hrel.rspNone, hrel.regs, hrel.stack,
        fun _ _ h => by cases h⟩, hrep⟩, fun h => by cases h⟩
    | callRel32 rel =>
      simp only [sym4StepInst] at hstep; split at hstep; · cases hstep
      rename_i hframeCond
      simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hframeCond
      have hspOffEq : sym.spOff = L.frame := Decidable.not_not.mp hframeCond.1
      have hframeMod8 : L.frame % 16 = 8 := Decidable.not_not.mp hframeCond.2
      cases hr : applyRel32 (pc + len) rel with
      | none => simp [hr] at hstep
      | some target =>
        cases hf : findCallee2ByPC callees 0 target with
        | none => simp [hr, hf] at hstep
        | some cp =>
          rcases cp with ⟨cIdx, c⟩; simp only [hr, hf] at hstep
          split at hstep
          · rename_i hcondS; cases hstep
            have hgetC := (findCallee2ByPC_getElem4 callees 0 target cIdx c hf).2.1
            simp only [Nat.sub_zero] at hgetC
            let a0S := (sym.regs .rdi).getD (.lit 0#64)
            let a1S := (sym.regs .rsi).getD (.lit 0#64)
            let a2S := (sym.regs .rdx).getD (.lit 0#64)
            let a3S := (sym.regs .rcx).getD (.lit 0#64)
            have hse := hsing_step _ rfl; subst hse
            simp only [List.cons_append, List.nil_append, replayEffects4, hgetC] at hrep
            split at hrep
            · rename_i hcondR
              cases hsp : c.execSpec (a0S.eval ctx) (a1S.eval ctx) (a2S.eval ctx) (a3S.eval ctx) st.cpu.heap with
              | none => rw [hsp] at hrep; cases hrep
              | some rh =>
                rw [hsp] at hrep; simp only at hrep; split at hrep
                · rename_i hrv; rw [beq_iff_eq] at hrv
                  have hrspEq : st.cpu.r .rsp = a.sp - w L.frame := by rw [hrel.rsp, hspOffEq]
                  have halign0 : (a.sp - w L.frame).toNat % 16 = 0 :=
                    align16_of_mod8 a.sp L.frame hspAlign hframeMod8 hspGe
                  have hpk : decide (L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat) = true := by
                    simp only [peakInstOk4, hr, hf] at hpeak; exact decide_eq_true hpeak
                  simp only [Bool.and_eq_true] at hcondS hcondR
                  have hregArg : ∀ (r : Gpr), (sym.regs r).isSome = true →
                      ((sym.regs r).getD (.lit 0#64)).eval ctx = st.cpu.r r := by
                    intro r hdef; cases hrr : sym.regs r with
                    | none => rw [hrr] at hdef; cases hdef
                    | some v => simp [hrel.regs r v hrr]
                  have hsp' : c.execSpec (st.cpu.r .rdi) (st.cpu.r .rsi) (st.cpu.r .rdx)
                      (st.cpu.r .rcx) st.cpu.heap = some rh := by
                    rw [← hregArg .rdi hcondS.1.1.1.2, ← hregArg .rsi hcondS.1.1.2,
                        ← hregArg .rdx hcondS.1.2, ← hregArg .rcx hcondS.2]; exact hsp
                  have hcondStep : (st.cpu.ok && (st.cpu.r .rsp == a.sp - w L.frame) &&
                      decide ((st.cpu.r .rsp).toNat % 16 == 0) &&
                      decide (L.frame + 8 + c.peakStackFn S ≤ a.sp.toNat) &&
                      c.calleeSavedPreserved && c.framePreserved &&
                      decide (c.arity ≤ 4) && regionsWritable a.regions c.writableRegions) = true := by
                    simp only [hrel.ok, hrspEq, beq_self_eq_true, halign0, decide_true, hpk,
                      hcondR.1.1.1.1, hcondR.1.1.1.2, hcondR.1.1.2, hcondR.1.2, Bool.and_self]
                  have hstEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len) (.ext2 (.callRel32 rel)) =
                      ({ cpu := { pc := pc + len,
                                  r := fun q => if q == .rax then rh.1 else if q.isSysVPreserved then st.cpu.r q else havoc callIdx q,
                                  flags := none, stack := st.cpu.stack, heap := rh.2,
                                  returned := st.cpu.returned, ok := true },
                         ymm := ymmHavoc callIdx }, 1 + c.stepBoundFn S + 1, callIdx + 1) := by
                    simp only [stepExt3Inst, hr, hf, stepCallSwContract, hcondStep, ↓reduceIte, hsp']
                  rw [hstEq]; dsimp only
                  refine ⟨rfl, by simp only [instCostExt4, hr, hf], fun _ => ⟨rfl, ?_, hrep⟩, fun h => by cases h⟩
                  refine ⟨rfl, hrel.live, hrel.spLe, ?_, ?_, ?_, hrel.stack, fun _ _ h => by cases h⟩
                  · simp [Gpr.isSysVPreserved, hrel.rsp]
                  · simp [Gpr.isSysVPreserved, hrel.rspNone]
                  · intro r v hv
                    by_cases hrax : r = .rax
                    · subst hrax; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
                      subst hv; simp [Sym4Val.eval, hrv]
                    · have hneRax : (r == .rax) = false := beq_eq_false_iff_ne.mpr hrax
                      simp only [hneRax, Bool.false_eq_true, ↓reduceIte] at hv
                      split at hv
                      · rename_i hrP; simp [hneRax, hrP, hrel.regs r v hv]
                      · cases hv
                · cases hrep
            · cases hrep
          · cases hstep
    | _ => simp only [sym4StepInst] at hstep; cases hstep

private def remHeadOk4 (st : Ext2State) : List (Nat × Ext3Inst × Nat) → Prop
  | [] => True
  | p :: tl => decodedStrictPCs4 p.1 (p :: tl) = true ∧ st.cpu.pc = p.1

private theorem sym4ExecNative_sound {L : Layout} {a : Call} {callees : List Ext3Callee}
    {allowed : List Nat} {S : Nat} {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {allDecoded : List (Nat × Ext3Inst × Nat)} {ctx : Sym4EvalCtx} {hFin : Buf}
    (hloc0 : L.locals = 0) (ha : ctx.a = a)
    (hspAlign : a.sp.toNat % 16 = 8) (hspGe : L.frame ≤ a.sp.toNat)
    (hfind : ∀ p ∈ allDecoded, findExt4AtPC allDecoded p.1 = some (p.2.1, p.2.2)) :
    ∀ (rem : List (Nat × Ext3Inst × Nat)) (accInsns callIdx : Nat)
      (sym symFin : Sym4State) (st : Ext2State) (remEffs : List Sym4Effect),
      (∀ p ∈ rem, p ∈ allDecoded) →
      remHeadOk4 st rem →
      maxExt4PeakStack L callees S rem ≤ a.sp.toNat →
      Sym4Rel L a ctx sym st →
      sym4ExecNative L callees allowed rem sym = some symFin →
      symFin.effects = sym.effects ++ remEffs →
      replayEffects4 a callees allowed ctx remEffs st.cpu.heap = some hFin →
      ∃ stFin insns,
        execExt4Run L a callees S havoc ymmHavoc allDecoded rem.length accInsns callIdx st = some (stFin, insns) ∧
        insns = accInsns + sumExt4InstBounds callees S rem ∧
        stFin.cpu.ok = true ∧
        stFin.cpu.returned = some (readMem64Le a.stackMem0 a.sp) ∧
        stFin.cpu.r .rsp = a.sp + 8#64 ∧
        (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → stFin.cpu.r r = a.regs r) ∧
        (∀ v, symFin.regs .rax = some v → stFin.cpu.r .rax = v.eval ctx) ∧
        stFin.cpu.heap = hFin := by
  intro rem
  induction rem with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hex _ _; cases hex
  | cons hd tl ih =>
    rcases hd with ⟨pc, inst, len⟩
    intro accInsns callIdx sym symFin st remEffs hsub hpc hpeak hrel hex heffs hrep
    have hf0 := hfind (pc, inst, len) (hsub _ List.mem_cons_self)
    obtain ⟨hstrict, hpc0⟩ := hpc
    simp only [decodedStrictPCs4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstrict
    obtain ⟨⟨_, _⟩, hstrictTl⟩ := hstrict
    have hpeakInst : peakInstOk4 L callees S a pc len inst := by
      cases inst with
      | ext2 ei =>
        cases ei with
        | callRel32 rel =>
          simp only [peakInstOk4]; simp only [maxExt4PeakStack] at hpeak
          cases hr : applyRel32 (pc + len) rel with
          | none => trivial
          | some target =>
            rw [hr] at hpeak; simp only at hpeak ⊢
            cases hf : findCallee2ByPC callees 0 target with
            | none => simp only
            | some p => rw [hf] at hpeak; simp only at hpeak ⊢; exact Nat.le_trans (Nat.le_max_left _ _) hpeak
        | _ => trivial
      | _ => trivial
    have hpeakTl : maxExt4PeakStack L callees S tl ≤ a.sp.toNat := by
      cases inst with
      | ext2 ei =>
        cases ei <;> simp only [maxExt4PeakStack] at hpeak
        all_goals try exact hpeak
        exact Nat.le_trans (Nat.le_max_right _ _) hpeak
      | _ => exact hpeak
    cases tl with
    | nil =>
      simp only [sym4ExecNative] at hex
      cases hst : sym4StepInst L callees allowed sym pc len inst with
      | none => rw [hst] at hex; cases hex
      | some p =>
        rcases p with ⟨sym1, ret⟩; rw [hst] at hex
        cases ret with
        | false => cases hex
        | true =>
          cases hex
          obtain ⟨stepEffs, hse⟩ := sym4StepInst_effects_append L callees allowed sym symFin pc len inst true hst
          have hremEq : remEffs = stepEffs := List.append_cancel_left (heffs.symm.trans hse)
          rw [hremEq] at hrep
          have hrep' : replayEffects4 a callees allowed ctx (stepEffs ++ []) st.cpu.heap = some hFin := by simpa using hrep
          have hsnd := sym4StepInst_sound (L := L) (S := S) (havoc := havoc) (ymmHavoc := ymmHavoc)
            (callIdx := callIdx) hloc0 ha hspAlign hspGe hpeakInst hrel hst hse hrep'
          rcases hstepEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len) inst with ⟨st1, cost, callIdx1⟩
          rw [hstepEq] at hsnd
          obtain ⟨hok1, hcost1, _, hret1⟩ := hsnd
          obtain ⟨hreturned, hrsp, hsaved, hrax, hrepNil⟩ := hret1 rfl
          simp only [replayEffects4, Option.some.injEq] at hrepNil
          refine ⟨st1, accInsns + cost, ?_, ?_, hok1, hreturned, hrsp, hsaved, hrax, hrepNil⟩
          · simp only [List.length_cons, List.length_nil, execExt4Run, hrel.ok, hrel.live,
              Option.isSome_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc0, hf0,
              hstepEq, hok1, hreturned, Option.isSome_some, Bool.and_self]
          · rw [hcost1]; cases inst with
            | ext2 ei => cases ei <;> simp [sumExt4InstBounds, instCostExt4]
            | _ => simp [sumExt4InstBounds, instCostExt4]
    | cons hd2 tl2 =>
      simp only [sym4ExecNative] at hex
      cases hst : sym4StepInst L callees allowed sym pc len inst with
      | none => rw [hst] at hex; cases hex
      | some p =>
        rcases p with ⟨sym1, ret⟩; rw [hst] at hex
        cases ret with
        | true => cases hex
        | false =>
          obtain ⟨stepEffs, hse⟩ := sym4StepInst_effects_append L callees allowed sym sym1 pc len inst false hst
          have hsubEff : ∀ l s0 sF, sym4ExecNative L callees allowed l s0 = some sF →
              ∃ tailEffs, sF.effects = s0.effects ++ tailEffs := by
            intro l; induction l with
            | nil => intro _ _ h; cases h
            | cons x xs ihx =>
              rcases x with ⟨px, ix, lx⟩; intro s0 sF hx
              cases xs with
              | nil =>
                simp only [sym4ExecNative] at hx
                cases hsx : sym4StepInst L callees allowed s0 px lx ix with
                | none => rw [hsx] at hx; cases hx
                | some q =>
                  rcases q with ⟨s1, rx⟩; rw [hsx] at hx
                  cases rx with | false => cases hx | true =>
                    cases hx; exact sym4StepInst_effects_append L callees allowed s0 sF px lx ix true hsx
              | cons y ys =>
                simp only [sym4ExecNative] at hx
                cases hsx : sym4StepInst L callees allowed s0 px lx ix with
                | none => rw [hsx] at hx; cases hx
                | some q =>
                  rcases q with ⟨s1, rx⟩; rw [hsx] at hx
                  cases rx with | true => cases hx | false =>
                    obtain ⟨ef1, hef1⟩ := sym4StepInst_effects_append L callees allowed s0 s1 px lx ix false hsx
                    obtain ⟨ef2, hef2⟩ := ihx s1 sF hx
                    exact ⟨ef1 ++ ef2, by rw [hef2, hef1, List.append_assoc]⟩
          obtain ⟨tailEffs, hte⟩ := hsubEff (hd2 :: tl2) sym1 symFin hex
          have hremEq : remEffs = stepEffs ++ tailEffs :=
            List.append_cancel_left (by rw [← heffs, hte, hse, List.append_assoc])
          subst hremEq
          have hsnd := sym4StepInst_sound (L := L) (S := S) (havoc := havoc) (ymmHavoc := ymmHavoc)
            (callIdx := callIdx) hloc0 ha hspAlign hspGe hpeakInst hrel hst hse hrep
          rcases hstepEq : stepExt3Inst L a callees S havoc ymmHavoc callIdx st (pc + len) inst with ⟨st1, cost, callIdx1⟩
          rw [hstepEq] at hsnd
          obtain ⟨hok1, hcost1, hcont1, _⟩ := hsnd
          obtain ⟨hpc1, hrel1, hrep1⟩ := hcont1 rfl
          have hhd2pc : hd2.1 = pc + len := by
            rcases hd2 with ⟨pc2, inst2, len2⟩
            simp only [decodedStrictPCs4, Bool.and_eq_true, beq_iff_eq] at hstrictTl
            exact hstrictTl.1.1
          obtain ⟨stFin, insns, hexTl, hinsnsTl, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩ :=
            ih (accInsns + cost) callIdx1 sym1 symFin st1 tailEffs
              (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
              ⟨by rw [hhd2pc]; exact hstrictTl, by rw [hpc1, hhd2pc]⟩
              hpeakTl hrel1 hex hte hrep1
          refine ⟨stFin, insns, ?_, ?_, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩
          · change execExt4Run L a callees S havoc ymmHavoc allDecoded ((hd2 :: tl2).length + 1) accInsns callIdx st = _
            simp only [execExt4Run, hrel.ok, hrel.live, Option.isSome_none,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc0, hf0, hstepEq, hok1, hexTl]
          · rw [hinsnsTl, hcost1]; cases inst with
            | ext2 ei => cases ei <;> simp [sumExt4InstBounds, instCostExt4, Nat.add_assoc]
            | _ => simp [sumExt4InstBounds, instCostExt4, Nat.add_assoc]

/-- **Master Composed Non-Leaf `call_sw` + Big-Endian + AVX2 SIMD Validation Theorem (`validateComposedExt4_sound`):**
    For ANY `Ext3Prog` `P` (leaf OR non-leaf with non-zero caller frame `P.layout.frame`) and
    `Ext4SpecProg` `spec` accepted by `validateComposedExt4 P spec = true`, required non-default
    `(stackMem0 : Mem)`, valid call `a` (`a.stackMem0 = stackMem0`, `a.sp.toNat % 16 = 8`,
    `P.layout.frame ≤ a.sp.toNat`, `ext4PeakStack P S ≤ a.sp.toNat`), certified `CalleeRegionContract`s,
    arbitrary initial `ymm0`, arbitrary SysV GPR `havoc`, and arbitrary volatile `ymmHavoc`:
    1. Terminates deterministically at exact closed-form fuel `ext4StepFuel P` (ZERO `∃ fuel`!)
       with exact closed-form `ResourceUnit.InclusiveNativeInstructions` count `ext4InclusiveBound P S`.
    2. Returns `u.cpu.r .rax = rv` to exact `readMem64Le stackMem0 a.sp` with `u.cpu.ok = true`.
    3. Restores caller `rsp = a.sp + 8` and ALL System V callee-saved GPRs (`rbx, rbp, r12..r15`) —
       including callee-saved registers pushed, used across `call_sw`, and popped by the caller!
    4. Produces exact final heap `u.cpu.heap = hSpec`, satisfies `ExtHeapFootprint`, and enforces
       byte-for-byte read-only memory non-interference! -/
theorem validateComposedExt4_sound
    (stackMem0 : Mem)
    {P : Ext3Prog} {spec : Ext4SpecProg} {a : Call} {S : Nat}
    {ymm0 : ExtYmmFile} {havoc : Nat → Gpr → W} {ymmHavoc : Nat → ExtYmmFile}
    {rv : W} {hSpec : Buf}
    (hval : validateComposedExt4 P spec = true)
    (hstk0 : a.stackMem0 = stackMem0)
    (hsz : a.heap0.size = total a.regions)
    (hspAlign : a.sp.toNat % 16 = 8)
    (hspGe : P.layout.frame ≤ a.sp.toNat)
    (hpeak : ext4PeakStack P S ≤ a.sp.toNat)
    (hcert : ∀ c ∈ P.callees, CalleeRegionCertified a.regions c)
    (heval : evalExt4SpecProg spec a P.callees = some (rv, hSpec)) :
    ∃ u insns,
      execExt4Prog P a S ymm0 havoc ymmHavoc (ext4StepFuel P) = some (u, insns) ∧
      insns = ext4InclusiveBound P S ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le stackMem0 a.sp) ∧
      u.cpu.r .rax = rv ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → u.cpu.r r = a.regs r) ∧
      u.cpu.heap = hSpec ∧
      ExtHeapFootprint a.regions spec.allowedWriteRegions a.heap0 u.cpu.heap ∧
      (∀ p o, locate a.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem a u.cpu.heap p = callerVisibleMem a a.heap0 p) := by
  unfold validateComposedExt4 at hval
  by_cases hloc : P.layout.locals != 0
  · simp [hloc] at hval
  have hloc0 : P.layout.locals = 0 := by simpa using hloc
  simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hval
  cases hdec : decodeExt3Prog P.codeBytes with
  | none => rw [hdec] at hval; cases hval
  | some decoded =>
    rw [hdec] at hval
    by_cases hst : decodedStrictPCs4 0 decoded = false
    · simp [hst] at hval
    have hstrict : decodedStrictPCs4 0 decoded = true := by
      cases h : decodedStrictPCs4 0 decoded <;> simp_all
    simp only [hstrict, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
    cases hnat : sym4ExecNative P.layout P.callees spec.allowedWriteRegions decoded Sym4State.init with
    | none => rw [hnat] at hval; cases hval
    | some natSt =>
      cases hsp : sym4ExecSpec P.callees spec.allowedWriteRegions spec.body initSym4SpecEnv [] 0 with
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
            rw [hnr, hsr] at hval; simp only at hval
            simp only [Bool.and_eq_true, beq_iff_eq] at hval
            obtain ⟨hretEq, heffEq⟩ := hval
            simp only [evalExt4SpecProg] at heval
            cases hev : evalExt4SpecStmt a P.callees spec.allowedWriteRegions spec.body
                (initSlot4 (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)) a.heap0 with
            | none => rw [hev] at heval; cases heval
            | some cRes =>
              rcases cRes with ⟨envCFin, hFin⟩
              rw [hev] at heval
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              let ctx0 : Sym4EvalCtx := ⟨a, fun _ => 0#64, fun _ => 0#256, fun _ => 0#64⟩
              have hrel0 : ∀ k v, initSym4SpecEnv k = some v →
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
                sym4ExecSpec_sound a P.callees spec.allowedWriteRegions spec.body
                  _ envCFin initSym4SpecEnv specEnv [] specEffs 0 nidFin a.heap0 hFin ctx0
                  rfl hrel0 hsp hev
              have hspecEffs : specEffs = newEffs := by simpa using heffs1
              have hnatEffs : natSt.effects = Sym4State.init.effects ++ newEffs := by
                simp only [Sym4State.init, List.nil_append, heffEq, hspecEffs]
              have hrelInit : Sym4Rel P.layout a ctx1 Sym4State.init ⟨entry a, ymm0⟩ := by
                refine ⟨rfl, rfl, Nat.zero_le _, by simp [entry, Call.sp, w, Sym4State.init], rfl, ?_,
                  (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                intro r v hv
                cases r <;> simp only [Sym4State.init] at hv <;> try cases hv
                all_goals simp [entry, Sym4Val.eval, ha1]
              have hfindAll := (decodedStrictPCs4_find 0 decoded hstrict).2
              have hpeakDec : maxExt4PeakStack P.layout P.callees S decoded ≤ a.sp.toNat := by
                simpa [ext4PeakStack, hdec] using hpeak
              have hpcInit : remHeadOk4 ⟨entry a, ymm0⟩ decoded := by
                match decoded, hstrict with
                | [], _ => trivial
                | (pc0, i0, l0) :: tl, hst' =>
                  simp only [decodedStrictPCs4, Bool.and_eq_true, beq_iff_eq] at hst'
                  obtain ⟨⟨hpc0, hl0⟩, htl⟩ := hst'; subst hpc0
                  rw [Nat.zero_add] at htl
                  exact ⟨by simp [decodedStrictPCs4, hl0, htl], rfl⟩
              obtain ⟨stFin, insns, hexRun, hinsns, hokF, hretF, hrspF, hsavedF, hraxF, hheapF⟩ :=
                sym4ExecNative_sound (L := P.layout) (a := a) (callees := P.callees)
                  (allowed := spec.allowedWriteRegions) (S := S) (havoc := havoc) (ymmHavoc := ymmHavoc)
                  (allDecoded := decoded) (ctx := ctx1) (hFin := hFin)
                  hloc0 ha1 hspAlign hspGe hfindAll decoded 0 0 Sym4State.init natSt ⟨entry a, ymm0⟩ newEffs
                  (fun _ hp => hp) hpcInit hpeakDec hrelInit hnat hnatEffs hrep1
              have hfp := replayEffects4_footprint a P.callees spec.allowedWriteRegions ctx1 hcert
                newEffs a.heap0 hFin hsz hrep1
              refine ⟨stFin, insns, ?_, ?_, hokF, by rwa [← hstk0], ?_, hrspF, hsavedF, hheapF,
                by rwa [hheapF], ?_⟩
              · simp only [execExt4Prog, ext4StepFuel, hdec, hexRun]
              · simp only [ext4InclusiveBound, hdec, hinsns, Nat.zero_add]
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
    SECTION 2: Closed-Form Step-Bound & Stack-Bound Synthesis
    (Straight-Line, Bounded Loops, and Stratified Depth-2 `call_sw`)
    ============================================================================ -/

/-- Explicit finite loop trip bound (ZERO unbounded loops!). -/
inductive SynthTripBound where
  | constBound  (k : Nat)
  | linearBound (a b : Nat)
  deriving DecidableEq, Repr

def SynthTripBound.eval (S : Nat) : SynthTripBound → Nat
  | .constBound k    => k
  | .linearBound a b => a * S + b

/-- Stratified depth-2 callee reference (`leaf` = depth 0, `mid` = depth ≤ 1 calling leaves).
    Guarantees acyclicity and depth ≤ 2 by construction! -/
inductive CalleeRef where
  | leaf (idx : Nat)
  | mid  (idx : Nat)
  deriving DecidableEq, Repr

/-- Structured compiler IR for closed-form step-bound & stack-bound synthesis, mirroring
    `native_refine_cli.rs::synth_closed_form_step_bound` and `synth_closed_form_stack_bound`. -/
inductive SynthStmt where
  | nop
  | scalarOp
  | bswapOp
  | loadBE
  | storeBE
  | simd256
  | seq     (s1 s2 : SynthStmt)
  | ifNz    (thenBody elseBody : SynthStmt)
  | forLoop (bound : SynthTripBound) (body : SynthStmt)
  | callSw  (callee : CalleeRef)
  deriving DecidableEq, Repr

structure SynthProg where
  frameBytes    : Nat
  prologueInsns : Nat
  epilogueInsns : Nat
  body          : SynthStmt
  deriving DecidableEq, Repr

/-- Stratified depth-2 call graph: `leafCallees` contain zero `callSw` sites, and
    `midCallees` invoke only `CalleeRef.leaf` indices in `leafCallees`. -/
structure SynthCallGraph where
  leafCallees : List SynthProg
  midCallees  : List SynthProg
  deriving DecidableEq, Repr

/-- Check that a statement has call depth `0` (pure leaf: zero `callSw`). -/
def stmtIsLeaf : SynthStmt → Bool
  | .nop | .scalarOp | .bswapOp | .loadBE | .storeBE | .simd256 => true
  | .seq a b | .ifNz a b => stmtIsLeaf a && stmtIsLeaf b
  | .forLoop _ b => stmtIsLeaf b
  | .callSw _ => false

/-- Check that a statement only calls valid `leafCallees` (call depth ≤ 1). -/
def stmtCallsOnlyLeaves (nLeaves : Nat) : SynthStmt → Bool
  | .nop | .scalarOp | .bswapOp | .loadBE | .storeBE | .simd256 => true
  | .seq a b | .ifNz a b => stmtCallsOnlyLeaves nLeaves a && stmtCallsOnlyLeaves nLeaves b
  | .forLoop _ b => stmtCallsOnlyLeaves nLeaves b
  | .callSw (.leaf idx) => decide (idx < nLeaves)
  | .callSw (.mid _) => false

/-- Check that a top-level statement only calls valid `leafCallees` or `midCallees` (depth ≤ 2). -/
def stmtCallsValid (cg : SynthCallGraph) : SynthStmt → Bool
  | .nop | .scalarOp | .bswapOp | .loadBE | .storeBE | .simd256 => true
  | .seq a b | .ifNz a b => stmtCallsValid cg a && stmtCallsValid cg b
  | .forLoop _ b => stmtCallsValid cg b
  | .callSw (.leaf idx) => decide (idx < cg.leafCallees.length)
  | .callSw (.mid idx)  => decide (idx < cg.midCallees.length)

/-- Well-formedness predicate for a stratified depth-2 call graph. -/
def SynthCallGraph.wellFormed (cg : SynthCallGraph) : Bool :=
  cg.leafCallees.all (fun p => stmtIsLeaf p.body) &&
  cg.midCallees.all (fun p => stmtCallsOnlyLeaves cg.leafCallees.length p.body)

/-- Closed-form step synthesis for a depth-0 (leaf) statement. -/
def synthLeafStmtSteps (S : Nat) : SynthStmt → Nat
  | .nop => 0
  | .scalarOp => 1
  | .bswapOp => 1
  | .loadBE => 2
  | .storeBE => 2
  | .simd256 => 4
  | .seq a b => synthLeafStmtSteps S a + synthLeafStmtSteps S b
  | .ifNz t f => 2 + max (synthLeafStmtSteps S t) (synthLeafStmtSteps S f)
  | .forLoop bd body => bd.eval S * (synthLeafStmtSteps S body + 3) + 2
  | .callSw _ => 0

def synthLeafProgSteps (p : SynthProg) (S : Nat) : Nat :=
  p.prologueInsns + synthLeafStmtSteps S p.body + p.epilogueInsns

/-- Closed-form step synthesis for a depth-≤1 (`mid`) statement invoking `leafCallees`. -/
def synthMidStmtSteps (leaves : List SynthProg) (S : Nat) : SynthStmt → Nat
  | .nop => 0
  | .scalarOp => 1
  | .bswapOp => 1
  | .loadBE => 2
  | .storeBE => 2
  | .simd256 => 4
  | .seq a b => synthMidStmtSteps leaves S a + synthMidStmtSteps leaves S b
  | .ifNz t f => 2 + max (synthMidStmtSteps leaves S t) (synthMidStmtSteps leaves S f)
  | .forLoop bd body => bd.eval S * (synthMidStmtSteps leaves S body + 3) + 2
  | .callSw (.leaf idx) =>
    match leaves[idx]? with
    | some c => 1 + synthLeafProgSteps c S + 1
    | none => 0
  | .callSw (.mid _) => 0

def synthMidProgSteps (leaves : List SynthProg) (p : SynthProg) (S : Nat) : Nat :=
  p.prologueInsns + synthMidStmtSteps leaves S p.body + p.epilogueInsns

/-- **Explicit Computable Closed-Form Step-Bound Function (`synthStepBound`):**
    Computes exact worst-case inclusive native instructions for straight-line, conditional,
    bounded-loop, and depth-2 `call_sw` programs (ZERO existential `∃ fuel`!). -/
def synthTopStmtSteps (cg : SynthCallGraph) (S : Nat) : SynthStmt → Nat
  | .nop => 0
  | .scalarOp => 1
  | .bswapOp => 1
  | .loadBE => 2
  | .storeBE => 2
  | .simd256 => 4
  | .seq a b => synthTopStmtSteps cg S a + synthTopStmtSteps cg S b
  | .ifNz t f => 2 + max (synthTopStmtSteps cg S t) (synthTopStmtSteps cg S f)
  | .forLoop bd body => bd.eval S * (synthTopStmtSteps cg S body + 3) + 2
  | .callSw (.leaf idx) =>
    match cg.leafCallees[idx]? with
    | some c => 1 + synthLeafProgSteps c S + 1
    | none => 0
  | .callSw (.mid idx) =>
    match cg.midCallees[idx]? with
    | some m => 1 + synthMidProgSteps cg.leafCallees m S + 1
    | none => 0

def synthStepBound (cg : SynthCallGraph) (p : SynthProg) (S : Nat) : Nat :=
  p.prologueInsns + synthTopStmtSteps cg S p.body + p.epilogueInsns

/-- Closed-form stack bound for a depth-≤1 (`mid`) statement invoking `leafCallees`. -/
def synthMidStmtPeak (callerFrame : Nat) (leaves : List SynthProg) : SynthStmt → Nat
  | .nop | .scalarOp | .bswapOp | .loadBE | .storeBE | .simd256 => callerFrame
  | .seq a b | .ifNz a b =>
    max (synthMidStmtPeak callerFrame leaves a) (synthMidStmtPeak callerFrame leaves b)
  | .forLoop _ b => synthMidStmtPeak callerFrame leaves b
  | .callSw (.leaf idx) =>
    match leaves[idx]? with
    | some c => callerFrame + 8 + c.frameBytes
    | none => callerFrame
  | .callSw (.mid _) => callerFrame

def synthMidProgStack (leaves : List SynthProg) (p : SynthProg) : Nat :=
  synthMidStmtPeak p.frameBytes leaves p.body

/-- **Explicit Computable Closed-Form Stack-Bound Function (`synthStackBound`):**
    Computes exact peak stack bytes across caller frame + return address (`+ 8`) + depth-1/depth-2
    callee frames (ZERO existential `∃ peakFn`!). -/
def synthTopStmtPeak (callerFrame : Nat) (cg : SynthCallGraph) : SynthStmt → Nat
  | .nop | .scalarOp | .bswapOp | .loadBE | .storeBE | .simd256 => callerFrame
  | .seq a b | .ifNz a b =>
    max (synthTopStmtPeak callerFrame cg a) (synthTopStmtPeak callerFrame cg b)
  | .forLoop _ b => synthTopStmtPeak callerFrame cg b
  | .callSw (.leaf idx) =>
    match cg.leafCallees[idx]? with
    | some c => callerFrame + 8 + c.frameBytes
    | none => callerFrame
  | .callSw (.mid idx) =>
    match cg.midCallees[idx]? with
    | some m => callerFrame + 8 + synthMidProgStack cg.leafCallees m
    | none => callerFrame

def synthStackBound (cg : SynthCallGraph) (p : SynthProg) : Nat :=
  synthTopStmtPeak p.frameBytes cg p.body

private theorem synthMidStmtPeak_ge (cf : Nat) (leaves : List SynthProg) (s : SynthStmt) :
    cf ≤ synthMidStmtPeak cf leaves s := by
  induction s with
  | nop | scalarOp | bswapOp | loadBE | storeBE | simd256 => exact Nat.le_refl _
  | seq a b iha _ | ifNz a b iha _ => exact Nat.le_trans iha (Nat.le_max_left _ _)
  | forLoop _ b ih => exact ih
  | callSw ref =>
    cases ref with
    | leaf idx =>
      simp only [synthMidStmtPeak]
      cases leaves[idx]? with
      | none => exact Nat.le_refl _
      | some c => dsimp only; omega
    | mid _ => exact Nat.le_refl _

private theorem synthTopStmtPeak_ge (cf : Nat) (cg : SynthCallGraph) (s : SynthStmt) :
    cf ≤ synthTopStmtPeak cf cg s := by
  induction s with
  | nop | scalarOp | bswapOp | loadBE | storeBE | simd256 => exact Nat.le_refl _
  | seq a b iha _ | ifNz a b iha _ => exact Nat.le_trans iha (Nat.le_max_left _ _)
  | forLoop _ b ih => exact ih
  | callSw ref =>
    cases ref with
    | leaf idx =>
      simp only [synthTopStmtPeak]
      cases cg.leafCallees[idx]? with
      | none => exact Nat.le_refl _
      | some c => dsimp only; omega
    | mid idx =>
      simp only [synthTopStmtPeak]
      cases cg.midCallees[idx]? with
      | none => exact Nat.le_refl _
      | some m => dsimp only; omega

/-- Fail-closed budget checker rejecting any under-reported step OR stack bound! -/
def checkSynthBudgets (cg : SynthCallGraph) (p : SynthProg) (S claimedSteps claimedStack : Nat) : Bool :=
  cg.wellFormed && stmtCallsValid cg p.body &&
  decide (synthStepBound cg p S ≤ claimedSteps) &&
  decide (synthStackBound cg p ≤ claimedStack)

/-! ### Operational Fuel-Checked Trace Semantics & `synthClosedFormBounds_sound` -/

/-- Runtime branch & loop-trip oracle for non-deterministic branch/early-exit execution traces. -/
structure ExecOracle where
  branchTaken : Nat → Bool
  loopTrips   : Nat → Nat → Nat -- `(siteId, maxTrips) -> actualTrips ≤ maxTrips`

def ExecOracle.valid (o : ExecOracle) : Prop :=
  ∀ site maxT, o.loopTrips site maxT ≤ maxT

/-- Shared top-level bounded-loop executor (structurally recursive in trip count `n`,
    keeping `execLeafStmt`/`execMidStmt`/`execTopStmt` purely structural in `SynthStmt`!). -/
def execSynthLoop (bodyExec : Nat → Nat → Option (Nat × Nat × Nat)) (site : Nat) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, accS, accP, remF =>
    if 2 ≤ remF then some (accS + 2, accP, remF - 2) else none
  | n + 1, accS, accP, remF =>
    if 3 ≤ remF then
      match bodyExec (site + n + 1) (remF - 3) with
      | none => none
      | some (sB, pB, fB) => execSynthLoop bodyExec site n (accS + sB + 3) (max accP pB) fB
    else none

private theorem execSynthLoop_sound (bodyExec : Nat → Nat → Option (Nat × Nat × Nat))
    (site bodySteps peakBound : Nat)
    (hbody : ∀ stSite remF, bodySteps ≤ remF →
      ∃ sB pB fB, bodyExec stSite remF = some (sB, pB, fB) ∧
        sB ≤ bodySteps ∧ sB + fB = remF ∧ pB ≤ peakBound) :
    ∀ n accS accP remF,
      accP ≤ peakBound →
      n * (bodySteps + 3) + 2 ≤ remF →
      ∃ steps peak fRem,
        execSynthLoop bodyExec site n accS accP remF = some (steps, peak, fRem) ∧
        steps ≤ accS + n * (bodySteps + 3) + 2 ∧
        (steps - accS) + fRem = remF ∧
        accS ≤ steps ∧
        peak ≤ peakBound := by
  intro n
  induction n with
  | zero =>
    intro accS accP remF haccP hrem
    have h2 : 2 ≤ remF := by omega
    exact ⟨accS + 2, accP, remF - 2, by simp [execSynthLoop, h2], by omega, by omega, by omega, haccP⟩
  | succ n ihN =>
    intro accS accP remF haccP hrem
    have hmul : (n + 1) * (bodySteps + 3) = n * (bodySteps + 3) + (bodySteps + 3) := Nat.succ_mul _ _
    have h3 : 3 ≤ remF := by omega
    obtain ⟨sB, pB, fB, hB, hsB, hfB, hpB⟩ := hbody (site + n + 1) (remF - 3) (by omega)
    obtain ⟨steps, peak, fRem, hR, hsR, hfR, hgeR, hpR⟩ :=
      ihN (accS + sB + 3) (max accP pB) fB (by omega) (by omega)
    exact ⟨steps, peak, fRem, by simp only [execSynthLoop, h3, ↓reduceIte, hB, hR],
      by omega, by omega, by omega, hpR⟩

/-- Fuel-checked operational execution returning `some (stepsExecuted, peakStackObserved, fuelRem)`
    iff fuel is sufficient to complete execution, or `none` on fuel exhaustion / invalid call. -/
def execLeafStmt (frame : Nat) (S : Nat) (o : ExecOracle) :
    SynthStmt → Nat → Nat → Option (Nat × Nat × Nat)
  | .nop, _, fuel => some (0, frame, fuel)
  | .scalarOp, _, fuel => if 1 ≤ fuel then some (1, frame, fuel - 1) else none
  | .bswapOp, _, fuel => if 1 ≤ fuel then some (1, frame, fuel - 1) else none
  | .loadBE, _, fuel => if 2 ≤ fuel then some (2, frame, fuel - 2) else none
  | .storeBE, _, fuel => if 2 ≤ fuel then some (2, frame, fuel - 2) else none
  | .simd256, _, fuel => if 4 ≤ fuel then some (4, frame, fuel - 4) else none
  | .seq a b, site, fuel =>
    match execLeafStmt frame S o a (site + 1) fuel with
    | none => none
    | some (s1, p1, f1) =>
      match execLeafStmt frame S o b (site + 2) f1 with
      | none => none
      | some (s2, p2, f2) => some (s1 + s2, max p1 p2, f2)
  | .ifNz t f, site, fuel =>
    if 2 ≤ fuel then
      match (if o.branchTaken site then execLeafStmt frame S o t (site + 1) (fuel - 2)
             else execLeafStmt frame S o f (site + 1) (fuel - 2)) with
      | none => none
      | some (s1, p1, f1) => some (2 + s1, p1, f1)
    else none
  | .forLoop bd body, site, fuel =>
    execSynthLoop (execLeafStmt frame S o body) site (o.loopTrips site (bd.eval S)) 0 frame fuel
  | .callSw _, _, _ => none

def execLeafProg (p : SynthProg) (S : Nat) (o : ExecOracle) (fuel : Nat) :
    Option (Nat × Nat × Nat) :=
  if p.prologueInsns + p.epilogueInsns ≤ fuel then
    match execLeafStmt p.frameBytes S o p.body 0 (fuel - p.prologueInsns - p.epilogueInsns) with
    | none => none
    | some (sB, pB, fB) => some (p.prologueInsns + sB + p.epilogueInsns, max p.frameBytes pB, fB)
  else none

def execMidStmt (leaves : List SynthProg) (frame : Nat) (S : Nat) (o : ExecOracle) :
    SynthStmt → Nat → Nat → Option (Nat × Nat × Nat)
  | .nop, _, fuel => some (0, frame, fuel)
  | .scalarOp, _, fuel => if 1 ≤ fuel then some (1, frame, fuel - 1) else none
  | .bswapOp, _, fuel => if 1 ≤ fuel then some (1, frame, fuel - 1) else none
  | .loadBE, _, fuel => if 2 ≤ fuel then some (2, frame, fuel - 2) else none
  | .storeBE, _, fuel => if 2 ≤ fuel then some (2, frame, fuel - 2) else none
  | .simd256, _, fuel => if 4 ≤ fuel then some (4, frame, fuel - 4) else none
  | .seq a b, site, fuel =>
    match execMidStmt leaves frame S o a (site + 1) fuel with
    | none => none
    | some (s1, p1, f1) =>
      match execMidStmt leaves frame S o b (site + 2) f1 with
      | none => none
      | some (s2, p2, f2) => some (s1 + s2, max p1 p2, f2)
  | .ifNz t f, site, fuel =>
    if 2 ≤ fuel then
      match (if o.branchTaken site then execMidStmt leaves frame S o t (site + 1) (fuel - 2)
             else execMidStmt leaves frame S o f (site + 1) (fuel - 2)) with
      | none => none
      | some (s1, p1, f1) => some (2 + s1, p1, f1)
    else none
  | .forLoop bd body, site, fuel =>
    execSynthLoop (execMidStmt leaves frame S o body) site (o.loopTrips site (bd.eval S)) 0 frame fuel
  | .callSw (.leaf idx), _, fuel =>
    match leaves[idx]? with
    | none => none
    | some c =>
      if 2 ≤ fuel then
        match execLeafProg c S o (fuel - 2) with
        | none => none
        | some (sC, pC, fC) => some (1 + sC + 1, frame + 8 + pC, fC)
      else none
  | .callSw (.mid _), _, _ => none

def execMidProg (leaves : List SynthProg) (p : SynthProg) (S : Nat) (o : ExecOracle) (fuel : Nat) :
    Option (Nat × Nat × Nat) :=
  if p.prologueInsns + p.epilogueInsns ≤ fuel then
    match execMidStmt leaves p.frameBytes S o p.body 0 (fuel - p.prologueInsns - p.epilogueInsns) with
    | none => none
    | some (sB, pB, fB) => some (p.prologueInsns + sB + p.epilogueInsns, max p.frameBytes pB, fB)
  else none

def execTopStmt (cg : SynthCallGraph) (frame : Nat) (S : Nat) (o : ExecOracle) :
    SynthStmt → Nat → Nat → Option (Nat × Nat × Nat)
  | .nop, _, fuel => some (0, frame, fuel)
  | .scalarOp, _, fuel => if 1 ≤ fuel then some (1, frame, fuel - 1) else none
  | .bswapOp, _, fuel => if 1 ≤ fuel then some (1, frame, fuel - 1) else none
  | .loadBE, _, fuel => if 2 ≤ fuel then some (2, frame, fuel - 2) else none
  | .storeBE, _, fuel => if 2 ≤ fuel then some (2, frame, fuel - 2) else none
  | .simd256, _, fuel => if 4 ≤ fuel then some (4, frame, fuel - 4) else none
  | .seq a b, site, fuel =>
    match execTopStmt cg frame S o a (site + 1) fuel with
    | none => none
    | some (s1, p1, f1) =>
      match execTopStmt cg frame S o b (site + 2) f1 with
      | none => none
      | some (s2, p2, f2) => some (s1 + s2, max p1 p2, f2)
  | .ifNz t f, site, fuel =>
    if 2 ≤ fuel then
      match (if o.branchTaken site then execTopStmt cg frame S o t (site + 1) (fuel - 2)
             else execTopStmt cg frame S o f (site + 1) (fuel - 2)) with
      | none => none
      | some (s1, p1, f1) => some (2 + s1, p1, f1)
    else none
  | .forLoop bd body, site, fuel =>
    execSynthLoop (execTopStmt cg frame S o body) site (o.loopTrips site (bd.eval S)) 0 frame fuel
  | .callSw (.leaf idx), _, fuel =>
    match cg.leafCallees[idx]? with
    | none => none
    | some c =>
      if 2 ≤ fuel then
        match execLeafProg c S o (fuel - 2) with
        | none => none
        | some (sC, pC, fC) => some (1 + sC + 1, frame + 8 + pC, fC)
      else none
  | .callSw (.mid idx), _, fuel =>
    match cg.midCallees[idx]? with
    | none => none
    | some m =>
      if 2 ≤ fuel then
        match execMidProg cg.leafCallees m S o (fuel - 2) with
        | none => none
        | some (sM, pM, fM) => some (1 + sM + 1, frame + 8 + pM, fM)
      else none

def execSynthProg (cg : SynthCallGraph) (p : SynthProg) (S : Nat) (o : ExecOracle) (fuel : Nat) :
    Option (Nat × Nat) :=
  if p.prologueInsns + p.epilogueInsns ≤ fuel then
    match execTopStmt cg p.frameBytes S o p.body 0 (fuel - p.prologueInsns - p.epilogueInsns) with
    | none => none
    | some (sB, pB, _) => some (p.prologueInsns + sB + p.epilogueInsns, max p.frameBytes pB)
  else none

private theorem execLeafStmt_sound (frame S : Nat) (o : ExecOracle) (ho : o.valid) :
    ∀ (s : SynthStmt), stmtIsLeaf s = true →
      ∀ site fuel, synthLeafStmtSteps S s ≤ fuel →
        ∃ steps peak fRem,
          execLeafStmt frame S o s site fuel = some (steps, peak, fRem) ∧
          steps ≤ synthLeafStmtSteps S s ∧
          steps + fRem = fuel ∧
          peak ≤ frame := by
  intro s
  induction s with
  | nop =>
    intro _ _ fuel _; exact ⟨0, frame, fuel, rfl, Nat.zero_le _, Nat.zero_add _, Nat.le_refl _⟩
  | scalarOp =>
    intro _ _ fuel hf; simp only [synthLeafStmtSteps] at hf
    exact ⟨1, frame, fuel - 1, by simp [execLeafStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | bswapOp =>
    intro _ _ fuel hf; simp only [synthLeafStmtSteps] at hf
    exact ⟨1, frame, fuel - 1, by simp [execLeafStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | loadBE =>
    intro _ _ fuel hf; simp only [synthLeafStmtSteps] at hf
    exact ⟨2, frame, fuel - 2, by simp [execLeafStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | storeBE =>
    intro _ _ fuel hf; simp only [synthLeafStmtSteps] at hf
    exact ⟨2, frame, fuel - 2, by simp [execLeafStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | simd256 =>
    intro _ _ fuel hf; simp only [synthLeafStmtSteps] at hf
    exact ⟨4, frame, fuel - 4, by simp [execLeafStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | seq a b iha ihb =>
    intro hlf site fuel hf
    simp only [stmtIsLeaf, Bool.and_eq_true] at hlf
    simp only [synthLeafStmtSteps] at hf
    obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := iha hlf.1 (site + 1) fuel (by omega)
    obtain ⟨s2, p2, f2, h2, hs2, hf2, hp2⟩ := ihb hlf.2 (site + 2) f1 (by omega)
    exact ⟨s1 + s2, max p1 p2, f2, by simp [execLeafStmt, h1, h2], by simp only [synthLeafStmtSteps]; omega, by omega, by omega⟩
  | ifNz t f iht ihf =>
    intro hlf site fuel hf
    simp only [stmtIsLeaf, Bool.and_eq_true] at hlf
    simp only [synthLeafStmtSteps] at hf
    have h2 : 2 ≤ fuel := by omega
    cases hbr : o.branchTaken site
    · obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := ihf hlf.2 (site + 1) (fuel - 2) (by omega)
      exact ⟨2 + s1, p1, f1, by simp [execLeafStmt, h2, hbr, h1], by simp only [synthLeafStmtSteps]; omega, by omega, hp1⟩
    · obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := iht hlf.1 (site + 1) (fuel - 2) (by omega)
      exact ⟨2 + s1, p1, f1, by simp [execLeafStmt, h2, hbr, h1], by simp only [synthLeafStmtSteps]; omega, by omega, hp1⟩
  | forLoop bd body ih =>
    intro hlf site fuel hf
    simp only [stmtIsLeaf] at hlf
    simp only [synthLeafStmtSteps] at hf
    have htr : o.loopTrips site (bd.eval S) ≤ bd.eval S := ho site (bd.eval S)
    have hmulLe : o.loopTrips site (bd.eval S) * (synthLeafStmtSteps S body + 3) ≤
        bd.eval S * (synthLeafStmtSteps S body + 3) := Nat.mul_le_mul_right _ htr
    obtain ⟨steps, peak, fRem, hR, hsR, hfR, _, hpR⟩ :=
      execSynthLoop_sound (execLeafStmt frame S o body) site (synthLeafStmtSteps S body) frame
        (ih hlf) (o.loopTrips site (bd.eval S)) 0 frame fuel (Nat.le_refl _) (by omega)
    exact ⟨steps, peak, fRem, hR, by simp only [synthLeafStmtSteps]; omega, by omega, hpR⟩
  | callSw _ => intro hlf; cases hlf

private theorem execLeafProg_sound (p : SynthProg) (hlf : stmtIsLeaf p.body = true)
    (S : Nat) (o : ExecOracle) (ho : o.valid) (fuel : Nat)
    (hf : synthLeafProgSteps p S ≤ fuel) :
    ∃ steps peak fRem,
      execLeafProg p S o fuel = some (steps, peak, fRem) ∧
      steps ≤ synthLeafProgSteps p S ∧
      steps + fRem = fuel ∧
      peak ≤ p.frameBytes := by
  simp only [synthLeafProgSteps] at hf
  have hpe : p.prologueInsns + p.epilogueInsns ≤ fuel := by omega
  obtain ⟨sB, pB, fB, hB, hsB, hfB, hpB⟩ :=
    execLeafStmt_sound p.frameBytes S o ho p.body hlf 0 (fuel - p.prologueInsns - p.epilogueInsns) (by omega)
  exact ⟨p.prologueInsns + sB + p.epilogueInsns, max p.frameBytes pB, fB,
    by simp [execLeafProg, hpe, hB], by simp only [synthLeafProgSteps]; omega, by omega, by omega⟩

private theorem execMidStmt_sound (leaves : List SynthProg)
    (hleaves : ∀ c ∈ leaves, stmtIsLeaf c.body = true)
    (frame S : Nat) (o : ExecOracle) (ho : o.valid) :
    ∀ (s : SynthStmt), stmtCallsOnlyLeaves leaves.length s = true →
      ∀ site fuel, synthMidStmtSteps leaves S s ≤ fuel →
        ∃ steps peak fRem,
          execMidStmt leaves frame S o s site fuel = some (steps, peak, fRem) ∧
          steps ≤ synthMidStmtSteps leaves S s ∧
          steps + fRem = fuel ∧
          peak ≤ synthMidStmtPeak frame leaves s := by
  intro s
  induction s with
  | nop =>
    intro _ _ fuel _; exact ⟨0, frame, fuel, rfl, Nat.zero_le _, Nat.zero_add _, Nat.le_refl _⟩
  | scalarOp =>
    intro _ _ fuel hf; simp only [synthMidStmtSteps] at hf
    exact ⟨1, frame, fuel - 1, by simp [execMidStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | bswapOp =>
    intro _ _ fuel hf; simp only [synthMidStmtSteps] at hf
    exact ⟨1, frame, fuel - 1, by simp [execMidStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | loadBE =>
    intro _ _ fuel hf; simp only [synthMidStmtSteps] at hf
    exact ⟨2, frame, fuel - 2, by simp [execMidStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | storeBE =>
    intro _ _ fuel hf; simp only [synthMidStmtSteps] at hf
    exact ⟨2, frame, fuel - 2, by simp [execMidStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | simd256 =>
    intro _ _ fuel hf; simp only [synthMidStmtSteps] at hf
    exact ⟨4, frame, fuel - 4, by simp [execMidStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | seq a b iha ihb =>
    intro hv site fuel hf
    simp only [stmtCallsOnlyLeaves, Bool.and_eq_true] at hv
    simp only [synthMidStmtSteps] at hf
    obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := iha hv.1 (site + 1) fuel (by omega)
    obtain ⟨s2, p2, f2, h2, hs2, hf2, hp2⟩ := ihb hv.2 (site + 2) f1 (by omega)
    exact ⟨s1 + s2, max p1 p2, f2, by simp [execMidStmt, h1, h2],
      by simp only [synthMidStmtSteps]; omega, by omega, by simp only [synthMidStmtPeak]; omega⟩
  | ifNz t f iht ihf =>
    intro hv site fuel hf
    simp only [stmtCallsOnlyLeaves, Bool.and_eq_true] at hv
    simp only [synthMidStmtSteps] at hf
    have h2 : 2 ≤ fuel := by omega
    cases hbr : o.branchTaken site
    · obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := ihf hv.2 (site + 1) (fuel - 2) (by omega)
      exact ⟨2 + s1, p1, f1, by simp [execMidStmt, h2, hbr, h1],
        by simp only [synthMidStmtSteps]; omega, by omega, by simp only [synthMidStmtPeak]; omega⟩
    · obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := iht hv.1 (site + 1) (fuel - 2) (by omega)
      exact ⟨2 + s1, p1, f1, by simp [execMidStmt, h2, hbr, h1],
        by simp only [synthMidStmtSteps]; omega, by omega, by simp only [synthMidStmtPeak]; omega⟩
  | forLoop bd body ih =>
    intro hv site fuel hf
    simp only [stmtCallsOnlyLeaves] at hv
    simp only [synthMidStmtSteps] at hf
    have hcfLe : frame ≤ synthMidStmtPeak frame leaves body := synthMidStmtPeak_ge frame leaves body
    have htr : o.loopTrips site (bd.eval S) ≤ bd.eval S := ho site (bd.eval S)
    have hmulLe : o.loopTrips site (bd.eval S) * (synthMidStmtSteps leaves S body + 3) ≤
        bd.eval S * (synthMidStmtSteps leaves S body + 3) := Nat.mul_le_mul_right _ htr
    obtain ⟨steps, peak, fRem, hR, hsR, hfR, _, hpR⟩ :=
      execSynthLoop_sound (execMidStmt leaves frame S o body) site
        (synthMidStmtSteps leaves S body) (synthMidStmtPeak frame leaves body)
        (ih hv) (o.loopTrips site (bd.eval S)) 0 frame fuel hcfLe (by omega)
    exact ⟨steps, peak, fRem, hR, by simp only [synthMidStmtSteps]; omega, by omega, hpR⟩
  | callSw ref =>
    cases ref with
    | mid _ => intro hv; cases hv
    | leaf idx =>
      intro hv _ fuel hf
      simp only [stmtCallsOnlyLeaves, decide_eq_true_eq] at hv
      have hcEq : leaves[idx]? = some leaves[idx] := List.getElem?_eq_getElem hv
      simp only [synthMidStmtSteps, hcEq] at hf
      have h2 : 2 ≤ fuel := by omega
      have hlfC : stmtIsLeaf leaves[idx].body = true := hleaves _ (List.getElem_mem hv)
      obtain ⟨sC, pC, fC, hC, hsC, hfC, hpC⟩ :=
        execLeafProg_sound leaves[idx] hlfC S o ho (fuel - 2) (by omega)
      refine ⟨1 + sC + 1, frame + 8 + pC, fC, ?_, ?_, by omega, ?_⟩
      · simp only [execMidStmt, hcEq, h2, ↓reduceIte, hC]
      · simp only [synthMidStmtSteps, hcEq]; omega
      · simp only [synthMidStmtPeak, hcEq]; omega

private theorem execMidProg_sound (leaves : List SynthProg)
    (hleaves : ∀ c ∈ leaves, stmtIsLeaf c.body = true)
    (p : SynthProg) (hv : stmtCallsOnlyLeaves leaves.length p.body = true)
    (S : Nat) (o : ExecOracle) (ho : o.valid) (fuel : Nat)
    (hf : synthMidProgSteps leaves p S ≤ fuel) :
    ∃ steps peak fRem,
      execMidProg leaves p S o fuel = some (steps, peak, fRem) ∧
      steps ≤ synthMidProgSteps leaves p S ∧
      steps + fRem = fuel ∧
      peak ≤ synthMidProgStack leaves p := by
  simp only [synthMidProgSteps] at hf
  have hpe : p.prologueInsns + p.epilogueInsns ≤ fuel := by omega
  have hcfLe := synthMidStmtPeak_ge p.frameBytes leaves p.body
  obtain ⟨sB, pB, fB, hB, hsB, hfB, hpB⟩ :=
    execMidStmt_sound leaves hleaves p.frameBytes S o ho p.body hv 0 (fuel - p.prologueInsns - p.epilogueInsns) (by omega)
  exact ⟨p.prologueInsns + sB + p.epilogueInsns, max p.frameBytes pB, fB,
    by simp [execMidProg, hpe, hB], by simp only [synthMidProgSteps]; omega, by omega,
    by simp only [synthMidProgStack]; omega⟩

private theorem execTopStmt_sound (cg : SynthCallGraph)
    (hcg : cg.wellFormed = true) (frame S : Nat) (o : ExecOracle) (ho : o.valid) :
    ∀ (s : SynthStmt), stmtCallsValid cg s = true →
      ∀ site fuel, synthTopStmtSteps cg S s ≤ fuel →
        ∃ steps peak fRem,
          execTopStmt cg frame S o s site fuel = some (steps, peak, fRem) ∧
          steps ≤ synthTopStmtSteps cg S s ∧
          steps + fRem = fuel ∧
          peak ≤ synthTopStmtPeak frame cg s := by
  simp only [SynthCallGraph.wellFormed, Bool.and_eq_true, List.all_eq_true] at hcg
  obtain ⟨hleaves, hmids⟩ := hcg
  intro s
  induction s with
  | nop =>
    intro _ _ fuel _; exact ⟨0, frame, fuel, rfl, Nat.zero_le _, Nat.zero_add _, Nat.le_refl _⟩
  | scalarOp =>
    intro _ _ fuel hf; simp only [synthTopStmtSteps] at hf
    exact ⟨1, frame, fuel - 1, by simp [execTopStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | bswapOp =>
    intro _ _ fuel hf; simp only [synthTopStmtSteps] at hf
    exact ⟨1, frame, fuel - 1, by simp [execTopStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | loadBE =>
    intro _ _ fuel hf; simp only [synthTopStmtSteps] at hf
    exact ⟨2, frame, fuel - 2, by simp [execTopStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | storeBE =>
    intro _ _ fuel hf; simp only [synthTopStmtSteps] at hf
    exact ⟨2, frame, fuel - 2, by simp [execTopStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | simd256 =>
    intro _ _ fuel hf; simp only [synthTopStmtSteps] at hf
    exact ⟨4, frame, fuel - 4, by simp [execTopStmt, hf], Nat.le_refl _, by omega, Nat.le_refl _⟩
  | seq a b iha ihb =>
    intro hv site fuel hf
    simp only [stmtCallsValid, Bool.and_eq_true] at hv
    simp only [synthTopStmtSteps] at hf
    obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := iha hv.1 (site + 1) fuel (by omega)
    obtain ⟨s2, p2, f2, h2, hs2, hf2, hp2⟩ := ihb hv.2 (site + 2) f1 (by omega)
    exact ⟨s1 + s2, max p1 p2, f2, by simp [execTopStmt, h1, h2],
      by simp only [synthTopStmtSteps]; omega, by omega, by simp only [synthTopStmtPeak]; omega⟩
  | ifNz t f iht ihf =>
    intro hv site fuel hf
    simp only [stmtCallsValid, Bool.and_eq_true] at hv
    simp only [synthTopStmtSteps] at hf
    have h2 : 2 ≤ fuel := by omega
    cases hbr : o.branchTaken site
    · obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := ihf hv.2 (site + 1) (fuel - 2) (by omega)
      exact ⟨2 + s1, p1, f1, by simp [execTopStmt, h2, hbr, h1],
        by simp only [synthTopStmtSteps]; omega, by omega, by simp only [synthTopStmtPeak]; omega⟩
    · obtain ⟨s1, p1, f1, h1, hs1, hf1, hp1⟩ := iht hv.1 (site + 1) (fuel - 2) (by omega)
      exact ⟨2 + s1, p1, f1, by simp [execTopStmt, h2, hbr, h1],
        by simp only [synthTopStmtSteps]; omega, by omega, by simp only [synthTopStmtPeak]; omega⟩
  | forLoop bd body ih =>
    intro hv site fuel hf
    simp only [stmtCallsValid] at hv
    simp only [synthTopStmtSteps] at hf
    have hcfLe : frame ≤ synthTopStmtPeak frame cg body := synthTopStmtPeak_ge frame cg body
    have htr : o.loopTrips site (bd.eval S) ≤ bd.eval S := ho site (bd.eval S)
    have hmulLe : o.loopTrips site (bd.eval S) * (synthTopStmtSteps cg S body + 3) ≤
        bd.eval S * (synthTopStmtSteps cg S body + 3) := Nat.mul_le_mul_right _ htr
    obtain ⟨steps, peak, fRem, hR, hsR, hfR, _, hpR⟩ :=
      execSynthLoop_sound (execTopStmt cg frame S o body) site
        (synthTopStmtSteps cg S body) (synthTopStmtPeak frame cg body)
        (ih hv) (o.loopTrips site (bd.eval S)) 0 frame fuel hcfLe (by omega)
    exact ⟨steps, peak, fRem, hR, by simp only [synthTopStmtSteps]; omega, by omega, hpR⟩
  | callSw ref =>
    cases ref with
    | leaf idx =>
      intro hv _ fuel hf
      simp only [stmtCallsValid, decide_eq_true_eq] at hv
      have hcEq : cg.leafCallees[idx]? = some cg.leafCallees[idx] := List.getElem?_eq_getElem hv
      simp only [synthTopStmtSteps, hcEq] at hf
      have h2 : 2 ≤ fuel := by omega
      have hlfC := hleaves _ (List.getElem_mem hv)
      obtain ⟨sC, pC, fC, hC, hsC, hfC, hpC⟩ :=
        execLeafProg_sound cg.leafCallees[idx] hlfC S o ho (fuel - 2) (by omega)
      refine ⟨1 + sC + 1, frame + 8 + pC, fC, ?_, ?_, by omega, ?_⟩
      · simp only [execTopStmt, hcEq, h2, ↓reduceIte, hC]
      · simp only [synthTopStmtSteps, hcEq]; omega
      · simp only [synthTopStmtPeak, hcEq]; omega
    | mid idx =>
      intro hv _ fuel hf
      simp only [stmtCallsValid, decide_eq_true_eq] at hv
      have hmEq : cg.midCallees[idx]? = some cg.midCallees[idx] := List.getElem?_eq_getElem hv
      simp only [synthTopStmtSteps, hmEq] at hf
      have h2 : 2 ≤ fuel := by omega
      have hmidM := hmids _ (List.getElem_mem hv)
      obtain ⟨sM, pM, fM, hM, hsM, hfM, hpM⟩ :=
        execMidProg_sound cg.leafCallees hleaves cg.midCallees[idx] hmidM S o ho (fuel - 2) (by omega)
      refine ⟨1 + sM + 1, frame + 8 + pM, fM, ?_, ?_, by omega, ?_⟩
      · simp only [execTopStmt, hmEq, h2, ↓reduceIte, hM]
      · simp only [synthTopStmtSteps, hmEq]; omega
      · simp only [synthTopStmtPeak, hmEq]; omega

/-- **Closed-Form Step-Bound & Stack-Bound Synthesis Theorem (`synthClosedFormBounds_sound`):**
    For ANY well-formed stratified depth-2 call graph `cg` and valid program `p` (straight-line,
    conditional, bounded-loop, and depth-2 `call_sw`), ANY input measure `S`, and ANY runtime
    branch & bounded-trip oracle `o` (`o.valid`):
    1. `execSynthProg cg p S o (synthStepBound cg p S)` terminates deterministically at the
       EXACT computable closed-form fuel `synthStepBound cg p S` (ZERO existential `∃ fuel`!),
    2. Executed inclusive native steps satisfy `steps ≤ synthStepBound cg p S`,
    3. Observed peak stack depth satisfies `peakStack ≤ synthStackBound cg p`! -/
theorem synthClosedFormBounds_sound
    {cg : SynthCallGraph} {p : SynthProg} {S : Nat} {o : ExecOracle}
    (hcg : cg.wellFormed = true)
    (hp : stmtCallsValid cg p.body = true)
    (ho : o.valid) :
    ∃ steps peakStack,
      execSynthProg cg p S o (synthStepBound cg p S) = some (steps, peakStack) ∧
      steps ≤ synthStepBound cg p S ∧
      peakStack ≤ synthStackBound cg p := by
  have hpe : p.prologueInsns + p.epilogueInsns ≤ synthStepBound cg p S := by
    simp only [synthStepBound]; omega
  have hcfLe := synthTopStmtPeak_ge p.frameBytes cg p.body
  obtain ⟨sB, pB, fB, hB, hsB, _, hpB⟩ :=
    execTopStmt_sound cg hcg p.frameBytes S o ho p.body hp 0
      (synthStepBound cg p S - p.prologueInsns - p.epilogueInsns) (by simp only [synthStepBound]; omega)
  exact ⟨p.prologueInsns + sB + p.epilogueInsns, max p.frameBytes pB,
    by simp [execSynthProg, hpe, hB],
    by simp only [synthStepBound]; omega,
    by simp only [synthStackBound]; omega⟩

/-! ============================================================================
    SECTION 3: Concrete End-to-End Witnesses & Fail-Closed Negative Controls
    ============================================================================ -/

/-! ### Witness A: Non-Leaf Big-Endian Wire-Framing Caller Invoking Certified Leaf Callee -/

/-- Concrete 40-byte, 16-instruction non-leaf x86-64 machine code verified bit-exact by
    `llvm-mc 21.1.8 --triple=x86_64 --show-encoding`:
    - `0x00`: `pushq %rbx`          (`53`)               -- L.frame = 24 (`24 % 16 = 8`, aligns `rsp` to 16B!)
    - `0x01`: `pushq %r12`          (`41 54`)
    - `0x03`: `pushq %r13`          (`41 55`)
    - `0x05`: `movq %rsi, %rbx`     (`48 89 F3`)         -- save writable output pointer across `call_sw`
    - `0x08`: `movq (%rdi), %rax`   (`48 8B 07`)         -- load 8-byte wire header
    - `0x0B`: `bswapq %rax`         (`48 0F C8`)         -- big-endian `loadBE64`
    - `0x0E`: `movq %rax, %r12`     (`49 89 C4`)         -- preserve header word in callee-saved `%r12` across `call_sw`
    - `0x11`: `callq 0x100`         (`E8 EA 00 00 00`)   -- `0x16 + 0xEA = 0x100` (`witness4Callee`)
    - `0x16`: `xorq %r12, %rax`     (`4C 31 E0`)         -- combine callee return value with preserved `%r12`
    - `0x19`: `movq %rax, %rcx`     (`48 89 C1`)
    - `0x1C`: `bswapq %rcx`         (`48 0F C9`)         -- big-endian `storeBE64`
    - `0x1F`: `movq %rcx, (%rbx)`   (`48 89 0B`)         -- write framed big-endian word to output region
    - `0x22`: `popq %r13`           (`41 5D`)            -- restore callee-saved registers & frame
    - `0x24`: `popq %r12`           (`41 5C`)
    - `0x26`: `popq %rbx`           (`5B`)
    - `0x27`: `retq`                (`C3`) -/
def witnessExt4CallerBytes : List UInt8 :=
  [0x53,
   0x41, 0x54,
   0x41, 0x55,
   0x48, 0x89, 0xF3,
   0x48, 0x8B, 0x07,
   0x48, 0x0F, 0xC8,
   0x49, 0x89, 0xC4,
   0xE8, 0xEA, 0x00, 0x00, 0x00,
   0x4C, 0x31, 0xE0,
   0x48, 0x89, 0xC1,
   0x48, 0x0F, 0xC9,
   0x48, 0x89, 0x0B,
   0x41, 0x5D,
   0x41, 0x5C,
   0x5B,
   0xC3]

def witnessExt4CallerLayout : Layout := ⟨[], [.rbx, .r12, .r13], 0⟩

def witnessExt4CallerProg : Ext3Prog :=
  ⟨witnessExt4CallerLayout, witnessExt4CallerBytes, [witness4Callee]⟩

def witnessExt4CallerSpec : Ext4SpecProg :=
  ⟨12, [1],
   .seq (.loadBE64 10 0 0#64)
   (.seq (.callSW 11 0 [0, 1, 2, 3])
   (.seq (.alu64 .bxor 12 11 10)
         (.storeBE64 1 0#64 12)))⟩

theorem witnessExt4Caller_validates :
    validateComposedExt4 witnessExt4CallerProg witnessExt4CallerSpec = true := by
  decide +kernel

theorem witnessExt4Caller_closed_form_bounds (S : Nat) :
    ext4InclusiveBound witnessExt4CallerProg S = 29 + 4 * S ∧
    ext4PeakStack witnessExt4CallerProg S = 96 + 8 * S ∧
    ext4StepFuel witnessExt4CallerProg = 16 := by
  have hdec : decodeExt3Prog witnessExt4CallerBytes = some [
      (0,  .ext2 (.base (.reg (.pushReg .rbx))), 1),
      (1,  .ext2 (.base (.reg (.pushReg .r12))), 2),
      (3,  .ext2 (.base (.reg (.pushReg .r13))), 2),
      (5,  .ext2 (.base (.reg (.movRR .rbx .rsi))), 3),
      (8,  .ext2 (.base (.load false .rax ⟨.rdi, none, 0#64⟩)), 3),
      (11, .ext2 (.bswap64 .rax), 3),
      (14, .ext2 (.base (.reg (.movRR .r12 .rax))), 3),
      (17, .ext2 (.callRel32 0xEA#32), 5),
      (22, .ext2 (.base (.reg (.aluRR .bxor .rax .r12))), 3),
      (25, .ext2 (.base (.reg (.movRR .rcx .rax))), 3),
      (28, .ext2 (.bswap64 .rcx), 3),
      (31, .ext2 (.base (.store false ⟨.rbx, none, 0#64⟩ .rcx)), 3),
      (34, .ext2 (.base (.reg (.popReg .r13))), 2),
      (36, .ext2 (.base (.reg (.popReg .r12))), 2),
      (38, .ext2 (.base (.reg (.popReg .rbx))), 1),
      (39, .ext2 (.base (.reg .ret)), 1)] := by
    decide +kernel
  have happ : applyRel32 22 0xEA#32 = some 0x100 := by decide
  refine ⟨?_, ?_, by simp [ext4StepFuel, witnessExt4CallerProg, hdec]⟩
  · simp only [ext4InclusiveBound, witnessExt4CallerProg, hdec, sumExt4InstBounds, happ,
      findCallee2ByPC, witness4Callee, beq_self_eq_true, ↓reduceIte]
    change 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (12 + 4 * S) + 1) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) = 29 + 4 * S
    omega
  · simp only [ext4PeakStack, witnessExt4CallerProg, hdec, maxExt4PeakStack, happ,
      findCallee2ByPC, witness4Callee, witnessExt4CallerLayout, beq_self_eq_true, ↓reduceIte,
      Layout.frame, Layout.top, Layout.pushes, List.length_cons, List.length_nil]
    change max (24 + 8 + (64 + 8 * S)) 24 = 96 + 8 * S
    omega

/-- **Concrete End-to-End Non-Leaf Big-Endian Wire Caller Witness Theorem:**
    Proves `witnessExt4CallerProg` (`L.frame = 24`, `push/pop rbx,r12,r13`, `loadBE64`,
    certified `call_sw`, `xor`, `storeBE64`) refines `witnessExt4CallerSpec` for EVERY valid
    call `a` with exact closed-form `29 + 4 * S` inclusive instructions, `96 + 8 * S` peak stack,
    full callee-saved & caller-frame restoration, return address preservation from `stackMem0`,
    and read-only memory non-interference! -/
theorem witnessExt4Caller_e2e
    (stackMem0 : Mem) (a : Call) (S : Nat) (ymm0 : ExtYmmFile)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile) {rv : W} {hSpec : Buf}
    (hstk0 : a.stackMem0 = stackMem0)
    (hsz : a.heap0.size = total a.regions)
    (hspAlign : a.sp.toNat % 16 = 8)
    (hsp : 96 + 8 * S ≤ a.sp.toNat)
    (heval : evalExt4SpecProg witnessExt4CallerSpec a [witness4Callee] = some (rv, hSpec)) :
    ∃ u,
      execExt4Prog witnessExt4CallerProg a S ymm0 havoc ymmHavoc 16 = some (u, 29 + 4 * S) ∧
      u.cpu.ok = true ∧
      u.cpu.returned = some (readMem64Le stackMem0 a.sp) ∧
      u.cpu.r .rax = rv ∧
      u.cpu.r .rsp = a.sp + 8#64 ∧
      (∀ r : Gpr, r.isSysVPreserved = true → r ≠ .rsp → u.cpu.r r = a.regs r) ∧
      u.cpu.heap = hSpec ∧
      ExtHeapFootprint a.regions [1] a.heap0 u.cpu.heap ∧
      (∀ p o, locate a.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem a u.cpu.heap p = callerVisibleMem a a.heap0 p) := by
  have hb := witnessExt4Caller_closed_form_bounds S
  have hframe24 : witnessExt4CallerProg.layout.frame = 24 := by decide
  have hcert : ∀ c ∈ witnessExt4CallerProg.callees, CalleeRegionCertified a.regions c := by
    intro c hc; simp [witnessExt4CallerProg] at hc; subst hc; exact witness4Callee_certified a.regions
  obtain ⟨u, insns, hex, hins, hok, hret, hrax, hrsp, hsaved, hheap, hfp, hro⟩ :=
    validateComposedExt4_sound stackMem0 witnessExt4Caller_validates hstk0 hsz hspAlign
      (by omega) (by rw [hb.2.1]; exact hsp) hcert heval
  rw [hb.2.2, hins, hb.1] at hex
  exact ⟨u, hex, hok, hret, hrax, hrsp, hsaved, hheap, hfp, hro⟩

/-! ### Witness B: Composed AVX2 256-Bit `vpaddq` + `vmovdquStore` Kernel -/

/-- Concrete 21-byte AVX2 `vpaddq` kernel verified bit-exact by `llvm-mc 21.1.8`:
    - `vmovdqu (%rdi), %ymm0`        (`C5 FE 6F 07`)
    - `vmovdqu (%rsi), %ymm1`        (`C5 FE 6F 0E`)
    - `vpaddq %ymm1, %ymm0, %ymm2`   (`C5 FD D4 D1`)
    - `vmovdqu %ymm2, (%rdx)`        (`C5 FE 7F 12`)
    - `vzeroupper`                   (`C5 F8 77`)
    - `movq %rdx, %rax`              (`48 89 D0`)
    - `retq`                         (`C3`) -/
def witnessExt4SimdBytes : List UInt8 :=
  [0xC5, 0xFE, 0x6F, 0x07,
   0xC5, 0xFE, 0x6F, 0x0E,
   0xC5, 0xFD, 0xD4, 0xD1,
   0xC5, 0xFE, 0x7F, 0x12,
   0xC5, 0xF8, 0x77,
   0x48, 0x89, 0xD0,
   0xC3]

def witnessExt4SimdProg : Ext3Prog := ⟨⟨[], [], 0⟩, witnessExt4SimdBytes, []⟩

def witnessExt4SimdSpec : Ext4SpecProg :=
  ⟨2, [2], .avx2BinMem .vpaddq 2 0#64 0 0#64 1 0#64⟩

theorem witnessExt4Simd_validates :
    validateComposedExt4 witnessExt4SimdProg witnessExt4SimdSpec = true := by
  decide +kernel

theorem witnessExt4Simd_e2e
    (stackMem0 : Mem) (a : Call) (ymm0 : ExtYmmFile)
    (havoc : Nat → Gpr → W) (ymmHavoc : Nat → ExtYmmFile)
    {rA oA rB oB oD : Nat} {wrA wrB : Bool} {vA vB : Ymm}
    (hstk0 : a.stackMem0 = stackMem0)
    (hsz : a.heap0.size = total a.regions)
    (hspAlign : a.sp.toNat % 16 = 8)
    (hlocA : locateIdx a.regions 0 0 (a.regs .rdi).toNat 32 = some (rA, oA, wrA))
    (hlocB : locateIdx a.regions 0 0 (a.regs .rsi).toNat 32 = some (rB, oB, wrB))
    (hlocD : locateIdx a.regions 0 0 (a.regs .rdx).toNat 32 = some (2, oD, true))
    (hlA : loadBytes256 a.heap0 oA = some vA)
    (hlB : loadBytes256 a.heap0 oB = some vB)
    (hszA : oA + 32 ≤ a.heap0.size) (hszB : oB + 32 ≤ a.heap0.size) (hszD : oD + 32 ≤ a.heap0.size)
    (hdisjA : disjoint32 oD oA) (hdisjB : disjoint32 oD oB) :
    ∃ u,
      execExt4Prog witnessExt4SimdProg a 0 ymm0 havoc ymmHavoc 7 = some (u, 7) ∧
      u.cpu.r .rax = a.regs .rdx ∧
      some u.cpu.heap = scalar4BinLoop (· + ·) oA oB oD a.heap0 ∧
      ExtHeapFootprint a.regions [2] a.heap0 u.cpu.heap := by
  have heval : evalExt4SpecProg witnessExt4SimdSpec a [] =
      some (a.regs .rdx, writeBytes256 oD (vpaddq256 vA vB) a.heap0) := by
    simp [evalExt4SpecProg, witnessExt4SimdSpec, evalExt4SpecStmt, initSlot4, evalExt4SimdBin,
      hlocA, hlocB, hlocD, hlA, hlB]
  have hb : ext4InclusiveBound witnessExt4SimdProg 0 = 7 ∧
      ext4StepFuel witnessExt4SimdProg = 7 ∧
      ext4PeakStack witnessExt4SimdProg 0 = 0 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨u, insns, hex, hins, _, _, hrax, _, _, hheap, hfp, _⟩ :=
    validateComposedExt4_sound stackMem0 witnessExt4Simd_validates hstk0 hsz hspAlign
      (Nat.zero_le _) (by rw [hb.2.2]; exact Nat.zero_le _) (fun _ h => by cases h) heval
  rw [hb.2.1, hins, hb.1] at hex
  have href := avx2_vpaddq_refines_scalar4 oA oB oD a.heap0 hlA hlB hszA hszB hszD hdisjA hdisjB
  simp only [NobleNativeExt3.avx2BinStep, hlA, hlB] at href
  exact ⟨u, hex, hrax, by rw [hheap]; exact href, hfp⟩

/-! ### Witness C: Depth-2 `call_sw` + Bounded-Loop Closed-Form Bound Synthesis -/

def synthLeafBeHash : SynthProg where
  frameBytes := 8
  prologueInsns := 1
  epilogueInsns := 2
  body := .seq .loadBE (.seq .bswapOp .scalarOp)

def synthMidWireFrame : SynthProg where
  frameBytes := 16
  prologueInsns := 2
  epilogueInsns := 3
  body := .seq .loadBE (.seq (.callSw (.leaf 0)) .storeBE)

def synthDepth2CG : SynthCallGraph :=
  ⟨[synthLeafBeHash], [synthMidWireFrame]⟩

def synthTopBatchCaller : SynthProg where
  frameBytes := 24
  prologueInsns := 3
  epilogueInsns := 4
  body := .forLoop (.linearBound 1 0) (.seq .loadBE (.callSw (.mid 0)))

theorem synthDepth2_closed_form_exact (S : Nat) :
    synthDepth2CG.wellFormed = true ∧
    stmtCallsValid synthDepth2CG synthTopBatchCaller.body = true ∧
    synthStepBound synthDepth2CG synthTopBatchCaller S = 25 * S + 9 ∧
    synthStackBound synthDepth2CG synthTopBatchCaller = 64 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp only [synthStepBound, synthTopBatchCaller, synthTopStmtSteps, SynthTripBound.eval,
    synthDepth2CG, synthMidProgSteps, synthMidWireFrame, synthMidStmtSteps,
    synthLeafProgSteps, synthLeafBeHash, synthLeafStmtSteps, List.getElem?_cons_zero]
  omega

theorem synthDepth2_e2e_sound (S : Nat) (o : ExecOracle) (ho : o.valid) :
    ∃ steps peakStack,
      execSynthProg synthDepth2CG synthTopBatchCaller S o (25 * S + 9) = some (steps, peakStack) ∧
      steps ≤ 25 * S + 9 ∧
      peakStack ≤ 64 := by
  have h := synthDepth2_closed_form_exact S
  obtain ⟨steps, peak, hex, hst, hpk⟩ := synthClosedFormBounds_sound h.1 h.2.1 ho
  rw [h.2.2.1] at hex hst
  rw [h.2.2.2] at hpk
  exact ⟨steps, peak, hex, hst, hpk⟩

/-! ### Fail-Closed Negative Controls (a)–(c) -/

/-- **Negative Control (a) — Under-Reported Step Bound Rejected Fail-Closed:**
    1. `checkSynthBudgets` returns `false` whenever `claimedSteps = synthStepBound - 1`.
    2. `execSynthProg` on worst-case oracle fails closed (`= none`) when given `synthStepBound - 1`
       fuel (`25 * S + 8` for `S = 2`, i.e., `58 < 59`!). -/
theorem negA_under_reported_step_bound_rejected :
    let worstOracle : ExecOracle := ⟨fun _ => true, fun _ m => m⟩
    checkSynthBudgets synthDepth2CG synthTopBatchCaller 2 58 64 = false ∧
    execSynthProg synthDepth2CG synthTopBatchCaller 2 worstOracle 58 = none := by
  decide

/-- **Negative Control (b) — Uncertified / Clobbering Callee Rejected Fail-Closed:**
    A callee contract with `calleeSavedPreserved = false` (or `framePreserved = false`) is
    rejected BOTH by `validateComposedExt4 = false` AND dynamically by `stepExt3Inst` (`ok = false`)! -/
def rogueClobberExt4Callee : Ext3Callee :=
  { witness4Callee with calleeSavedPreserved := false }

def rogueFrameExt4Callee : Ext3Callee :=
  { witness4Callee with framePreserved := false }

theorem negB_uncertified_clobbering_callee_rejected (a : Call) (ymm0 : ExtYmmFile) (S : Nat) :
    validateComposedExt4 ⟨witnessExt4CallerLayout, witnessExt4CallerBytes, [rogueClobberExt4Callee]⟩
      witnessExt4CallerSpec = false ∧
    validateComposedExt4 ⟨witnessExt4CallerLayout, witnessExt4CallerBytes, [rogueFrameExt4Callee]⟩
      witnessExt4CallerSpec = false ∧
    (stepExt3Inst witnessExt4CallerLayout a [rogueClobberExt4Callee] S
      (fun _ _ => 0#64) (fun _ _ => 0#256) 0 ⟨entry a, ymm0⟩ 22
      (.ext2 (.callRel32 0xEA#32))).1.cpu.ok = false := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have happ : applyRel32 22 0xEA#32 = some 0x100 := by decide
  simp [stepExt3Inst, happ, findCallee2ByPC, stepCallSwContract, rogueClobberExt4Callee, witness4Callee]

/-- **Negative Control (c) — Mismatched `bswap` Endianness Rejected Fail-Closed:**
    Replacing `bswap64 %rax` (`48 0F C8`) with `bswap32 %eax` (`0F C8`) in the non-leaf
    big-endian wire-framing caller is rejected fail-closed (`validateComposedExt4 = false`),
    and concrete witness `0x0102030405060708#64` proves `bswap32 ≠ bswap64`! -/
def negCWrongEndianCallerBytes : List UInt8 :=
  [0x53,
   0x41, 0x54,
   0x41, 0x55,
   0x48, 0x89, 0xF3,
   0x48, 0x8B, 0x07,
   0x0F, 0xC8,               -- BUG: bswap32 instead of bswap64!
   0x49, 0x89, 0xC4,
   0xE8, 0xEB, 0x00, 0x00, 0x00, -- adjusted rel32 so target is still 0x100!
   0x4C, 0x31, 0xE0,
   0x48, 0x89, 0xC1,
   0x48, 0x0F, 0xC9,
   0x48, 0x89, 0x0B,
   0x41, 0x5D,
   0x41, 0x5C,
   0x5B,
   0xC3]

theorem negC_mismatched_bswap_endianness_rejected :
    validateComposedExt4 ⟨witnessExt4CallerLayout, negCWrongEndianCallerBytes, [witness4Callee]⟩
      witnessExt4CallerSpec = false ∧
    bswap32 0x0102030405060708#64 ≠ bswap64 0x0102030405060708#64 := by
  exact ⟨by decide +kernel, by decide⟩

end NobleNativeExt4
