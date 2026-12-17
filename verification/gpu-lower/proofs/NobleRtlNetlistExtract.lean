import FpgaRtlPipelineSem
import NobleRtlRecurrenceEquivSem
import Riscv64InOrderSem

/-!
# Formal Golden RTL Netlist Extraction & Open RISC-V Softcore Retirement Bridge (`NobleRtlNetlistExtract`)

Pure Lean 4.35 formalization (`0 sorryAx`, `0 native_decide`, `0 bv_decide`,
axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, zero duplicate core types)
bridging Noble's clocked Lean RTL specifications (`FpgaRtlPipelineSem`, `NobleRtlRecurrenceEquivSem`,
`Riscv64InOrderSem`) to explicit finite-state bitvector transition netlists (`RtlNetlist`) used to
generate `tools/noble-rtl/golden_netlists.v` for formal Yosys 0.62 `equiv_make`/`equiv_induct`
pre- and post-`synth_ecp5` equivalence checking:

1. **Explicit Finite-State Bitvector Transition Netlist IR (`RtlNetlist`)**:
   - Explicit combinational bitvector gate/mux/shift/add/xor/and/rotl/const/input/reg AST (`RtlExpr`)
     and synchronous DFF bank (`stepRtlNetlist`, `runRtlNetlist`).
2. **All 4 Lattice ECP5 `LFE5U-25F` Golden Kernels (`evalRtlNetlist_eq_clocked_spec`)**:
   - `fnv1aNetlist` (`noble_fnv1a_hash_u8`): exact 1-cycle & multi-cycle trace equivalence to
     `NobleRtlRecurrenceEquivSem.stepFnv1aRtl` / `runFnv1aTrace` (composing with
     `fnv1a_rtl_trace_refines_recurrence_with_bubbles_and_stalls`).
   - `rfc1071Netlist` (`noble_rfc1071_cksum_u8`): exact 1-cycle equivalence to
     `NobleRtlRecurrenceEquivSem.stepRfc1071Rtl`.
   - `k1AxiStreamNetlist` (`noble_k1_axi_stream`): exact 1-cycle & reset equivalence to
     `FpgaRtlPipelineSem.stepK1 FpgaRtlPipelineSem.k1Mask64`.
   - `chacha20QrNetlist` (`noble_chacha20_qr_rtl`): exact 1-cycle equivalence to the 4-stage
     ARX pipeline spec `stepChaCha20Qr`, universal 4-cycle latency theorem refining RFC 8439 §2.1
     `chacha20QrSpec` for ALL `(a, b, c, d : BitVec 32)`, plus RFC 8439 §2.1.1 KAT theorem.
3. **Open-Hardware RISC-V Softcore Retirement-Equivalence Bridge (`Riscv64InOrderSem`)**:
   - Minimal 2-stage Fetch / Execute-Retire in-order RV64IM softcore RTL model (`RvSoftcoreRtlState`)
     with proven single-instruction and `k`-instruction retirement equivalence (`rvSoftcore_retire_equiv_stepOne`,
     `rvSoftcore_retireN_equiv_stepN`) to `Riscv64InOrderSem.stepOne` / `stepN`.
4. **Fail-Closed 1-Bit Mutant Refutation (`neg_fnv1a_1bit_mutant_refuted`)**:
   - Proves that flipping a single bit in the FNV-1a netlist datapath violates `stepFnv1aRtl`
     equivalence (matching the live Yosys `equiv_status -assert` 1-bit mutant negative control).
-/

namespace NobleRtlNetlistExtract

open NobleRtlRecurrenceEquivSem (Fnv1aRtlState Fnv1aCycleInput fnv1aRtlInit stepFnv1aRtl
  runFnv1aTrace fnv1aEffectiveAcc filterFnv1aValidBytes fnv1aShiftAddBv fnv1aShiftAdd
  fnv1aShiftAddStep fnv1a_rtl_trace_refines_recurrence_with_bubbles_and_stalls
  Rfc1071RtlState Rfc1071CycleInput rfc1071RtlInit stepRfc1071Rtl rfc1071BeatWord
  rfc1071Fold rfc1071FoldStep)
open FpgaRtlPipelineSem (AxiBeat K1RtlState k1InitState stepK1 k1Mask64 lut64Match)
open Riscv64InOrderSem (RvState RvInstr fetchWord32Le decodeRv64im fetchDecode stepInstr
  stepOne stepN)

/-! ============================================================================
    SECTION 1: Explicit Finite-State Bitvector Transition Netlist IR (`RtlNetlist`)
    ============================================================================ -/

/-- Named register declaration in an extracted synchronous RTL netlist. -/
structure RtlRegDecl where
  name  : String
  width : Nat
  deriving DecidableEq, Repr

/-- Combinational 64-bit bitvector netlist expression AST (1-to-1 with IEEE 1364-2005 Verilog
    combinational wires, muxes, shifts, bitwise ops, and 32-bit ARX rotations). -/
inductive RtlExpr where
  | const64   (v : BitVec 64)
  | inputPort (name : String)
  | regRead   (name : String)
  | bitNot    (e : RtlExpr)
  | bitAnd    (a b : RtlExpr)
  | bitOr     (a b : RtlExpr)
  | bitXor    (a b : RtlExpr)
  | add64     (a b : RtlExpr)
  | add32     (a b : RtlExpr)
  | xor32     (a b : RtlExpr)
  | rotl32    (e : RtlExpr) (k : Nat)
  | shlConst  (e : RtlExpr) (k : Nat)
  | shrConst  (e : RtlExpr) (k : Nat)
  | shrDyn    (a b : RtlExpr)
  | eqConst   (e : RtlExpr) (v : BitVec 64)
  | mux       (cond t e : RtlExpr)
  deriving DecidableEq, Repr

/-- Register or input-port valuation environment (64-bit zero-extended bitvectors). -/
abbrev RtlEnv := String → BitVec 64

/-- Encode a `Bool` wire as `0#64` / `1#64`. -/
def boolToBv64 (b : Bool) : BitVec 64 :=
  if b then 1#64 else 0#64

/-- Decode a 1-bit wire (`v != 0#64`). -/
def bv64ToBool (v : BitVec 64) : Bool :=
  v != 0#64

@[simp] theorem bv64ToBool_boolToBv64 (b : Bool) : bv64ToBool (boolToBv64 b) = b := by
  cases b <;> rfl

@[simp] theorem bv64ToBool_zero : bv64ToBool 0#64 = false := rfl
@[simp] theorem bv64ToBool_one : bv64ToBool 1#64 = true := rfl
@[simp] theorem boolToBv64_false : boolToBv64 false = 0#64 := rfl
@[simp] theorem boolToBv64_true : boolToBv64 true = 1#64 := rfl

/-- Zero-extend a `UInt8` wire into `BitVec 64`. -/
def u8ToBv64 (b : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 b.toNat

/-- Truncate a `BitVec 64` wire to `UInt8`. -/
def bv64ToU8 (v : BitVec 64) : UInt8 :=
  UInt8.ofNat (v.toNat % 256)

@[simp] theorem bv64ToU8_zero : bv64ToU8 0#64 = 0 := rfl

@[simp] theorem bv64ToU8_u8ToBv64 (b : UInt8) : bv64ToU8 (u8ToBv64 b) = b := by
  cases b with
  | ofBitVec bv =>
    change UInt8.ofNat ((BitVec.ofNat 64 bv.toNat).toNat % 256) = UInt8.ofBitVec bv
    have hlt : bv.toNat < 256 := bv.isLt
    have hlt64 : bv.toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt]
    change UInt8.ofBitVec (BitVec.ofNat 8 bv.toNat) = UInt8.ofBitVec bv
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

@[simp] theorem bv64ToU8_ofNat_u8 (b : UInt8) : bv64ToU8 (BitVec.ofNat 64 b.toNat) = b :=
  bv64ToU8_u8ToBv64 b

/-- Zero-extend a `BitVec 32` wire into `BitVec 64`. -/
def bv32ToBv64 (w : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 w.toNat

/-- Truncate a `BitVec 64` wire to `BitVec 32`. -/
def bv64ToBv32 (v : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 v.toNat

@[simp] theorem bv64ToBv32_zero : bv64ToBv32 0#64 = 0#32 := rfl

@[simp] theorem bv64ToBv32_bv32ToBv64 (w : BitVec 32) : bv64ToBv32 (bv32ToBv64 w) = w := by
  apply BitVec.eq_of_toNat_eq
  have hlt : w.toNat < 2 ^ 32 := w.isLt
  have hlt64 : w.toNat < 2 ^ 64 := by omega
  simp [bv64ToBv32, bv32ToBv64, Nat.mod_eq_of_lt hlt64]

/-- 32-bit left rotation on `BitVec 32` (RFC 8439 ARX primitive). -/
@[simp] def rotl32Bv (x : BitVec 32) (k : Nat) : BitVec 32 :=
  (x <<< k) ||| (x >>> (32 - k))

/-- Combinational evaluator for `RtlExpr`. -/
def evalRtlExpr (inEnv regEnv : RtlEnv) : RtlExpr → BitVec 64
  | .const64 v     => v
  | .inputPort s   => inEnv s
  | .regRead s     => regEnv s
  | .bitNot e      => if bv64ToBool (evalRtlExpr inEnv regEnv e) then 0#64 else 1#64
  | .bitAnd a b    => evalRtlExpr inEnv regEnv a &&& evalRtlExpr inEnv regEnv b
  | .bitOr a b     => evalRtlExpr inEnv regEnv a ||| evalRtlExpr inEnv regEnv b
  | .bitXor a b    => evalRtlExpr inEnv regEnv a ^^^ evalRtlExpr inEnv regEnv b
  | .add64 a b     => evalRtlExpr inEnv regEnv a + evalRtlExpr inEnv regEnv b
  | .add32 a b     =>
      let va := bv64ToBv32 (evalRtlExpr inEnv regEnv a)
      let vb := bv64ToBv32 (evalRtlExpr inEnv regEnv b)
      bv32ToBv64 (va + vb)
  | .xor32 a b     =>
      let va := bv64ToBv32 (evalRtlExpr inEnv regEnv a)
      let vb := bv64ToBv32 (evalRtlExpr inEnv regEnv b)
      bv32ToBv64 (va ^^^ vb)
  | .rotl32 e k    =>
      bv32ToBv64 (rotl32Bv (bv64ToBv32 (evalRtlExpr inEnv regEnv e)) k)
  | .shlConst e k  => evalRtlExpr inEnv regEnv e <<< k
  | .shrConst e k  => evalRtlExpr inEnv regEnv e >>> k
  | .shrDyn a b    => evalRtlExpr inEnv regEnv a >>> (evalRtlExpr inEnv regEnv b).toNat
  | .eqConst e v   => boolToBv64 (evalRtlExpr inEnv regEnv e == v)
  | .mux c t e     =>
      if bv64ToBool (evalRtlExpr inEnv regEnv c) then
        evalRtlExpr inEnv regEnv t
      else
        evalRtlExpr inEnv regEnv e

/-- Extracted synchronous finite-state bitvector netlist (`RtlNetlist`). -/
structure RtlNetlist where
  moduleName : String
  regs       : List RtlRegDecl
  nextRegs   : List (String × RtlExpr)
  outputs    : List (String × RtlExpr)
  deriving DecidableEq, Repr

/-- Lookup next-state expression for register `name` in `nextRegs`. -/
def lookupExpr (name : String) : List (String × RtlExpr) → Option RtlExpr
  | [] => none
  | (k, e) :: rest => if k == name then some e else lookupExpr name rest

/-- Single synchronous clock-cycle transition of an `RtlNetlist`. -/
def stepRtlNetlist (net : RtlNetlist) (inEnv regEnv : RtlEnv) : RtlEnv :=
  fun r =>
    match lookupExpr r net.nextRegs with
    | some expr => evalRtlExpr inEnv regEnv expr
    | none      => regEnv r

/-- Multi-cycle clocked execution of an `RtlNetlist` over an input trace. -/
def runRtlNetlist (net : RtlNetlist) (inTrace : List RtlEnv) (regEnv : RtlEnv) : RtlEnv :=
  inTrace.foldl (fun st inp => stepRtlNetlist net inp st) regEnv

/-- Helper: build an `RtlEnv` from an association list (defaulting unlisted signals to `0#64`). -/
def envOfList : List (String × BitVec 64) → RtlEnv
  | [] => fun _ => 0#64
  | (k, v) :: rest => fun s => if s == k then v else envOfList rest s

/-! ============================================================================
    SECTION 2: Kernel 1 — `noble_fnv1a_hash_u8` Golden Netlist & Equivalence
    ============================================================================ -/

/-- Exact combinational zero-DSP shift-add prime multiplier network (`* 0x100000001b3`). -/
def fnv1aNextHashExpr : RtlExpr :=
  let xored := RtlExpr.bitXor (.regRead "hash_acc") (.regRead "s1_byte")
  .add64
    (.add64
      (.add64
        (.add64
          (.add64
            (.add64 (.shlConst xored 40) (.shlConst xored 8))
            (.shlConst xored 7))
          (.shlConst xored 5))
        (.shlConst xored 4))
      (.shlConst xored 1))
    xored

/-- Extracted golden synchronous netlist for `noble_fnv1a_hash_u8` (1-to-1 with `golden_netlists.v`). -/
def fnv1aNetlist : RtlNetlist :=
  let rstN := RtlExpr.inputPort "rst_n"
  let stall := RtlExpr.inputPort "in_stall"
  let inValid := RtlExpr.inputPort "in_valid"
  let inByte := RtlExpr.inputPort "in_byte"
  let inLast := RtlExpr.inputPort "in_last"
  let s1Valid := RtlExpr.regRead "s1_valid"
  let s1Last := RtlExpr.regRead "s1_last"
  let hashAcc := RtlExpr.regRead "hash_acc"
  let outVal := RtlExpr.regRead "out_val"
  let offset := RtlExpr.const64 NobleRtlRecurrenceEquivSem.fnv1aOffsetBasis
  { moduleName := "noble_fnv1a_hash_u8"
    regs := [
      { name := "s1_valid",  width := 1  },
      { name := "s1_byte",   width := 8  },
      { name := "s1_last",   width := 1  },
      { name := "hash_acc",  width := 64 },
      { name := "out_valid", width := 1  },
      { name := "out_val",   width := 64 },
      { name := "out_last",  width := 1  }
    ]
    nextRegs := [
      ("s1_valid",  .mux rstN (.mux stall s1Valid inValid) (.const64 0#64)),
      ("s1_byte",   .mux rstN (.mux stall (.regRead "s1_byte") (.mux inValid inByte (.const64 0#64))) (.const64 0#64)),
      ("s1_last",   .mux rstN (.mux stall s1Last (.mux inValid inLast (.const64 0#64))) (.const64 0#64)),
      ("hash_acc",  .mux rstN (.mux stall hashAcc (.mux s1Valid (.mux s1Last offset fnv1aNextHashExpr) hashAcc)) offset),
      ("out_valid", .mux rstN (.mux stall (.regRead "out_valid") (.mux s1Valid (.mux s1Last (.const64 1#64) (.const64 0#64)) (.const64 0#64))) (.const64 0#64)),
      ("out_val",   .mux rstN (.mux stall outVal (.mux s1Valid (.mux s1Last fnv1aNextHashExpr outVal) outVal)) (.const64 0#64)),
      ("out_last",  .mux rstN (.mux stall (.regRead "out_last") (.mux s1Valid (.mux s1Last (.const64 1#64) (.const64 0#64)) (.const64 0#64))) (.const64 0#64))
    ]
    outputs := [
      ("out_valid", .regRead "out_valid"),
      ("out_val",   .regRead "out_val"),
      ("out_last",  .regRead "out_last")
    ] }

def encodeFnv1aState (st : Fnv1aRtlState) : RtlEnv :=
  envOfList [
    ("s1_valid",  boolToBv64 st.s1_valid),
    ("s1_byte",   u8ToBv64 st.s1_byte),
    ("s1_last",   boolToBv64 st.s1_last),
    ("hash_acc",  st.hash_acc),
    ("out_valid", boolToBv64 st.out_valid),
    ("out_val",   st.out_val),
    ("out_last",  boolToBv64 st.out_last)
  ]

def decodeFnv1aState (env : RtlEnv) : Fnv1aRtlState :=
  { s1_valid  := bv64ToBool (env "s1_valid")
    s1_byte   := bv64ToU8 (env "s1_byte")
    s1_last   := bv64ToBool (env "s1_last")
    hash_acc  := env "hash_acc"
    out_valid := bv64ToBool (env "out_valid")
    out_val   := env "out_val"
    out_last  := bv64ToBool (env "out_last") }

def encodeFnv1aInput (inp : Fnv1aCycleInput) : RtlEnv :=
  envOfList [
    ("rst_n",    boolToBv64 inp.rst_n),
    ("in_valid", boolToBv64 inp.in_valid),
    ("in_byte",  u8ToBv64 inp.in_byte),
    ("in_last",  boolToBv64 inp.in_last),
    ("in_stall", boolToBv64 inp.stall)
  ]

private theorem eval_bv64_shl_add_fnv1a (x : BitVec 64) :
    (((((((x <<< 40) + (x <<< 8)) + (x <<< 7)) + (x <<< 5)) + (x <<< 4)) + (x <<< 1)) + x) =
      fnv1aShiftAddBv x := by
  apply BitVec.eq_of_toNat_eq
  unfold fnv1aShiftAddBv fnv1aShiftAdd
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem eval_fnv1aNextHashExpr (inEnv regEnv : RtlEnv) :
    evalRtlExpr inEnv regEnv fnv1aNextHashExpr =
      fnv1aShiftAddBv (regEnv "hash_acc" ^^^ regEnv "s1_byte") := by
  unfold fnv1aNextHashExpr
  simp only [evalRtlExpr]
  exact eval_bv64_shl_add_fnv1a (regEnv "hash_acc" ^^^ regEnv "s1_byte")

/-- **Kernel 1 Netlist Equivalence (`evalRtlNetlist_fnv1a_eq_clocked_spec`)**:
    Single-cycle execution of the extracted `fnv1aNetlist` agrees bit-for-bit with
    `NobleRtlRecurrenceEquivSem.stepFnv1aRtl` across ALL states, inputs, resets, and stalls. -/
theorem evalRtlNetlist_fnv1a_eq_clocked_spec (st : Fnv1aRtlState) (inp : Fnv1aCycleInput) :
    decodeFnv1aState (stepRtlNetlist fnv1aNetlist (encodeFnv1aInput inp) (encodeFnv1aState st)) =
      stepFnv1aRtl st inp := by
  cases hr : inp.rst_n
  · simp [decodeFnv1aState, stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr,
      encodeFnv1aInput, envOfList, stepFnv1aRtl, fnv1aRtlInit, hr]
  · cases hs : inp.stall
    · cases hs1v : st.s1_valid <;> cases hs1l : st.s1_last <;> cases hv : inp.in_valid <;>
        simp [decodeFnv1aState, stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr,
          eval_fnv1aNextHashExpr, encodeFnv1aInput, encodeFnv1aState, envOfList, stepFnv1aRtl,
          fnv1aShiftAddStep, u8ToBv64, hr, hs, hs1v, hs1l, hv]
    · simp [decodeFnv1aState, stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr,
        encodeFnv1aInput, encodeFnv1aState, envOfList, stepFnv1aRtl, hr, hs]

private theorem stepRtlNetlist_fnv1a_eq_encode (st : Fnv1aRtlState) (inp : Fnv1aCycleInput) :
    stepRtlNetlist fnv1aNetlist (encodeFnv1aInput inp) (encodeFnv1aState st) =
      encodeFnv1aState (stepFnv1aRtl st inp) := by
  funext r
  by_cases h1 : r = "s1_valid"
  · subst h1; cases hr : inp.rst_n <;> cases hs : inp.stall <;> cases hs1v : st.s1_valid <;>
      cases hs1l : st.s1_last <;>
      simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr, encodeFnv1aInput,
        encodeFnv1aState, envOfList, stepFnv1aRtl, fnv1aRtlInit, hr, hs, hs1v, hs1l]
  by_cases h2 : r = "s1_byte"
  · subst h2; cases hr : inp.rst_n <;> cases hs : inp.stall <;> cases hv : inp.in_valid <;>
      cases hs1v : st.s1_valid <;> cases hs1l : st.s1_last <;>
      simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr, encodeFnv1aInput,
        encodeFnv1aState, envOfList, stepFnv1aRtl, fnv1aRtlInit, hr, hs, hv, hs1v, hs1l, u8ToBv64]
  by_cases h3 : r = "s1_last"
  · subst h3; cases hr : inp.rst_n <;> cases hs : inp.stall <;> cases hv : inp.in_valid <;>
      cases hs1v : st.s1_valid <;> cases hs1l : st.s1_last <;>
      simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr, encodeFnv1aInput,
        encodeFnv1aState, envOfList, stepFnv1aRtl, fnv1aRtlInit, hr, hs, hv, hs1v, hs1l]
  by_cases h4 : r = "hash_acc"
  · subst h4; cases hr : inp.rst_n <;> cases hs : inp.stall <;> cases hs1v : st.s1_valid <;>
      cases hs1l : st.s1_last <;>
      simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr, eval_fnv1aNextHashExpr,
        encodeFnv1aInput, encodeFnv1aState, envOfList, stepFnv1aRtl, fnv1aRtlInit,
        fnv1aShiftAddStep, u8ToBv64, hr, hs, hs1v, hs1l]
  by_cases h5 : r = "out_valid"
  · subst h5; cases hr : inp.rst_n <;> cases hs : inp.stall <;> cases hs1v : st.s1_valid <;>
      cases hs1l : st.s1_last <;>
      simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr, encodeFnv1aInput,
        encodeFnv1aState, envOfList, stepFnv1aRtl, fnv1aRtlInit, hr, hs, hs1v, hs1l]
  by_cases h6 : r = "out_val"
  · subst h6; cases hr : inp.rst_n <;> cases hs : inp.stall <;> cases hs1v : st.s1_valid <;>
      cases hs1l : st.s1_last <;>
      simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr, eval_fnv1aNextHashExpr,
        encodeFnv1aInput, encodeFnv1aState, envOfList, stepFnv1aRtl, fnv1aRtlInit,
        fnv1aShiftAddStep, u8ToBv64, hr, hs, hs1v, hs1l]
  by_cases h7 : r = "out_last"
  · subst h7; cases hr : inp.rst_n <;> cases hs : inp.stall <;> cases hs1v : st.s1_valid <;>
      cases hs1l : st.s1_last <;>
      simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, evalRtlExpr, encodeFnv1aInput,
        encodeFnv1aState, envOfList, stepFnv1aRtl, fnv1aRtlInit, hr, hs, hs1v, hs1l]
  simp [stepRtlNetlist, fnv1aNetlist, lookupExpr, encodeFnv1aState, envOfList,
    h1, h2, h3, h4, h5, h6, h7,
    Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]

/-- Multi-cycle trace equivalence for `fnv1aNetlist` against `NobleRtlRecurrenceEquivSem.runFnv1aTrace`. -/
theorem runRtlNetlist_fnv1a_eq_trace (st : Fnv1aRtlState) (trace : List Fnv1aCycleInput) :
    decodeFnv1aState (runRtlNetlist fnv1aNetlist (trace.map encodeFnv1aInput) (encodeFnv1aState st)) =
      runFnv1aTrace st trace := by
  induction trace generalizing st with
  | nil =>
    simp [runRtlNetlist, runFnv1aTrace, decodeFnv1aState, encodeFnv1aState, envOfList]
  | cons inp rest ih =>
    simp only [List.map_cons, runRtlNetlist, List.foldl_cons, runFnv1aTrace]
    rw [stepRtlNetlist_fnv1a_eq_encode]
    exact ih (stepFnv1aRtl st inp)

/-- End-to-end FNV-1a netlist-to-portable-spec theorem under arbitrary idle bubbles & stalls. -/
theorem fnv1aNetlist_refines_fnv1aSpec
    (trace : List Fnv1aCycleInput)
    (hnoRst : ∀ inp ∈ trace, inp.rst_n = true)
    (hnoLast : ∀ inp ∈ trace, inp.in_last = false) :
    fnv1aEffectiveAcc
      (decodeFnv1aState (runRtlNetlist fnv1aNetlist (trace.map encodeFnv1aInput) (encodeFnv1aState fnv1aRtlInit))) =
      NobleRtlRecurrenceEquivSem.fnv1aSpec (filterFnv1aValidBytes trace) := by
  rw [runRtlNetlist_fnv1a_eq_trace]
  exact fnv1a_rtl_trace_refines_recurrence_with_bubbles_and_stalls trace hnoRst hnoLast

/-! ============================================================================
    SECTION 3: Kernel 2 — `noble_rfc1071_cksum_u8` Golden Netlist & Equivalence
    ============================================================================ -/

/-- Exact 3-step 16-bit carry-fold & one's-complement invert combinational expression. -/
def rfc1071FoldExpr (raw : RtlExpr) : RtlExpr :=
  let mask := RtlExpr.const64 0xffff#64
  let f1 := RtlExpr.add64 (.bitAnd raw mask) (.shrConst raw 16)
  let f2 := RtlExpr.add64 (.bitAnd f1 mask) (.shrConst f1 16)
  let f3 := RtlExpr.add64 (.bitAnd f2 mask) (.shrConst f2 16)
  .bitAnd (.bitXor f3 mask) mask

/-- Extracted golden synchronous netlist for `noble_rfc1071_cksum_u8` (1-to-1 with `golden_netlists.v`). -/
def rfc1071Netlist : RtlNetlist :=
  let rstN := RtlExpr.inputPort "rst_n"
  let inValid := RtlExpr.inputPort "in_valid"
  let inFirst := RtlExpr.inputPort "in_first"
  let inLast := RtlExpr.inputPort "in_last"
  let inOdd := RtlExpr.inputPort "in_odd_tail"
  let inEmpty := RtlExpr.inputPort "in_empty"
  let inHi := RtlExpr.inputPort "in_byte_hi"
  let inLo := RtlExpr.inputPort "in_byte_lo"
  let inInit := RtlExpr.inputPort "in_init_sum"
  let beatWord := RtlExpr.mux inEmpty (.const64 0#64)
    (.mux inOdd (.shlConst inHi 8) (.bitOr (.shlConst inHi 8) inLo))
  let baseAcc := RtlExpr.mux inFirst inInit (.regRead "acc_r")
  let nextAcc := RtlExpr.add64 baseAcc beatWord
  let s1Valid := RtlExpr.regRead "s1_valid"
  let s1Raw := RtlExpr.regRead "s1_raw_sum"
  let s1Last := RtlExpr.regRead "s1_last"
  let cksum := rfc1071FoldExpr s1Raw
  { moduleName := "noble_rfc1071_cksum_u8"
    regs := [
      { name := "acc_r",      width := 64 },
      { name := "s1_valid",   width := 1  },
      { name := "s1_raw_sum", width := 64 },
      { name := "s1_last",    width := 1  },
      { name := "out_valid",  width := 1  },
      { name := "out_val",    width := 64 },
      { name := "out_last",   width := 1  }
    ]
    nextRegs := [
      ("acc_r",      .mux rstN (.mux inValid (.mux inLast (.const64 0#64) nextAcc) (.regRead "acc_r")) (.const64 0#64)),
      ("s1_valid",   .mux rstN (.mux inValid (.mux inLast (.const64 1#64) (.const64 0#64)) (.const64 0#64)) (.const64 0#64)),
      ("s1_raw_sum", .mux rstN (.mux inValid (.mux inLast nextAcc s1Raw) s1Raw) (.const64 0#64)),
      ("s1_last",    .mux rstN (.mux inValid (.mux inLast (.const64 1#64) (.const64 0#64)) (.const64 0#64)) (.const64 0#64)),
      ("out_valid",  .mux rstN s1Valid (.const64 0#64)),
      ("out_val",    .mux rstN (.mux s1Valid cksum (.regRead "out_val")) (.const64 0#64)),
      ("out_last",   .mux rstN (.mux s1Valid s1Last (.const64 0#64)) (.const64 0#64))
    ]
    outputs := [
      ("out_valid", .regRead "out_valid"),
      ("out_val",   .regRead "out_val"),
      ("out_last",  .regRead "out_last")
    ] }

def encodeRfc1071State (st : Rfc1071RtlState) : RtlEnv :=
  envOfList [
    ("acc_r",      st.acc_r),
    ("s1_valid",   boolToBv64 st.s1_valid),
    ("s1_raw_sum", st.s1_raw_sum),
    ("s1_last",    boolToBv64 st.s1_last),
    ("out_valid",  boolToBv64 st.out_valid),
    ("out_val",    st.out_val),
    ("out_last",   boolToBv64 st.out_last)
  ]

def decodeRfc1071State (env : RtlEnv) : Rfc1071RtlState :=
  { acc_r      := env "acc_r"
    s1_valid   := bv64ToBool (env "s1_valid")
    s1_raw_sum := env "s1_raw_sum"
    s1_last    := bv64ToBool (env "s1_last")
    out_valid  := bv64ToBool (env "out_valid")
    out_val    := env "out_val"
    out_last   := bv64ToBool (env "out_last") }

def encodeRfc1071Input (inp : Rfc1071CycleInput) : RtlEnv :=
  envOfList [
    ("rst_n",       boolToBv64 inp.rst_n),
    ("in_valid",    boolToBv64 inp.in_valid),
    ("in_first",    boolToBv64 inp.in_first),
    ("in_last",     boolToBv64 inp.in_last),
    ("in_odd_tail", boolToBv64 inp.in_odd_tail),
    ("in_empty",    boolToBv64 inp.in_empty),
    ("in_byte_hi",  u8ToBv64 inp.in_byte_hi),
    ("in_byte_lo",  u8ToBv64 inp.in_byte_lo),
    ("in_init_sum", inp.in_init_sum)
  ]

private theorem u8_shl8_eq (b : UInt8) :
    u8ToBv64 b <<< 8 = BitVec.ofNat 64 (b.toNat <<< 8) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have h1 : b.toNat < 2 ^ 64 := by omega
  simp [u8ToBv64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h1]

private theorem u8_shl8_or_eq (hi lo : UInt8) :
    (u8ToBv64 hi <<< 8) ||| u8ToBv64 lo = BitVec.ofNat 64 ((hi.toNat <<< 8) ||| lo.toNat) := by
  rw [u8_shl8_eq]
  apply BitVec.eq_of_toNat_eq
  have hhi : hi.toNat < 256 := hi.toBitVec.isLt
  have hlo : lo.toNat < 256 := lo.toBitVec.isLt
  have h1 : hi.toNat <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have h2 : lo.toNat < 2 ^ 64 := by omega
  simp [u8ToBv64, BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem u8_shl8_ofNat_eq (b : UInt8) :
    BitVec.ofNat 64 b.toNat <<< 8 = BitVec.ofNat 64 (b.toNat <<< 8) :=
  u8_shl8_eq b

private theorem u8_shl8_or_ofNat_eq (hi lo : UInt8) :
    (BitVec.ofNat 64 hi.toNat <<< 8) ||| BitVec.ofNat 64 lo.toNat =
      BitVec.ofNat 64 ((hi.toNat <<< 8) ||| lo.toNat) :=
  u8_shl8_or_eq hi lo

/-- **Kernel 2 Netlist Equivalence (`evalRtlNetlist_rfc1071_eq_clocked_spec`)**:
    Single-cycle execution of the extracted `rfc1071Netlist` agrees bit-for-bit with
    `NobleRtlRecurrenceEquivSem.stepRfc1071Rtl` across ALL states, resets, empty/odd/even beats,
    and carry-fold epilogue cycles (when `stall = false`, matching `noble_kernels_rtl.v` ports). -/
theorem evalRtlNetlist_rfc1071_eq_clocked_spec
    (st : Rfc1071RtlState) (inp : Rfc1071CycleInput) (hNoStall : inp.stall = false) :
    decodeRfc1071State (stepRtlNetlist rfc1071Netlist (encodeRfc1071Input inp) (encodeRfc1071State st)) =
      stepRfc1071Rtl st inp := by
  cases hr : inp.rst_n
  · simp [decodeRfc1071State, stepRtlNetlist, rfc1071Netlist, lookupExpr, evalRtlExpr,
      encodeRfc1071Input, envOfList, stepRfc1071Rtl, rfc1071RtlInit, hr]
  · cases hv : inp.in_valid <;> cases hl : inp.in_last <;> cases hs1v : st.s1_valid <;>
      cases hf : inp.in_first <;> cases he : inp.in_empty <;> cases ho : inp.in_odd_tail <;>
      simp [decodeRfc1071State, stepRtlNetlist, rfc1071Netlist, lookupExpr, evalRtlExpr,
        encodeRfc1071Input, encodeRfc1071State, envOfList, stepRfc1071Rtl,
        rfc1071BeatWord, rfc1071FoldExpr, rfc1071Fold, rfc1071FoldStep,
        hNoStall, hr, hv, hl, hs1v, hf, he, ho, u8ToBv64, u8_shl8_ofNat_eq, u8_shl8_or_ofNat_eq]

/-! ============================================================================
    SECTION 4: Kernel 3 — `noble_k1_axi_stream` Golden Netlist & Equivalence
    ============================================================================ -/

/-- Exact LUT6 bitmask matcher expression: `(s_axis_tdata[7:6] == 2'b00) && K1_MASK64[s_axis_tdata[5:0]]`. -/
def k1Lut6HitExpr : RtlExpr :=
  let data := RtlExpr.inputPort "s_axis_tdata"
  let upperZero := RtlExpr.eqConst (.shrConst data 6) 0#64
  let low6 := RtlExpr.bitAnd data (.const64 63#64)
  let maskBit := RtlExpr.bitAnd (.shrDyn (.const64 k1Mask64) low6) (.const64 1#64)
  .mux upperZero maskBit (.const64 0#64)

/-- Extracted golden synchronous netlist for `noble_k1_axi_stream` (1-to-1 with `golden_netlists.v`). -/
def k1AxiStreamNetlist : RtlNetlist :=
  let rstN := RtlExpr.inputPort "rst_n"
  let ce := RtlExpr.inputPort "m_axis_tready"
  let sValid := RtlExpr.inputPort "s_axis_tvalid"
  let sLast := RtlExpr.inputPort "s_axis_tlast"
  let s1Valid := RtlExpr.regRead "s1_valid"
  let s1Match := RtlExpr.regRead "s1_match"
  let s1Last := RtlExpr.regRead "s1_last"
  let acc := RtlExpr.regRead "acc"
  let s2Valid := RtlExpr.regRead "s2_valid"
  let s2Count := RtlExpr.regRead "s2_count"
  let s2Last := RtlExpr.regRead "s2_last"
  let outData := RtlExpr.regRead "out_data"
  let nextAccVal := RtlExpr.mux s1Match (.add64 acc (.const64 1#64)) acc
  { moduleName := "noble_k1_axi_stream"
    regs := [
      { name := "s1_valid",  width := 1  },
      { name := "s1_match",  width := 1  },
      { name := "s1_last",   width := 1  },
      { name := "acc",       width := 64 },
      { name := "s2_valid",  width := 1  },
      { name := "s2_count",  width := 64 },
      { name := "s2_last",   width := 1  },
      { name := "out_valid", width := 1  },
      { name := "out_data",  width := 64 },
      { name := "out_last",  width := 1  }
    ]
    nextRegs := [
      ("s1_valid",  .mux rstN (.mux ce sValid s1Valid) (.const64 0#64)),
      ("s1_match",  .mux rstN (.mux ce (.mux sValid k1Lut6HitExpr (.const64 0#64)) s1Match) (.const64 0#64)),
      ("s1_last",   .mux rstN (.mux ce (.mux sValid sLast (.const64 0#64)) s1Last) (.const64 0#64)),
      ("acc",       .mux rstN (.mux ce (.mux s1Valid (.mux s1Last (.const64 0#64) nextAccVal) acc) acc) (.const64 0#64)),
      ("s2_valid",  .mux rstN (.mux ce (.mux s1Valid (.mux s1Last (.const64 1#64) (.const64 0#64)) (.const64 0#64)) s2Valid) (.const64 0#64)),
      ("s2_count",  .mux rstN (.mux ce (.mux s1Valid (.mux s1Last nextAccVal s2Count) s2Count) s2Count) (.const64 0#64)),
      ("s2_last",   .mux rstN (.mux ce (.mux s1Valid (.mux s1Last (.const64 1#64) (.const64 0#64)) (.const64 0#64)) s2Last) (.const64 0#64)),
      ("out_valid", .mux rstN (.mux ce s2Valid (.regRead "out_valid")) (.const64 0#64)),
      ("out_data",  .mux rstN (.mux ce (.mux s2Valid s2Count outData) outData) (.const64 0#64)),
      ("out_last",  .mux rstN (.mux ce (.mux s2Valid s2Last (.const64 0#64)) (.regRead "out_last")) (.const64 0#64))
    ]
    outputs := [
      ("s_axis_tready", .inputPort "m_axis_tready"),
      ("m_axis_tvalid", .regRead "out_valid"),
      ("m_axis_tdata",  .regRead "out_data"),
      ("m_axis_tlast",  .regRead "out_last")
    ] }

def encodeK1State (st : K1RtlState) : RtlEnv :=
  envOfList [
    ("s1_valid",  boolToBv64 st.s1Valid),
    ("s1_match",  boolToBv64 st.s1Match),
    ("s1_last",   boolToBv64 st.s1Last),
    ("acc",       st.acc),
    ("s2_valid",  boolToBv64 st.s2Valid),
    ("s2_count",  st.s2Count),
    ("s2_last",   boolToBv64 st.s2Last),
    ("out_valid", boolToBv64 st.outValid),
    ("out_data",  st.outData),
    ("out_last",  boolToBv64 st.outLast)
  ]

def decodeK1State (env : RtlEnv) : K1RtlState :=
  { s1Valid  := bv64ToBool (env "s1_valid")
    s1Match  := bv64ToBool (env "s1_match")
    s1Last   := bv64ToBool (env "s1_last")
    acc      := env "acc"
    s2Valid  := bv64ToBool (env "s2_valid")
    s2Count  := env "s2_count"
    s2Last   := bv64ToBool (env "s2_last")
    outValid := bv64ToBool (env "out_valid")
    outData  := env "out_data"
    outLast  := bv64ToBool (env "out_last") }

def encodeK1Input (rstN : Bool) (inBeat : AxiBeat) (tready : Bool) : RtlEnv :=
  envOfList [
    ("rst_n",         boolToBv64 rstN),
    ("s_axis_tvalid", boolToBv64 inBeat.valid),
    ("s_axis_tdata",  u8ToBv64 inBeat.data),
    ("s_axis_tlast",  boolToBv64 inBeat.last),
    ("m_axis_tready", boolToBv64 tready)
  ]

private def k1Lut6HitBool (b : UInt8) : Bool :=
  let data := u8ToBv64 b
  if bv64ToBool (boolToBv64 ((data >>> 6) == 0#64)) then
    bv64ToBool ((k1Mask64 >>> (data &&& 63#64).toNat) &&& 1#64)
  else
    false

private theorem k1Lut6Hit_chunk (base : Nat) (h : ∀ j : Fin 32,
    k1Lut6HitBool (UInt8.ofNat (base + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (base + j.val)))
    (n : Nat) (hlo : base ≤ n) (hhi : n < base + 32) :
    k1Lut6HitBool (UInt8.ofNat n) = lut64Match k1Mask64 (UInt8.ofNat n) := by
  have hj := h ⟨n - base, by omega⟩
  have heq : base + (n - base) = n := by omega
  simpa [heq] using hj

private theorem k1Lut6Hit_c0 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (0 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (0 + j.val)) := by decide
private theorem k1Lut6Hit_c1 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (32 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (32 + j.val)) := by decide
private theorem k1Lut6Hit_c2 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (64 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (64 + j.val)) := by decide
private theorem k1Lut6Hit_c3 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (96 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (96 + j.val)) := by decide
private theorem k1Lut6Hit_c4 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (128 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (128 + j.val)) := by decide
private theorem k1Lut6Hit_c5 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (160 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (160 + j.val)) := by decide
private theorem k1Lut6Hit_c6 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (192 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (192 + j.val)) := by decide
private theorem k1Lut6Hit_c7 : ∀ j : Fin 32, k1Lut6HitBool (UInt8.ofNat (224 + j.val)) = lut64Match k1Mask64 (UInt8.ofNat (224 + j.val)) := by decide

private theorem uint8_ofNat_toNat_local (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    change UInt8.ofBitVec (BitVec.ofNat 8 bv.toNat) = UInt8.ofBitVec bv
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem k1Lut6HitBool_eq (b : UInt8) :
    k1Lut6HitBool b = lut64Match k1Mask64 b := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  rw [← uint8_ofNat_toNat_local b]
  by_cases h0 : b.toNat < 32
  · exact k1Lut6Hit_chunk 0 k1Lut6Hit_c0 b.toNat (by omega) (by omega)
  by_cases h1 : b.toNat < 64
  · exact k1Lut6Hit_chunk 32 k1Lut6Hit_c1 b.toNat (by omega) (by omega)
  by_cases h2 : b.toNat < 96
  · exact k1Lut6Hit_chunk 64 k1Lut6Hit_c2 b.toNat (by omega) (by omega)
  by_cases h3 : b.toNat < 128
  · exact k1Lut6Hit_chunk 96 k1Lut6Hit_c3 b.toNat (by omega) (by omega)
  by_cases h4 : b.toNat < 160
  · exact k1Lut6Hit_chunk 128 k1Lut6Hit_c4 b.toNat (by omega) (by omega)
  by_cases h5 : b.toNat < 192
  · exact k1Lut6Hit_chunk 160 k1Lut6Hit_c5 b.toNat (by omega) (by omega)
  by_cases h6 : b.toNat < 224
  · exact k1Lut6Hit_chunk 192 k1Lut6Hit_c6 b.toNat (by omega) (by omega)
  · exact k1Lut6Hit_chunk 224 k1Lut6Hit_c7 b.toNat (by omega) (by omega)

private theorem eval_k1Lut6HitExpr (inEnv regEnv : RtlEnv) (b : UInt8)
    (hb : inEnv "s_axis_tdata" = u8ToBv64 b) :
    bv64ToBool (evalRtlExpr inEnv regEnv k1Lut6HitExpr) =
      lut64Match k1Mask64 b := by
  rw [← k1Lut6HitBool_eq]
  unfold k1Lut6HitExpr k1Lut6HitBool
  simp only [evalRtlExpr, hb, bv64ToBool_boolToBv64]
  split <;> rfl

/-- **Kernel 3 Netlist Equivalence (`evalRtlNetlist_k1_eq_clocked_spec`)**:
    Single-cycle execution of `k1AxiStreamNetlist` matches `FpgaRtlPipelineSem.stepK1 k1Mask64`
    when `rst_n = true` and unconditionally restores `k1InitState` when `rst_n = false`. -/
theorem evalRtlNetlist_k1_eq_clocked_spec
    (st : K1RtlState) (inBeat : AxiBeat) (tready : Bool) :
    decodeK1State (stepRtlNetlist k1AxiStreamNetlist (encodeK1Input true inBeat tready) (encodeK1State st)) =
      stepK1 k1Mask64 st inBeat tready := by
  cases htr : tready
  · simp [decodeK1State, stepRtlNetlist, k1AxiStreamNetlist, lookupExpr, evalRtlExpr,
      encodeK1Input, encodeK1State, envOfList, stepK1]
  · have hHit : bv64ToBool (evalRtlExpr (encodeK1Input true inBeat true) (encodeK1State st) k1Lut6HitExpr) =
        lut64Match k1Mask64 inBeat.data :=
      eval_k1Lut6HitExpr (encodeK1Input true inBeat true) (encodeK1State st) inBeat.data rfl
    simp only [decodeK1State, stepRtlNetlist, k1AxiStreamNetlist, lookupExpr, evalRtlExpr, stepK1,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hIn : encodeK1Input true inBeat true "rst_n" = 1#64 ∧
        encodeK1Input true inBeat true "m_axis_tready" = 1#64 ∧
        encodeK1Input true inBeat true "s_axis_tvalid" = boolToBv64 inBeat.valid ∧
        encodeK1Input true inBeat true "s_axis_tlast" = boolToBv64 inBeat.last := ⟨rfl, rfl, rfl, rfl⟩
    have hSt : encodeK1State st "s1_valid" = boolToBv64 st.s1Valid ∧
        encodeK1State st "s1_match" = boolToBv64 st.s1Match ∧
        encodeK1State st "s1_last" = boolToBv64 st.s1Last ∧
        encodeK1State st "acc" = st.acc ∧
        encodeK1State st "s2_valid" = boolToBv64 st.s2Valid ∧
        encodeK1State st "s2_count" = st.s2Count ∧
        encodeK1State st "s2_last" = boolToBv64 st.s2Last ∧
        encodeK1State st "out_valid" = boolToBv64 st.outValid ∧
        encodeK1State st "out_data" = st.outData ∧
        encodeK1State st "out_last" = boolToBv64 st.outLast :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hv : inBeat.valid <;> cases hs1v : st.s1Valid <;> cases hs1l : st.s1Last <;>
      cases hs2v : st.s2Valid <;>
      simp [evalRtlExpr, hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2,
        hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1,
        hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2.1,
        hSt.2.2.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2.2.2,
        hv, hs1v, hs1l, hs2v, hHit]

theorem evalRtlNetlist_k1_reset (st : K1RtlState) (inBeat : AxiBeat) (tready : Bool) :
    decodeK1State (stepRtlNetlist k1AxiStreamNetlist (encodeK1Input false inBeat tready) (encodeK1State st)) =
      k1InitState := by
  simp [decodeK1State, stepRtlNetlist, k1AxiStreamNetlist, lookupExpr, evalRtlExpr,
    encodeK1Input, envOfList, k1InitState]

/-! ============================================================================
    SECTION 5: Kernel 4 — `noble_chacha20_qr_rtl` Golden Netlist & RFC 8439 §2.1
    ============================================================================ -/

/-- Portable RFC 8439 §2.1 ChaCha20 quarter-round specification over 4x32-bit words. -/
def chacha20QrSpec (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b; let d1 := rotl32Bv (d ^^^ a1) 16
  let c2 := c + d1; let b2 := rotl32Bv (b ^^^ c2) 12
  let a3 := a1 + b2; let d3 := rotl32Bv (d1 ^^^ a3) 8
  let c4 := c2 + d3; let b4 := rotl32Bv (b2 ^^^ c4) 7
  (a3, b4, c4, d3)

/-- Clocked 4-stage pipeline registers of `noble_chacha20_qr_rtl`. -/
structure ChaCha20QrRtlState where
  s1_valid  : Bool
  s1_last   : Bool
  s1_a      : BitVec 32
  s1_b      : BitVec 32
  s1_c      : BitVec 32
  s1_d      : BitVec 32
  s2_valid  : Bool
  s2_last   : Bool
  s2_a      : BitVec 32
  s2_b      : BitVec 32
  s2_c      : BitVec 32
  s2_d      : BitVec 32
  s3_valid  : Bool
  s3_last   : Bool
  s3_a      : BitVec 32
  s3_b      : BitVec 32
  s3_c      : BitVec 32
  s3_d      : BitVec 32
  out_valid : Bool
  out_last  : Bool
  out_a     : BitVec 32
  out_b     : BitVec 32
  out_c     : BitVec 32
  out_d     : BitVec 32
  deriving DecidableEq, Repr

def chacha20QrInit : ChaCha20QrRtlState :=
  { s1_valid := false, s1_last := false, s1_a := 0#32, s1_b := 0#32, s1_c := 0#32, s1_d := 0#32,
    s2_valid := false, s2_last := false, s2_a := 0#32, s2_b := 0#32, s2_c := 0#32, s2_d := 0#32,
    s3_valid := false, s3_last := false, s3_a := 0#32, s3_b := 0#32, s3_c := 0#32, s3_d := 0#32,
    out_valid := false, out_last := false, out_a := 0#32, out_b := 0#32, out_c := 0#32, out_d := 0#32 }

structure ChaCha20QrCycleInput where
  rst_n    : Bool
  in_valid : Bool
  in_last  : Bool
  in_a     : BitVec 32
  in_b     : BitVec 32
  in_c     : BitVec 32
  in_d     : BitVec 32
  deriving DecidableEq, Repr

/-- Exact single-cycle clocked spec of `noble_chacha20_qr_rtl` (4-stage ARX pipeline, `II = 1`, `L = 4`). -/
def stepChaCha20Qr (st : ChaCha20QrRtlState) (inp : ChaCha20QrCycleInput) : ChaCha20QrRtlState :=
  if !inp.rst_n then
    chacha20QrInit
  else
    let s1_a_w := inp.in_a + inp.in_b
    let s1_d_w := rotl32Bv (inp.in_d ^^^ s1_a_w) 16
    let s2_c_w := st.s1_c + st.s1_d
    let s2_b_w := rotl32Bv (st.s1_b ^^^ s2_c_w) 12
    let s3_a_w := st.s2_a + st.s2_b
    let s3_d_w := rotl32Bv (st.s2_d ^^^ s3_a_w) 8
    let s4_c_w := st.s3_c + st.s3_d
    let s4_b_w := rotl32Bv (st.s3_b ^^^ s4_c_w) 7
    { s1_valid  := inp.in_valid
      s1_last   := inp.in_valid && inp.in_last
      s1_a      := if inp.in_valid then s1_a_w else st.s1_a
      s1_b      := if inp.in_valid then inp.in_b else st.s1_b
      s1_c      := if inp.in_valid then inp.in_c else st.s1_c
      s1_d      := if inp.in_valid then s1_d_w else st.s1_d
      s2_valid  := st.s1_valid
      s2_last   := st.s1_valid && st.s1_last
      s2_a      := if st.s1_valid then st.s1_a else st.s2_a
      s2_b      := if st.s1_valid then s2_b_w else st.s2_b
      s2_c      := if st.s1_valid then s2_c_w else st.s2_c
      s2_d      := if st.s1_valid then st.s1_d else st.s2_d
      s3_valid  := st.s2_valid
      s3_last   := st.s2_valid && st.s2_last
      s3_a      := if st.s2_valid then s3_a_w else st.s3_a
      s3_b      := if st.s2_valid then st.s2_b else st.s3_b
      s3_c      := if st.s2_valid then st.s2_c else st.s3_c
      s3_d      := if st.s2_valid then s3_d_w else st.s3_d
      out_valid := st.s3_valid
      out_last  := st.s3_valid && st.s3_last
      out_a     := if st.s3_valid then st.s3_a else st.out_a
      out_b     := if st.s3_valid then s4_b_w else st.out_b
      out_c     := if st.s3_valid then s4_c_w else st.out_c
      out_d     := if st.s3_valid then st.s3_d else st.out_d }

/-- Extracted golden synchronous netlist for `noble_chacha20_qr_rtl` (1-to-1 with `golden_netlists.v`). -/
def chacha20QrNetlist : RtlNetlist :=
  let rstN := RtlExpr.inputPort "rst_n"
  let inV  := RtlExpr.inputPort "in_valid"
  let inL  := RtlExpr.inputPort "in_last"
  let inA  := RtlExpr.inputPort "in_a"
  let inB  := RtlExpr.inputPort "in_b"
  let inC  := RtlExpr.inputPort "in_c"
  let inD  := RtlExpr.inputPort "in_d"
  let s1A_w := RtlExpr.add32 inA inB
  let s1D_w := RtlExpr.rotl32 (.xor32 inD s1A_w) 16
  let s1V := RtlExpr.regRead "s1_valid"
  let s1L := RtlExpr.regRead "s1_last"
  let s1A := RtlExpr.regRead "s1_a"
  let s1B := RtlExpr.regRead "s1_b"
  let s1C := RtlExpr.regRead "s1_c"
  let s1D := RtlExpr.regRead "s1_d"
  let s2C_w := RtlExpr.add32 s1C s1D
  let s2B_w := RtlExpr.rotl32 (.xor32 s1B s2C_w) 12
  let s2V := RtlExpr.regRead "s2_valid"
  let s2L := RtlExpr.regRead "s2_last"
  let s2A := RtlExpr.regRead "s2_a"
  let s2B := RtlExpr.regRead "s2_b"
  let s2C := RtlExpr.regRead "s2_c"
  let s2D := RtlExpr.regRead "s2_d"
  let s3A_w := RtlExpr.add32 s2A s2B
  let s3D_w := RtlExpr.rotl32 (.xor32 s2D s3A_w) 8
  let s3V := RtlExpr.regRead "s3_valid"
  let s3L := RtlExpr.regRead "s3_last"
  let s3A := RtlExpr.regRead "s3_a"
  let s3B := RtlExpr.regRead "s3_b"
  let s3C := RtlExpr.regRead "s3_c"
  let s3D := RtlExpr.regRead "s3_d"
  let s4C_w := RtlExpr.add32 s3C s3D
  let s4B_w := RtlExpr.rotl32 (.xor32 s3B s4C_w) 7
  { moduleName := "noble_chacha20_qr_rtl"
    regs := [
      { name := "s1_valid", width := 1 }, { name := "s1_last", width := 1 },
      { name := "s1_a", width := 32 }, { name := "s1_b", width := 32 },
      { name := "s1_c", width := 32 }, { name := "s1_d", width := 32 },
      { name := "s2_valid", width := 1 }, { name := "s2_last", width := 1 },
      { name := "s2_a", width := 32 }, { name := "s2_b", width := 32 },
      { name := "s2_c", width := 32 }, { name := "s2_d", width := 32 },
      { name := "s3_valid", width := 1 }, { name := "s3_last", width := 1 },
      { name := "s3_a", width := 32 }, { name := "s3_b", width := 32 },
      { name := "s3_c", width := 32 }, { name := "s3_d", width := 32 },
      { name := "out_valid", width := 1 }, { name := "out_last", width := 1 },
      { name := "out_a", width := 32 }, { name := "out_b", width := 32 },
      { name := "out_c", width := 32 }, { name := "out_d", width := 32 }
    ]
    nextRegs := [
      ("s1_valid",  .mux rstN inV (.const64 0#64)),
      ("s1_last",   .mux rstN (.mux inV inL (.const64 0#64)) (.const64 0#64)),
      ("s1_a",      .mux rstN (.mux inV s1A_w s1A) (.const64 0#64)),
      ("s1_b",      .mux rstN (.mux inV inB s1B) (.const64 0#64)),
      ("s1_c",      .mux rstN (.mux inV inC s1C) (.const64 0#64)),
      ("s1_d",      .mux rstN (.mux inV s1D_w s1D) (.const64 0#64)),
      ("s2_valid",  .mux rstN s1V (.const64 0#64)),
      ("s2_last",   .mux rstN (.mux s1V s1L (.const64 0#64)) (.const64 0#64)),
      ("s2_a",      .mux rstN (.mux s1V s1A s2A) (.const64 0#64)),
      ("s2_b",      .mux rstN (.mux s1V s2B_w s2B) (.const64 0#64)),
      ("s2_c",      .mux rstN (.mux s1V s2C_w s2C) (.const64 0#64)),
      ("s2_d",      .mux rstN (.mux s1V s1D s2D) (.const64 0#64)),
      ("s3_valid",  .mux rstN s2V (.const64 0#64)),
      ("s3_last",   .mux rstN (.mux s2V s2L (.const64 0#64)) (.const64 0#64)),
      ("s3_a",      .mux rstN (.mux s2V s3A_w s3A) (.const64 0#64)),
      ("s3_b",      .mux rstN (.mux s2V s2B s3B) (.const64 0#64)),
      ("s3_c",      .mux rstN (.mux s2V s2C s3C) (.const64 0#64)),
      ("s3_d",      .mux rstN (.mux s2V s3D_w s3D) (.const64 0#64)),
      ("out_valid", .mux rstN s3V (.const64 0#64)),
      ("out_last",  .mux rstN (.mux s3V s3L (.const64 0#64)) (.const64 0#64)),
      ("out_a",     .mux rstN (.mux s3V s3A (.regRead "out_a")) (.const64 0#64)),
      ("out_b",     .mux rstN (.mux s3V s4B_w (.regRead "out_b")) (.const64 0#64)),
      ("out_c",     .mux rstN (.mux s3V s4C_w (.regRead "out_c")) (.const64 0#64)),
      ("out_d",     .mux rstN (.mux s3V s3D (.regRead "out_d")) (.const64 0#64))
    ]
    outputs := [
      ("out_valid", .regRead "out_valid"),
      ("out_last",  .regRead "out_last"),
      ("out_a",     .regRead "out_a"),
      ("out_b",     .regRead "out_b"),
      ("out_c",     .regRead "out_c"),
      ("out_d",     .regRead "out_d")
    ] }

def encodeChaCha20QrState (st : ChaCha20QrRtlState) : RtlEnv :=
  envOfList [
    ("s1_valid", boolToBv64 st.s1_valid), ("s1_last", boolToBv64 st.s1_last),
    ("s1_a", bv32ToBv64 st.s1_a), ("s1_b", bv32ToBv64 st.s1_b),
    ("s1_c", bv32ToBv64 st.s1_c), ("s1_d", bv32ToBv64 st.s1_d),
    ("s2_valid", boolToBv64 st.s2_valid), ("s2_last", boolToBv64 st.s2_last),
    ("s2_a", bv32ToBv64 st.s2_a), ("s2_b", bv32ToBv64 st.s2_b),
    ("s2_c", bv32ToBv64 st.s2_c), ("s2_d", bv32ToBv64 st.s2_d),
    ("s3_valid", boolToBv64 st.s3_valid), ("s3_last", boolToBv64 st.s3_last),
    ("s3_a", bv32ToBv64 st.s3_a), ("s3_b", bv32ToBv64 st.s3_b),
    ("s3_c", bv32ToBv64 st.s3_c), ("s3_d", bv32ToBv64 st.s3_d),
    ("out_valid", boolToBv64 st.out_valid), ("out_last", boolToBv64 st.out_last),
    ("out_a", bv32ToBv64 st.out_a), ("out_b", bv32ToBv64 st.out_b),
    ("out_c", bv32ToBv64 st.out_c), ("out_d", bv32ToBv64 st.out_d)
  ]

def decodeChaCha20QrState (env : RtlEnv) : ChaCha20QrRtlState :=
  { s1_valid  := bv64ToBool (env "s1_valid")
    s1_last   := bv64ToBool (env "s1_last")
    s1_a      := bv64ToBv32 (env "s1_a")
    s1_b      := bv64ToBv32 (env "s1_b")
    s1_c      := bv64ToBv32 (env "s1_c")
    s1_d      := bv64ToBv32 (env "s1_d")
    s2_valid  := bv64ToBool (env "s2_valid")
    s2_last   := bv64ToBool (env "s2_last")
    s2_a      := bv64ToBv32 (env "s2_a")
    s2_b      := bv64ToBv32 (env "s2_b")
    s2_c      := bv64ToBv32 (env "s2_c")
    s2_d      := bv64ToBv32 (env "s2_d")
    s3_valid  := bv64ToBool (env "s3_valid")
    s3_last   := bv64ToBool (env "s3_last")
    s3_a      := bv64ToBv32 (env "s3_a")
    s3_b      := bv64ToBv32 (env "s3_b")
    s3_c      := bv64ToBv32 (env "s3_c")
    s3_d      := bv64ToBv32 (env "s3_d")
    out_valid := bv64ToBool (env "out_valid")
    out_last  := bv64ToBool (env "out_last")
    out_a     := bv64ToBv32 (env "out_a")
    out_b     := bv64ToBv32 (env "out_b")
    out_c     := bv64ToBv32 (env "out_c")
    out_d     := bv64ToBv32 (env "out_d") }

def encodeChaCha20QrInput (inp : ChaCha20QrCycleInput) : RtlEnv :=
  envOfList [
    ("rst_n",    boolToBv64 inp.rst_n),
    ("in_valid", boolToBv64 inp.in_valid),
    ("in_last",  boolToBv64 inp.in_last),
    ("in_a",     bv32ToBv64 inp.in_a),
    ("in_b",     bv32ToBv64 inp.in_b),
    ("in_c",     bv32ToBv64 inp.in_c),
    ("in_d",     bv32ToBv64 inp.in_d)
  ]

/-- **Kernel 4 Netlist Equivalence (`evalRtlNetlist_chacha20_qr_eq_clocked_spec`)**:
    Single-cycle execution of `chacha20QrNetlist` matches `stepChaCha20Qr` bit-for-bit across
    ALL states, inputs, and resets. -/
theorem evalRtlNetlist_chacha20_qr_eq_clocked_spec
    (st : ChaCha20QrRtlState) (inp : ChaCha20QrCycleInput) :
    decodeChaCha20QrState (stepRtlNetlist chacha20QrNetlist (encodeChaCha20QrInput inp) (encodeChaCha20QrState st)) =
      stepChaCha20Qr st inp := by
  cases hr : inp.rst_n with
  | false =>
    simp [decodeChaCha20QrState, stepRtlNetlist, chacha20QrNetlist, lookupExpr, evalRtlExpr,
      encodeChaCha20QrInput, encodeChaCha20QrState, envOfList, stepChaCha20Qr, chacha20QrInit, hr]
  | true =>
    cases hv : inp.in_valid <;> cases hs1v : st.s1_valid <;>
      cases hs2v : st.s2_valid <;> cases hs3v : st.s3_valid <;>
      simp [decodeChaCha20QrState, stepRtlNetlist, chacha20QrNetlist, lookupExpr, evalRtlExpr,
        encodeChaCha20QrInput, encodeChaCha20QrState, envOfList, stepChaCha20Qr,
        hr, hv, hs1v, hs2v, hs3v]

/-- Universal 4-cycle pipeline latency theorem: feeding ANY `(a, b, c, d)` into `stepChaCha20Qr`
    followed by any 3 non-reset cycles produces exact RFC 8439 §2.1 `chacha20QrSpec a b c d`! -/
theorem chacha20Qr_4cycle_refines_rfc8439
    (st0 : ChaCha20QrRtlState)
    (a b c d : BitVec 32) (last0 : Bool)
    (i1 i2 i3 : ChaCha20QrCycleInput)
    (h1 : i1.rst_n = true) (h2 : i2.rst_n = true) (h3 : i3.rst_n = true) :
    let st1 := stepChaCha20Qr st0 { rst_n := true, in_valid := true, in_last := last0,
                                    in_a := a, in_b := b, in_c := c, in_d := d }
    let st2 := stepChaCha20Qr st1 i1
    let st3 := stepChaCha20Qr st2 i2
    let st4 := stepChaCha20Qr st3 i3
    st4.out_valid = true ∧
    st4.out_last = last0 ∧
    (st4.out_a, st4.out_b, st4.out_c, st4.out_d) = chacha20QrSpec a b c d := by
  simp [stepChaCha20Qr, chacha20QrSpec, h1, h2, h3]

/-- RFC 8439 §2.1.1 Known-Answer Test verified in pure Lean kernel. -/
theorem chacha20Qr_rfc8439_kat :
    chacha20QrSpec 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  decide

/-! ============================================================================
    SECTION 6: Unified 4-Kernel `evalRtlNetlist_eq_clocked_spec` Theorem
    ============================================================================ -/

/-- **Unified Golden Netlist Equivalence Theorem (`evalRtlNetlist_eq_clocked_spec`)**:
    Proves bit-for-bit single-cycle equivalence between the Lean-extracted golden netlists
    and the clocked RTL specifications for ALL 4 Lattice ECP5 `LFE5U-25F` kernels. -/
theorem evalRtlNetlist_eq_clocked_spec :
    (∀ st inp,
      decodeFnv1aState (stepRtlNetlist fnv1aNetlist (encodeFnv1aInput inp) (encodeFnv1aState st)) =
        stepFnv1aRtl st inp) ∧
    (∀ st inp, inp.stall = false →
      decodeRfc1071State (stepRtlNetlist rfc1071Netlist (encodeRfc1071Input inp) (encodeRfc1071State st)) =
        stepRfc1071Rtl st inp) ∧
    (∀ st beat tready,
      decodeK1State (stepRtlNetlist k1AxiStreamNetlist (encodeK1Input true beat tready) (encodeK1State st)) =
        stepK1 k1Mask64 st beat tready) ∧
    (∀ st inp,
      decodeChaCha20QrState (stepRtlNetlist chacha20QrNetlist (encodeChaCha20QrInput inp) (encodeChaCha20QrState st)) =
        stepChaCha20Qr st inp) :=
  ⟨evalRtlNetlist_fnv1a_eq_clocked_spec,
   evalRtlNetlist_rfc1071_eq_clocked_spec,
   evalRtlNetlist_k1_eq_clocked_spec,
   evalRtlNetlist_chacha20_qr_eq_clocked_spec⟩

/-! ============================================================================
    SECTION 7: Open-Hardware RISC-V Softcore Retirement-Equivalence Bridge
    ============================================================================ -/

/-- Pipeline phase of a minimal 2-stage Fetch / Execute-Retire in-order RV64IM softcore RTL. -/
inductive RvSoftcorePhase where
  | fetch
  | execute (fetchedWord : UInt32)
  deriving DecidableEq, Repr

/-- Clocked RTL state of the minimal in-order RV64IM softcore (`RvSoftcoreRtlState`). -/
structure RvSoftcoreRtlState where
  arch         : RvState
  phase        : RvSoftcorePhase
  retireValid  : Bool
  retirePc     : BitVec 64
  retireCycles : Nat
  faulted      : Bool

/-- Lift an architectural `Riscv64InOrderSem.RvState` into a clean Fetch-phase softcore RTL state. -/
def rvSoftcoreOfArch (st : RvState) : RvSoftcoreRtlState :=
  { arch := st
    phase := .fetch
    retireValid := false
    retirePc := st.pc
    retireCycles := st.cycles
    faulted := false }

/-- Single clock-cycle transition of the 2-stage Fetch / Execute-Retire RV64IM softcore RTL.
    - Cycle 1 (`fetch`): fetches 32-bit little-endian instruction word from instruction ROM (`imem`).
    - Cycle 2 (`execute w`): decodes `w` via `decodeRv64im`, executes via `stepInstr`, and raises
      `retireValid = true` with the exact committed architectural state. -/
def stepRvSoftcoreCycle (imem : List UInt8) (rtl : RvSoftcoreRtlState) : RvSoftcoreRtlState :=
  if rtl.faulted then
    { rtl with retireValid := false }
  else if rtl.arch.halted then
    { rtl with phase := .fetch, retireValid := true, retirePc := rtl.arch.pc,
               retireCycles := rtl.arch.cycles }
  else
    match rtl.phase with
    | .fetch =>
        match fetchWord32Le imem rtl.arch.pc.toNat with
        | some w =>
            { rtl with phase := .execute w, retireValid := false }
        | none =>
            { rtl with faulted := true, retireValid := false }
    | .execute w =>
        match decodeRv64im w with
        | some instr =>
            match stepInstr rtl.arch instr with
            | some arch' =>
                { arch := arch'
                  phase := .fetch
                  retireValid := true
                  retirePc := rtl.arch.pc
                  retireCycles := arch'.cycles
                  faulted := false }
            | none =>
                { rtl with faulted := true, retireValid := false }
        | none =>
            { rtl with faulted := true, retireValid := false }

/-- One full instruction retirement (2 softcore clock cycles: Fetch -> Execute/Retire). -/
def retireOneRvSoftcore (imem : List UInt8) (rtl : RvSoftcoreRtlState) : Option RvSoftcoreRtlState :=
  let rtl1 := stepRvSoftcoreCycle imem rtl
  let rtl2 := stepRvSoftcoreCycle imem rtl1
  if rtl2.faulted then none
  else if rtl2.retireValid then some rtl2
  else none

/-- Execute `k` consecutive instruction retirements on the in-order RV64IM softcore RTL. -/
def retireNRvSoftcore (imem : List UInt8) : Nat → RvSoftcoreRtlState → Option RvSoftcoreRtlState
  | 0, rtl => some rtl
  | k + 1, rtl =>
      match retireOneRvSoftcore imem rtl with
      | some rtl' => retireNRvSoftcore imem k rtl'
      | none => none

/-- **Single-Instruction Softcore Retirement Equivalence (`rvSoftcore_retire_equiv_stepOne`)**:
    Retiring one instruction on the 2-stage in-order RV64IM softcore RTL is bit-for-bit
    equivalent to `Riscv64InOrderSem.stepOne imem st` (preserving exact architectural state,
    `cycles`, and `halted` flag, and failing closed identically on illegal instructions or OOB `lbu`). -/
theorem rvSoftcore_retire_equiv_stepOne (imem : List UInt8) (st : RvState) :
    (retireOneRvSoftcore imem (rvSoftcoreOfArch st)).map (·.arch) =
      stepOne imem st := by
  unfold retireOneRvSoftcore rvSoftcoreOfArch stepOne
  cases hhalt : st.halted with
  | true =>
    simp [stepRvSoftcoreCycle, hhalt]
  | false =>
    simp only [stepRvSoftcoreCycle, Bool.false_eq_true, ↓reduceIte, hhalt, fetchDecode]
    cases hw : fetchWord32Le imem st.pc.toNat with
    | none =>
      simp
    | some w =>
      cases hdec : decodeRv64im w with
      | none =>
        simp [stepRvSoftcoreCycle, hhalt, hdec]
      | some instr =>
        cases hstep : stepInstr st instr with
        | none =>
          simp [stepRvSoftcoreCycle, hhalt, hdec, hstep]
        | some st' =>
          simp [stepRvSoftcoreCycle, hhalt, hdec, hstep]

private theorem rvSoftcore_retire_one_ofArch (imem : List UInt8) (st st' : RvState)
    (h : stepOne imem st = some st') :
    ∃ rtl', retireOneRvSoftcore imem (rvSoftcoreOfArch st) = some rtl' ∧
      rtl'.arch = st' ∧ rtl'.phase = .fetch ∧ rtl'.faulted = false := by
  unfold retireOneRvSoftcore rvSoftcoreOfArch
  unfold stepOne at h
  cases hhalt : st.halted with
  | true =>
    simp only [hhalt, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨{ arch := st, phase := .fetch, retireValid := true,
              retirePc := st.pc, retireCycles := st.cycles, faulted := false }, ?_, rfl, rfl, rfl⟩
    simp [stepRvSoftcoreCycle, hhalt]
  | false =>
    simp only [hhalt, Bool.false_eq_true, ↓reduceIte, fetchDecode] at h
    cases hw : fetchWord32Le imem st.pc.toNat with
    | none => simp [hw] at h
    | some w =>
      simp only [hw] at h
      cases hdec : decodeRv64im w with
      | none => simp [hdec] at h
      | some instr =>
        simp only [hdec] at h
        cases hstep : stepInstr st instr with
        | none => simp [hstep] at h
        | some arch' =>
          simp only [hstep, Option.some.injEq] at h
          subst h
          refine ⟨{ arch := arch', phase := .fetch, retireValid := true,
                    retirePc := st.pc, retireCycles := arch'.cycles, faulted := false },
                  ?_, rfl, rfl, rfl⟩
          simp [stepRvSoftcoreCycle, hhalt, hw, hdec, hstep]

private theorem stepRvSoftcoreCycle_indep_retire (imem : List UInt8) (rtl1 rtl2 : RvSoftcoreRtlState)
    (hArch : rtl1.arch = rtl2.arch) (hPhase : rtl1.phase = rtl2.phase)
    (hFault : rtl1.faulted = rtl2.faulted) :
    (stepRvSoftcoreCycle imem rtl1).arch = (stepRvSoftcoreCycle imem rtl2).arch ∧
    (stepRvSoftcoreCycle imem rtl1).phase = (stepRvSoftcoreCycle imem rtl2).phase ∧
    (stepRvSoftcoreCycle imem rtl1).retireValid = (stepRvSoftcoreCycle imem rtl2).retireValid ∧
    (stepRvSoftcoreCycle imem rtl1).faulted = (stepRvSoftcoreCycle imem rtl2).faulted := by
  cases rtl1 with
  | mk a1 p1 rv1 rpc1 rc1 f1 =>
    cases rtl2 with
    | mk a2 p2 rv2 rpc2 rc2 f2 =>
      dsimp only at hArch hPhase hFault
      subst hArch; subst hPhase; subst hFault
      cases f1 with
      | true => simp [stepRvSoftcoreCycle]
      | false =>
        cases hhalt : a1.halted with
        | true => simp [stepRvSoftcoreCycle, hhalt]
        | false =>
          cases p1 with
          | fetch =>
            cases hw : fetchWord32Le imem a1.pc.toNat <;> simp [stepRvSoftcoreCycle, hhalt, hw]
          | execute w =>
            cases hd : decodeRv64im w with
            | none => simp [stepRvSoftcoreCycle, hhalt, hd]
            | some ins =>
              cases hs : stepInstr a1 ins <;> simp [stepRvSoftcoreCycle, hhalt, hd, hs]

private theorem retireOne_indep_retire (imem : List UInt8) (rtl1 rtl2 : RvSoftcoreRtlState)
    (hArch : rtl1.arch = rtl2.arch) (hPhase : rtl1.phase = rtl2.phase)
    (hFault : rtl1.faulted = rtl2.faulted) :
    match retireOneRvSoftcore imem rtl1, retireOneRvSoftcore imem rtl2 with
    | none, none => True
    | some o1, some o2 => o1.arch = o2.arch ∧ o1.phase = o2.phase ∧ o1.faulted = o2.faulted
    | _, _ => False := by
  unfold retireOneRvSoftcore
  dsimp only
  have h1 := stepRvSoftcoreCycle_indep_retire imem rtl1 rtl2 hArch hPhase hFault
  have h2 := stepRvSoftcoreCycle_indep_retire imem
    (stepRvSoftcoreCycle imem rtl1) (stepRvSoftcoreCycle imem rtl2) h1.1 h1.2.1 h1.2.2.2
  rw [← h2.2.2.2, ← h2.2.2.1]
  cases hf : (stepRvSoftcoreCycle imem (stepRvSoftcoreCycle imem rtl1)).faulted <;>
    cases hrv : (stepRvSoftcoreCycle imem (stepRvSoftcoreCycle imem rtl1)).retireValid <;>
    simp [hf, hrv, h2.1, h2.2.1, ← h2.2.2.2]

/-- **Multi-Instruction Softcore Retirement Equivalence (`rvSoftcore_retireN_equiv_stepN`)**:
    For ALL `k : Nat`, whenever `Riscv64InOrderSem.stepN imem k st = some post`,
    the 2-stage RV64IM softcore RTL retires `k` instructions cleanly and reaches the exact
    same architectural state `post` (establishing an open-hardware RTL bridge to
    `rv64_fnv1a_sound` and `rv64_k1_sound`). -/
theorem rvSoftcore_retireN_equiv_stepN (imem : List UInt8) :
    ∀ (k : Nat) (st post : RvState) (rtl : RvSoftcoreRtlState),
      rtl.arch = st → rtl.phase = .fetch → rtl.faulted = false →
      stepN imem k st = some post →
      ∃ rtl', retireNRvSoftcore imem k rtl = some rtl' ∧ rtl'.arch = post := by
  intro k
  induction k with
  | zero =>
    intro st post rtl hArch _ _ hStep
    simp only [stepN, Option.some.injEq] at hStep
    subst hStep
    exact ⟨rtl, rfl, hArch⟩
  | succ k ih =>
    intro st post rtl hArch hPhase hFault hStep
    simp only [stepN] at hStep
    cases hOne : stepOne imem st with
    | none => simp [hOne] at hStep
    | some mid =>
      simp only [hOne] at hStep
      have ⟨rtlMid0, hRet0, hArch0, hPhase0, hFault0⟩ := rvSoftcore_retire_one_ofArch imem st mid hOne
      have hIndep := retireOne_indep_retire imem rtl (rvSoftcoreOfArch st) hArch hPhase hFault
      rw [hRet0] at hIndep
      cases hRet : retireOneRvSoftcore imem rtl with
      | none =>
        rw [hRet] at hIndep
        exact False.elim hIndep
      | some rtlMid =>
        rw [hRet] at hIndep
        rcases hIndep with ⟨hMA, hMP, hMF⟩
        simp only [retireNRvSoftcore, hRet]
        exact ih mid post rtlMid (hMA.trans hArch0) (hMP.trans hPhase0) (hMF.trans hFault0) hStep

/-! ============================================================================
    SECTION 8: Fail-Closed 1-Bit Mutant Negative Control
    ============================================================================ -/

/-- 1-bit mutant of `fnv1aNetlist`: flips bit 0 of the FNV-1a prime shift-add result (`^ 1`).
    Mirrors the live Yosys `equiv_status -assert` 1-bit mutant fail-closed negative control. -/
def fnv1aNetlistMutant1Bit : RtlNetlist :=
  let mutatedHash := RtlExpr.bitXor fnv1aNextHashExpr (.const64 1#64)
  { fnv1aNetlist with
    nextRegs := fnv1aNetlist.nextRegs.map (fun (k, e) =>
      if k == "out_val" then
        (k, .mux (.inputPort "rst_n")
              (.mux (.inputPort "in_stall") (.regRead "out_val")
                (.mux (.regRead "s1_valid")
                  (.mux (.regRead "s1_last") mutatedHash (.regRead "out_val"))
                  (.regRead "out_val")))
              (.const64 0#64))
      else
        (k, e)) }

/-- **Negative Control (`neg_fnv1a_1bit_mutant_refuted`)**:
    The 1-bit mutated FNV-1a netlist is NOT equivalent to `NobleRtlRecurrenceEquivSem.stepFnv1aRtl`! -/
theorem neg_fnv1a_1bit_mutant_refuted :
    ∃ (st : Fnv1aRtlState) (inp : Fnv1aCycleInput),
      decodeFnv1aState (stepRtlNetlist fnv1aNetlistMutant1Bit (encodeFnv1aInput inp) (encodeFnv1aState st)) ≠
        stepFnv1aRtl st inp := by
  refine ⟨{ fnv1aRtlInit with s1_valid := true, s1_byte := 0x61, s1_last := true },
          { rst_n := true, in_valid := false, in_byte := 0, in_last := false, stall := false },
          ?_⟩
  decide

/-! ============================================================================
    SECTION 9: Master Certificate Closure & Axiom Audit
    ============================================================================ -/

/-- Master certificate bundling all 4 ECP5 golden netlist equivalences, ChaCha20 4-cycle RFC 8439
    refinement + KAT, the RV64IM softcore retirement-equivalence bridge, and the 1-bit mutant
    fail-closed negative control for single-pass triple-kernel verification. -/
theorem noble_rtl_netlist_extract_master_certificate :
    (∀ st inp,
      decodeFnv1aState (stepRtlNetlist fnv1aNetlist (encodeFnv1aInput inp) (encodeFnv1aState st)) =
        stepFnv1aRtl st inp) ∧
    (∀ st inp, inp.stall = false →
      decodeRfc1071State (stepRtlNetlist rfc1071Netlist (encodeRfc1071Input inp) (encodeRfc1071State st)) =
        stepRfc1071Rtl st inp) ∧
    (∀ st beat tready,
      decodeK1State (stepRtlNetlist k1AxiStreamNetlist (encodeK1Input true beat tready) (encodeK1State st)) =
        stepK1 k1Mask64 st beat tready) ∧
    (∀ st inp,
      decodeChaCha20QrState (stepRtlNetlist chacha20QrNetlist (encodeChaCha20QrInput inp) (encodeChaCha20QrState st)) =
        stepChaCha20Qr st inp) ∧
    (chacha20QrSpec 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32)) ∧
    (∀ imem st, (retireOneRvSoftcore imem (rvSoftcoreOfArch st)).map (·.arch) = stepOne imem st) ∧
    (∃ st inp,
      decodeFnv1aState (stepRtlNetlist fnv1aNetlistMutant1Bit (encodeFnv1aInput inp) (encodeFnv1aState st)) ≠
        stepFnv1aRtl st inp) :=
  ⟨evalRtlNetlist_fnv1a_eq_clocked_spec,
   evalRtlNetlist_rfc1071_eq_clocked_spec,
   evalRtlNetlist_k1_eq_clocked_spec,
   evalRtlNetlist_chacha20_qr_eq_clocked_spec,
   chacha20Qr_rfc8439_kat,
   rvSoftcore_retire_equiv_stepOne,
   neg_fnv1a_1bit_mutant_refuted⟩

#print axioms evalRtlNetlist_eq_clocked_spec
#print axioms fnv1aNetlist_refines_fnv1aSpec
#print axioms chacha20Qr_4cycle_refines_rfc8439
#print axioms rvSoftcore_retire_equiv_stepOne
#print axioms rvSoftcore_retireN_equiv_stepN
#print axioms neg_fnv1a_1bit_mutant_refuted
#print axioms noble_rtl_netlist_extract_master_certificate

end NobleRtlNetlistExtract
