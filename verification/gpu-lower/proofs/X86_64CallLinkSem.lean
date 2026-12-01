/-
  X86_64CallLinkSem.lean — NSSA-1 Generic Compositional `call` & Hash-Bound Linking

  Pure Lean 4.35 kernel semantics & single-pass generic validator for arbitrary-size
  scalar Noble SSA callers invoking separately certified x86_64 / AVX-512 leaf kernels
  by canonical BLAKE3 identity (`CalleeContract` / `LinkEntry`), with ZERO bespoke
  per-function Lean proof scripts and O(N) linear `nanoda_bin` (8 MB stack) scaling.

  Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
-/

import NobleMemSem
import X86_64MemSem
import X86_64LoopInv
import X86_64Avx2Sem
import X86_64Fnv1aSem
import X86_64MemEqSem
import X86_64CksumSem
import X86_64RespIndexSem

namespace X86_64CallLinkSem

open NobleMemSem
open X86_64MemSem
open X86_64LoopInv
open X86_64Avx2Sem

/-! ============================================================================
    SECTION 1: Opaque Exported `CalleeContract`, `LinkEnv`, and Leaf Adapters
    ============================================================================ -/

/-- Opaque exported specification of a separately certified callee kernel.
Callers depend ONLY on `CalleeContract` — never on the callee's instruction trace. -/
structure CalleeContract where
  fnHash           : String
  arity            : Nat
  precond          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop
  specRet          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64
  specMem          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Mem
  calleeStackBytes : Nat
  calleeFuel       : Nat → Nat
  arity_ok         :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 mem r w,
      (0 < arity → a0 = b0) →
      (1 < arity → a1 = b1) →
      (2 < arity → a2 = b2) →
      (3 < arity → a3 = b3) →
      (precond a0 a1 a2 a3 mem r w ↔ precond b0 b1 b2 b3 mem r w) ∧
      specRet a0 a1 a2 a3 mem = specRet b0 b1 b2 b3 mem ∧
      specMem a0 a1 a2 a3 mem = specMem b0 b1 b2 b3 mem := by
        intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3
        repeat first | subst h0 | subst h1 | subst h2 | subst h3
        exact ⟨Iff.rfl, rfl, rfl⟩

/-- One entry in a caller's hash-bound link table: maps a callee entry byte offset
(relative to caller start `pc = 0`) to its exported `CalleeContract`. -/
structure LinkEntry where
  targetOff : Nat
  contract  : CalleeContract

/-- Target-address lookup environment used by the compositional `call rel32` rule. -/
abbrev LinkEnv := BitVec 64 → Option CalleeContract

def mkLinkEnv (table : List LinkEntry) : LinkEnv :=
  fun target =>
    match table.find? (fun e => BitVec.ofNat 64 e.targetOff == target) with
    | some e => some e.contract
    | none   => none

/-- Check that every link entry has a distinct `targetOff < 2^31` and `arity ≤ 4`. -/
def linkTargetsDistinctAux : List LinkEntry → List Nat → Bool
  | [], _ => true
  | e :: es, seen =>
    (e.targetOff < 2 ^ 31) &&
    (e.contract.arity ≤ 4) &&
    !(seen.contains e.targetOff) &&
    linkTargetsDistinctAux es (e.targetOff :: seen)

def linkTableWellFormed (table : List LinkEntry) : Bool :=
  linkTargetsDistinctAux table []

private theorem linkTargetsDistinctAux_not_mem {es : List LinkEntry} {seen : List Nat} {x : Nat}
    (h : linkTargetsDistinctAux es seen = true) (hx : x ∈ seen) :
    ∀ e ∈ es, e.targetOff ≠ x := by
  induction es generalizing seen with
  | nil => intro e he; cases he
  | cons a as ih =>
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨_, _⟩, hnot⟩, hrest⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · intro heq
      subst heq
      have hc : seen.contains e.targetOff = true := List.contains_iff_mem.mpr hx
      rw [hc] at hnot
      exact Bool.noConfusion hnot
    · exact ih hrest (List.mem_cons_of_mem _ hx) e hmem

private theorem linkTargetsDistinctAux_bound {es : List LinkEntry} {seen : List Nat}
    (h : linkTargetsDistinctAux es seen = true) :
    ∀ e ∈ es, e.targetOff < 2 ^ 31 ∧ e.contract.arity ≤ 4 := by
  induction es generalizing seen with
  | nil => intro e he; cases he
  | cons a as ih =>
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, decide_eq_true_eq] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨h.1.1.1, h.1.1.2⟩
    · exact ih h.2 e hmem

private theorem find_linkEntry_unique_aux :
    ∀ (es : List LinkEntry) (seen : List Nat) (idx : Nat) (e : LinkEntry),
      linkTargetsDistinctAux es seen = true →
      es[idx]? = some e →
      es.find? (fun x => BitVec.ofNat 64 x.targetOff == BitVec.ofNat 64 e.targetOff) = some e
  | [], _, _, _, _, hget => by simp at hget
  | a :: as, seen, 0, e, hwf, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp [List.find?]
  | a :: as, seen, idx + 1, e, hwf, hget => by
    simp only [List.getElem?_cons_succ] at hget
    have hmem : e ∈ as := List.mem_of_getElem? hget
    have hwf' := hwf
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, decide_eq_true_eq] at hwf'
    have hne : e.targetOff ≠ a.targetOff :=
      linkTargetsDistinctAux_not_mem hwf'.2 (List.mem_cons_self ..) e hmem
    have ha_lt : a.targetOff < 2 ^ 31 := hwf'.1.1.1
    have he_lt : e.targetOff < 2 ^ 31 := (linkTargetsDistinctAux_bound hwf'.2 e hmem).1
    have hbv_ne : (BitVec.ofNat 64 a.targetOff == BitVec.ofNat 64 e.targetOff) = false := by
      cases h : (BitVec.ofNat 64 a.targetOff == BitVec.ofNat 64 e.targetOff)
      · rfl
      · exfalso
        have heq : BitVec.ofNat 64 a.targetOff = BitVec.ofNat 64 e.targetOff := eq_of_beq h
        have hnat : a.targetOff % 2 ^ 64 = e.targetOff % 2 ^ 64 := by
          have := congrArg BitVec.toNat heq
          simpa [BitVec.toNat_ofNat] using this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        exact hne hnat.symm
    simp only [List.find?, hbv_ne]
    exact find_linkEntry_unique_aux as (a.targetOff :: seen) idx e hwf'.2 hget

theorem mkLinkEnv_getElem {table : List LinkEntry} {idx : Nat} {e : LinkEntry}
    (hwf : linkTableWellFormed table = true) (hget : table[idx]? = some e) :
    mkLinkEnv table (BitVec.ofNat 64 e.targetOff) = some e.contract := by
  unfold mkLinkEnv
  rw [find_linkEntry_unique_aux table [] idx e hwf hget]

theorem linkTableWellFormed_entry {table : List LinkEntry} {idx : Nat} {e : LinkEntry}
    (hwf : linkTableWellFormed table = true) (hget : table[idx]? = some e) :
    e.targetOff < 2 ^ 31 ∧ e.contract.arity ≤ 4 :=
  linkTargetsDistinctAux_bound hwf e (List.mem_of_getElem? hget)

/-- Concrete callee soundness: executing the callee's exact machine bytes `bytes` under
concrete executor `execFn` satisfies `c : CalleeContract` for EVERY ABI state satisfying
`c.precond`, preserving all 6 callee-saved GPRs, popping the return address (`rsp = rsp0 + 8`),
and returning to `retAddr`. -/
def CalleeSound
    (execFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState)
    (bytes : List UInt8) (c : CalleeContract) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange),
    c.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    ∃ (fuel : Nat) (post : MemAbiPostState),
      execFn bytes writable fuel init = some post ∧
      post.rax = c.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      (∀ addr : BitVec 64, post.mem addr = c.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

/-- A callee contract preserves caller memory outside `writable`. -/
def CalleeFramePreserving (c : CalleeContract) : Prop :=
  ∀ a0 a1 a2 a3 mem readable writable,
    c.precond a0 a1 a2 a3 mem readable writable →
    memFramePreserved mem (c.specMem a0 a1 a2 a3 mem) writable

/-- Canonical raw `.text` BLAKE3 digests of our 4 independently proved leaf kernels. -/
def fnv1aHashU8DefaultHash      : String := "4aff7e77c88a4e9775a1dee5b0f42f2211a6bebdbf502f668df13ca25c708858"
def bytesEqAvx512DefaultHash    : String := "1686a304de07f40a0ec2e736d7f3aeb2642c7791875d5e1671c5d4d89e23f8f8"
def rfc1071CksumU8DefaultHash   : String := "19d7c52c719b4bbbb35eff4f45f5c3dd0becddec8ef57a212317e7df048f63d6"
def respIndexLfAvx512DefaultHash : String := "1d823bea0ade3006df3d14677a16b532aabc415bcf5746f5aea131cf417a1320"

/-- Narrowed-readable span authorization: every byte in `[base, base + len)` lies inside some
readable range of the caller, and `[base, base + len)` does not wrap 64-bit address space. -/
def spanAuthorized (base len : BitVec 64) (ranges : List MemRange) : Prop :=
  noWrapB (base, len) = true ∧
  (∀ off : Nat, off < len.toNat → inAnyRangeSpanB (base + BitVec.ofNat 64 off) 1 ranges = true)

/-- 1. Exported contract for `fnv1a_hash_u8` (47 B x86_64, read-only, 0 callee stack). -/
def fnv1aHashU8Contract (fnHash : String := fnv1aHashU8DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 2
  precond := fun rdi rsi _ _ _ readable _ =>
    rsi.toNat < 2 ^ 62 ∧ spanAuthorized rdi rsi readable
  specRet := fun rdi rsi _ _ mem =>
    X86_64Fnv1aSem.fnv1aFold mem rdi X86_64Fnv1aSem.fnv1aOffsetBasis X86_64Fnv1aSem.fnv1aPrime rsi.toNat
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 0
  calleeFuel := X86_64Fnv1aSem.fnv1aLinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 _ _
    rw [h0 (by omega), h1 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩

/-- Narrowed-view executor wrapper for `fnv1a_hash_u8`: authorizes ONLY the callee's own
subspan `[(init.rdi, init.rsi)]` (which `spanAuthorized` proves is a subset of caller `readable`). -/
def execFnv1aCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  X86_64Fnv1aSem.execFnv1aAbi bytes [] fuel { init with readable := [(init.rdi, init.rsi)] }

/-- One-shot adapter theorem: `X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines` proves
`fnv1aHashU8Bytes` satisfies `CalleeSound execFnv1aCallee fnv1aHashU8Bytes (fnv1aHashU8Contract h)`! -/
theorem fnv1a_hash_u8_callee_sound (fnHash : String := fnv1aHashU8DefaultHash) :
    CalleeSound execFnv1aCallee X86_64Fnv1aSem.fnv1aHashU8Bytes (fnv1aHashU8Contract fnHash) := by
  intro init writable hpre
  rcases hpre with ⟨hn, hwrap, _⟩
  let init' : MemAbiInitState := { init with readable := [(init.rdi, init.rsi)] }
  have hfnvPre : X86_64Fnv1aSem.fnv1aPrecond init' init.rsi := ⟨rfl, hn, rfl, hwrap⟩
  rcases X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines init' init.rsi hfnvPre with
    ⟨post, hex, hrax, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  have hspec : (evalMemProgramUnbounded X86_64Fnv1aSem.fnv1aNobleProg
      [init'.rdi, init'.rsi, init'.rdx, init'.rcx, init'.r8_0, init'.r9_0] init'.mem0).retVal =
      X86_64Fnv1aSem.fnv1aFold init.mem0 init.rdi X86_64Fnv1aSem.fnv1aOffsetBasis
        X86_64Fnv1aSem.fnv1aPrime init.rsi.toNat := by
    have h := X86_64Fnv1aSem.extractFnv1aProg_sound
      X86_64Fnv1aSem.extractFnv1aProg_fnv1aNobleProg
      init'.rdi init'.rsi [init'.rdx, init'.rcx, init'.r8_0, init'.r9_0] init'.mem0 hn
    exact h.1
  refine ⟨X86_64Fnv1aSem.fnv1aLinearFuel init.rsi.toNat, post, hex, ?_, ?_,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · simpa [fnv1aHashU8Contract] using hrax.trans hspec
  · intro addr; simp [fnv1aHashU8Contract, hmem, init']

theorem fnv1a_frame_preserving (fnHash : String := fnv1aHashU8DefaultHash) :
    CalleeFramePreserving (fnv1aHashU8Contract fnHash) := by
  intro _ _ _ _ m _ _ _
  exact memFramePreserved_refl m _

/-- 2. Exported contract for `bytes_eq_avx512` (134 B AVX-512BW, read-only, 0 callee stack). -/
def bytesEqAvx512Contract (fnHash : String := bytesEqAvx512DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 3
  precond := fun rdi rsi rdx _ _ readable _ =>
    rdx.toNat < 2 ^ 62 ∧ spanAuthorized rdi rdx readable ∧ spanAuthorized rsi rdx readable
  specRet := fun rdi rsi rdx _ mem =>
    if X86_64MemEqSem.specBytesEq mem rdi rsi rdx.toNat then 1#64 else 0#64
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 0
  calleeFuel := X86_64MemEqSem.bytesEqLinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 _
    rw [h0 (by omega), h1 (by omega), h2 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩

private def liftAvx2PostToMemPost (p : Avx2AbiPostState) : MemAbiPostState :=
  { rax := p.rax, rbx := p.rbx, rbp := p.rbp, r12 := p.r12, r13 := p.r13,
    r14 := p.r14, r15 := p.r15, rsp := p.rsp, retPc := p.retPc,
    flags := { zf := none, sf := none, of := none, cf := none }, mem := p.mem }

def execBytesEqCallee (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx), (init.rsi, init.rdx)] },
      ymmInit := fun _ => 0#256,
      zmmHiInit := fun _ => 0#256,
      kInit := fun _ => 0#64 }
  (X86_64MemEqSem.execMemEqAbi bytes writable fuel init').map liftAvx2PostToMemPost

/-- One-shot adapter theorem: `X86_64MemEqSem.bytes_eq_avx512_unbounded_refines` proves
`bytesEqAvx512Bytes` satisfies `CalleeSound execBytesEqCallee bytesEqAvx512Bytes (bytesEqAvx512Contract h)`! -/
theorem bytes_eq_avx512_callee_sound (fnHash : String := bytesEqAvx512DefaultHash) :
    CalleeSound execBytesEqCallee X86_64MemEqSem.bytesEqAvx512Bytes (bytesEqAvx512Contract fnHash) := by
  intro init writable hpre
  rcases hpre with ⟨hn, ⟨hwrapA, _⟩, ⟨hwrapB, _⟩⟩
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx), (init.rsi, init.rdx)] },
      ymmInit := fun _ => 0#256,
      zmmHiInit := fun _ => 0#256,
      kInit := fun _ => 0#64 }
  have hrdx_eq : init'.base.rdx = BitVec.ofNat 64 init.rdx.toNat := by
    simp [init', BitVec.ofNat_toNat]
  have hwrapA' : noWrapB (init.rdi, BitVec.ofNat 64 init.rdx.toNat) = true := by
    simpa [BitVec.ofNat_toNat] using hwrapA
  have hwrapB' : noWrapB (init.rsi, BitVec.ofNat 64 init.rdx.toNat) = true := by
    simpa [BitVec.ofNat_toNat] using hwrapB
  have ha_r : (init.rdi, BitVec.ofNat 64 init.rdx.toNat) ∈ init'.base.readable := by
    simp [init', BitVec.ofNat_toNat]
  have hb_r : (init.rsi, BitVec.ofNat 64 init.rdx.toNat) ∈ init'.base.readable := by
    simp [init', BitVec.ofNat_toNat]
  rcases X86_64MemEqSem.bytes_eq_avx512_unbounded_refines
      (X86_64MemEqSem.bytesEqNobleProg 0) (X86_64MemEqSem.extractBytesEqProg_bytesEqNobleProg 0)
      init.rdi init.rsi init.rdx.toNat hn writable (X86_64MemEqSem.bytesEqLinearFuel init.rdx.toNat)
      (Nat.le_refl _) init' rfl rfl hrdx_eq hwrapA' hwrapB' ha_r hb_r with
    ⟨post, hex, _, hrax, _, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  refine ⟨X86_64MemEqSem.bytesEqLinearFuel init.rdx.toNat, liftAvx2PostToMemPost post, ?_,
    ?_, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · unfold execBytesEqCallee
    dsimp only
    rw [hex]; rfl
  · simpa [liftAvx2PostToMemPost, bytesEqAvx512Contract, init'] using hrax
  · intro addr; simp [liftAvx2PostToMemPost, bytesEqAvx512Contract, hmem, init']

theorem bytesEq_frame_preserving (fnHash : String := bytesEqAvx512DefaultHash) :
    CalleeFramePreserving (bytesEqAvx512Contract fnHash) := by
  intro _ _ _ _ m _ _ _
  exact memFramePreserved_refl m _

/-- 3. Exported contract for `rfc1071_cksum_u8` (215 B x86_64, read-only, 0 callee stack). -/
def rfc1071CksumU8Contract (fnHash : String := rfc1071CksumU8DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 3
  precond := fun rdi rsi rdx _ _ readable _ =>
    rsi.toNat < 2 ^ 30 ∧ rdx.toNat < 2 ^ 32 ∧ spanAuthorized rdi rsi readable
  specRet := fun rdi rsi rdx _ mem =>
    X86_64CksumSem.specRfc1071CksumBv mem rdi rsi.toNat rdx.toNat
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 0
  calleeFuel := X86_64CksumSem.rfc1071LinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 _
    rw [h0 (by omega), h1 (by omega), h2 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩

def execCksumCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  X86_64CksumSem.execCksumAbi bytes fuel { init with readable := [(init.rdi, init.rsi)] }

/-- One-shot adapter theorem: `X86_64CksumSem.rfc1071_cksum_u8_unbounded_spec` proves
`rfc1071CksumBytes` satisfies `CalleeSound execCksumCallee rfc1071CksumBytes (rfc1071CksumU8Contract h)`! -/
theorem rfc1071_cksum_u8_callee_sound (fnHash : String := rfc1071CksumU8DefaultHash) :
    CalleeSound execCksumCallee X86_64CksumSem.rfc1071CksumBytes (rfc1071CksumU8Contract fnHash) := by
  intro init writable hpre
  rcases hpre with ⟨hn, hsum, hwrap, _⟩
  let init' : MemAbiInitState := { init with readable := [(init.rdi, init.rsi)] }
  have hckPre : X86_64CksumSem.rfc1071Precond init' init.rsi init.rdx :=
    ⟨rfl, rfl, hn, hsum, rfl, hwrap⟩
  rcases X86_64CksumSem.rfc1071_cksum_u8_unbounded_spec init' init.rsi init.rdx hckPre with
    ⟨post, hex, hrax, _, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  refine ⟨X86_64CksumSem.rfc1071LinearFuel init.rsi.toNat, post, hex, ?_, ?_,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · simpa [rfc1071CksumU8Contract, init'] using hrax
  · intro addr; simp [rfc1071CksumU8Contract, hmem, init']

theorem rfc1071_frame_preserving (fnHash : String := rfc1071CksumU8DefaultHash) :
    CalleeFramePreserving (rfc1071CksumU8Contract fnHash) := by
  intro _ _ _ _ m _ _ _
  exact memFramePreserved_refl m _

/-- 4. Exported contract for `resp_index_lf_avx512` (191 B AVX-512BW+BMI1/BMI2, 0 callee stack). -/
def respIndexLfAvx512Contract (fnHash : String := respIndexLfAvx512DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 4
  precond := fun rdi rsi rdx rcx _ readable writable =>
    rdx.toNat < 2 ^ 62 ∧
    rcx.toNat < 2 ^ 59 ∧
    spanAuthorized rdi rdx readable ∧
    noWrapB (rsi, rcx <<< 3#64) = true ∧
    rangesDisjointB (rdi, rdx) (rsi, rcx <<< 3#64) = true ∧
    (rsi, rcx <<< 3#64) ∈ writable
  specRet := fun rdi _ rdx rcx mem =>
    BitVec.ofNat 64 (Nat.min (X86_64RespIndexSem.specIndexByte mem rdi rdx.toNat 0x0A#8).length rcx.toNat)
  specMem := fun rdi rsi rdx rcx mem =>
    X86_64RespIndexSem.specRespIndexMem mem rdi rsi rdx.toNat rcx.toNat 0x0A#8
  calleeStackBytes := 0
  calleeFuel := X86_64RespIndexSem.respIndexLinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 h3
    rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩

def execRespIndexCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx)] },
      ymmInit := fun _ => 0#256,
      zmmHiInit := fun _ => 0#256,
      kInit := fun _ => 0#64 }
  (X86_64RespIndexSem.execRespIndexAbi bytes [(init.rsi, init.rcx <<< 3#64)] fuel init').map
    liftAvx2PostToMemPost

theorem resp_index_lf_avx512_callee_sound (fnHash : String := respIndexLfAvx512DefaultHash) :
    CalleeSound execRespIndexCallee X86_64RespIndexSem.respIndexLfAvx512Bytes (respIndexLfAvx512Contract fnHash) := by
  intro init writable hpre
  rcases hpre with ⟨hn, hmax, ⟨hwrapIn, _⟩, hwrapOut, hdisj, _⟩
  let init' : MemAbiInitState := { init with readable := [(init.rdi, init.rdx)] }
  have hrPre : X86_64RespIndexSem.respIndexPrecond init' init.rdx init.rcx :=
    ⟨rfl, rfl, hn, hmax, rfl, hwrapIn, hwrapOut, hdisj⟩
  rcases X86_64RespIndexSem.resp_index_avx512_exec_correct { delim := 0x0A#8 } init'
      (fun _ => 0#512) (fun _ => 0#64) init.rdx init.rcx hrPre with
    ⟨post, hex, hrax, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  refine ⟨X86_64RespIndexSem.respIndexLinearFuel init.rdx.toNat, liftAvx2PostToMemPost post, ?_,
    ?_, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · unfold execRespIndexCallee
    dsimp only
    have hex' : X86_64RespIndexSem.execRespIndexAbi X86_64RespIndexSem.respIndexLfAvx512Bytes
        [(init.rsi, init.rcx <<< 3#64)] (X86_64RespIndexSem.respIndexLinearFuel init.rdx.toNat)
        { base := init', ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 } =
        some post := by
      simpa [X86_64RespIndexSem.respIndexLfAvx512Bytes, X86_64RespIndexSem.respIndexLfParams] using hex
    rw [hex']; rfl
  · simpa [liftAvx2PostToMemPost, respIndexLfAvx512Contract, init'] using hrax
  · intro addr; simp [liftAvx2PostToMemPost, respIndexLfAvx512Contract, hmem, init']

/-! ============================================================================
    SECTION 2: `ScalarCallIR` AST, Pure Functional Semantics & Static Stack Bound
    ============================================================================ -/

inductive ScalarBinOp where
  | add | sub | mul | band | bor | bxor | shl | shr
  | eq  | ne  | ult | ule  | slt | sle
  deriving DecidableEq, Repr

inductive LoadWidth where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

@[simp] def LoadWidth.byteWidth : LoadWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

inductive ScalarCallStmt where
  | nop
  | setConst (dst : Nat) (imm : BitVec 64)
  | copy     (dst src : Nat)
  | binOp    (op : ScalarBinOp) (dst lhs rhs : Nat)
  | load     (w : LoadWidth) (dst base idx : Nat)
  | call     (dst : Nat) (calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | ifNz     (cond : Nat) (thenBody elseBody : ScalarCallStmt)
  | forLoop  (countSlot iterSlot : Nat) (body : ScalarCallStmt)
  | pair     (s1 s2 : ScalarCallStmt)
  deriving DecidableEq, Repr

/-- Build a balanced binary `pair` tree from a statement list (`O(log N)` AST depth!). -/
def seqStmtsFuel : Nat → List ScalarCallStmt → ScalarCallStmt
  | _, [] => .nop
  | _, [s] => s
  | 0, s :: ss => ss.foldl ScalarCallStmt.pair s
  | fuel + 1, ss =>
    let mid := ss.length / 2
    .pair (seqStmtsFuel fuel (ss.take mid)) (seqStmtsFuel fuel (ss.drop mid))

def seqStmts (ss : List ScalarCallStmt) : ScalarCallStmt :=
  seqStmtsFuel 16 ss

structure ScalarCallProg where
  numSlots   : Nat
  frameBytes : Nat
  body       : ScalarCallStmt
  retSlot    : Nat
  deriving DecidableEq, Repr

/-- Exact 64-bit scalar binary operation semantics matching x86_64 hardware (including `cl & 63` shifts). -/
@[simp] def evalScalarBinOp (op : ScalarBinOp) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .band => a &&& b
  | .bor  => a ||| b
  | .bxor => a ^^^ b
  | .shl  => a <<< (b.toNat % 64)
  | .shr  => a >>> (b.toNat % 64)
  | .eq   => if a == b then 1#64 else 0#64
  | .ne   => if a != b then 1#64 else 0#64
  | .ult  => if BitVec.ult a b then 1#64 else 0#64
  | .ule  => if BitVec.ule a b then 1#64 else 0#64
  | .slt  => if BitVec.slt a b then 1#64 else 0#64
  | .sle  => if BitVec.sle a b then 1#64 else 0#64

@[simp] def readLoadWidth (mem : Mem) (addr : BitVec 64) : LoadWidth → BitVec 64
  | .u8  => BitVec.zeroExtend 64 (readU8Bv mem addr)
  | .u16 => BitVec.zeroExtend 64 (readU16 mem addr)
  | .u32 => BitVec.zeroExtend 64 (readU32 mem addr)
  | .u64 => readU64 mem addr

abbrev SlotEnv := Nat → BitVec 64

@[simp] def updateSlot (env : SlotEnv) (s : Nat) (v : BitVec 64) : SlotEnv :=
  fun k => if k == s then v else env k

@[simp] def initSlotEnv (a0 a1 a2 a3 : BitVec 64) : SlotEnv :=
  fun k =>
    match k with
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | _ => 0#64

@[simp] def evalArgAt (env : SlotEnv) (args : List Nat) (i : Nat) : BitVec 64 :=
  match args[i]? with
  | some s => env s
  | none   => 0#64

/-- Pure executable iteration helper for `forLoop`. -/
def evalForIter (step : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem)
    (base : Nat) : Nat → SlotEnv → Mem → SlotEnv × Mem
  | 0, env, mem => (env, mem)
  | k + 1, env, mem =>
    let (env1, mem1) := step (BitVec.ofNat 64 base) env mem
    evalForIter step (base + 1) k env1 mem1

/-- Pure executable compositional semantics of `ScalarCallStmt` against `linkTable`. -/
def evalScalarCallStmt (linkTable : List LinkEntry) :
    ScalarCallStmt → SlotEnv → Mem → SlotEnv × Mem
  | .nop, env, mem => (env, mem)
  | .setConst dst imm, env, mem => (updateSlot env dst imm, mem)
  | .copy dst src, env, mem => (updateSlot env dst (env src), mem)
  | .binOp op dst lhs rhs, env, mem =>
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), mem)
  | .load w dst base idx, env, mem =>
    (updateSlot env dst (readLoadWidth mem (env base + env idx) w), mem)
  | .call dst calleeIdx _ args, env, mem =>
    match linkTable[calleeIdx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 mem),
       e.contract.specMem a0 a1 a2 a3 mem)
    | none => (env, mem)
  | .ifNz cond thenBody elseBody, env, mem =>
    if env cond != 0#64 then
      evalScalarCallStmt linkTable thenBody env mem
    else
      evalScalarCallStmt linkTable elseBody env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
      let (e1, m1) := evalScalarCallStmt linkTable body e m
      (updateSlot e1 iterSlot (i + 1#64), m1)
    evalForIter stepFn 0 cnt env0 mem
  | .pair s1 s2, env, mem =>
    let (env1, mem1) := evalScalarCallStmt linkTable s1 env mem
    evalScalarCallStmt linkTable s2 env1 mem1

/-- Pure executable semantics of a `ScalarCallProg` returning `(retVal, finalMem)`. -/
def evalScalarCallProg (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) : BitVec 64 × Mem :=
  let (env1, mem1) := evalScalarCallStmt linkTable prog.body (initSlotEnv a0 a1 a2 a3) mem
  (env1 prog.retSlot, mem1)

/-- Syntactic check that slot `s` is never written by `stmt`. -/
def slotNotWritten (s : Nat) : ScalarCallStmt → Bool
  | .nop => true
  | .setConst dst _ => dst != s
  | .copy dst _ => dst != s
  | .binOp _ dst _ _ => dst != s
  | .load _ dst _ _ => dst != s
  | .call dst _ _ _ => dst != s
  | .ifNz _ t e => slotNotWritten s t && slotNotWritten s e
  | .forLoop _ iterSlot body => (iterSlot != s) && slotNotWritten s body
  | .pair s1 s2 => slotNotWritten s s1 && slotNotWritten s s2

private theorem evalForIter_preserves {step : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem}
    {s : Nat}
    (hstep : ∀ i env mem, (step i env mem).1 s = env s) :
    ∀ (base k : Nat) (env : SlotEnv) (mem : Mem),
      (evalForIter step base k env mem).1 s = env s := by
  intro base k
  induction k generalizing base with
  | zero => intro env mem; rfl
  | succ k ih =>
    intro env mem
    simp only [evalForIter]
    rw [ih (base + 1) _ _, hstep]

theorem evalScalarCallStmt_preserves_unwritten (linkTable : List LinkEntry)
    (stmt : ScalarCallStmt) (s : Nat) (h : slotNotWritten s stmt = true)
    (env : SlotEnv) (mem : Mem) :
    (evalScalarCallStmt linkTable stmt env mem).1 s = env s := by
  induction stmt generalizing env mem with
  | nop => rfl
  | setConst dst imm =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | copy dst src =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | binOp op dst lhs rhs =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | load w dst base idx =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | call dst cIdx cHash args =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp only [evalScalarCallStmt]
    cases linkTable[cIdx]? with
    | none => rfl
    | some e => simp [updateSlot, Ne.symm h]
  | ifNz cond t e iht ihe =>
    simp only [slotNotWritten, Bool.and_eq_true] at h
    simp only [evalScalarCallStmt]
    split
    · exact iht h.1 env mem
    · exact ihe h.2 env mem
  | forLoop countSlot iterSlot body ihb =>
    simp only [slotNotWritten, Bool.and_eq_true, bne_iff_ne] at h
    simp only [evalScalarCallStmt]
    have hstep : ∀ i e m,
        (let (e1, m1) := evalScalarCallStmt linkTable body e m
         (updateSlot e1 iterSlot (i + 1#64), m1)).1 s = e s := by
      intro i e m
      simp only [updateSlot, beq_iff_eq, Ne.symm h.1, ↓reduceIte]
      exact ihb h.2 e m
    rw [evalForIter_preserves hstep]
    simp [updateSlot, Ne.symm h.1]
  | pair s1 s2 ih1 ih2 =>
    simp only [slotNotWritten, Bool.and_eq_true] at h
    simp only [evalScalarCallStmt]
    rw [ih2 h.2, ih1 h.1]

/-- Compositional runtime safety predicate for `ScalarCallStmt`:
- Every executed `load` lies within `readable`.
- Every executed `call` satisfies the target `CalleeContract.precond`.
- Every executed `forLoop` has bounded trip count `< 2^62`. -/
def ForIterSafe (stepEval : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem)
    (stepSafe : BitVec 64 → SlotEnv → Mem → Prop)
    (base : Nat) : Nat → SlotEnv → Mem → Prop
  | 0, _, _ => True
  | k + 1, env, mem =>
    stepSafe (BitVec.ofNat 64 base) env mem ∧
    let (env1, mem1) := stepEval (BitVec.ofNat 64 base) env mem
    ForIterSafe stepEval stepSafe (base + 1) k env1 mem1

def StmtSafe (linkTable : List LinkEntry) (readable writable : List MemRange) :
    ScalarCallStmt → SlotEnv → Mem → Prop
  | .nop, _, _ => True
  | .setConst _ _, _, _ => True
  | .copy _ _, _, _ => True
  | .binOp _ _ _ _, _, _ => True
  | .load w _ base idx, env, _ =>
    inAnyRangeSpanB (env base + env idx) w.byteWidth readable = true
  | .call _ calleeIdx _ args, env, mem =>
    ∃ e, linkTable[calleeIdx]? = some e ∧
      e.contract.precond
        (evalArgAt env args 0) (evalArgAt env args 1)
        (evalArgAt env args 2) (evalArgAt env args 3)
        mem readable writable
  | .ifNz cond t e, env, mem =>
    if env cond != 0#64 then
      StmtSafe linkTable readable writable t env mem
    else
      StmtSafe linkTable readable writable e env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    (env countSlot).toNat < 2 ^ 62 ∧
    let env0 := updateSlot env iterSlot 0#64
    let stepEval := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
      let (e1, m1) := evalScalarCallStmt linkTable body e m
      (updateSlot e1 iterSlot (i + 1#64), m1)
    let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (m : Mem) =>
      StmtSafe linkTable readable writable body e m
    ForIterSafe stepEval stepSafe 0 (env countSlot).toNat env0 mem
  | .pair s1 s2, env, mem =>
    StmtSafe linkTable readable writable s1 env mem ∧
    let (env1, mem1) := evalScalarCallStmt linkTable s1 env mem
    StmtSafe linkTable readable writable s2 env1 mem1

def ProgSafe (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange) : Prop :=
  StmtSafe linkTable readable writable prog.body (initSlotEnv a0 a1 a2 a3) mem

/-- Frame preservation of `evalScalarCallStmt` whenever all linked callees preserve `writable`. -/
private theorem evalForIter_frame_preserved
    {stepEval : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem}
    {stepSafe : BitVec 64 → SlotEnv → Mem → Prop}
    {writable : List MemRange}
    (hstep : ∀ i e m, stepSafe i e m → memFramePreserved m (stepEval i e m).2 writable) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      ForIterSafe stepEval stepSafe base k e m →
      memFramePreserved m (evalForIter stepEval base k e m).2 writable := by
  intro base k
  induction k generalizing base with
  | zero => intro _ m _; exact memFramePreserved_refl m writable
  | succ k ih =>
    intro e m ⟨hs, hrest⟩
    simp only [evalForIter]
    exact memFramePreserved_trans (hstep _ e m hs) (ih (base + 1) _ _ hrest)

theorem evalScalarCallStmt_frame_preserved (linkTable : List LinkEntry)
    (hcontracts : ∀ e ∈ linkTable, CalleeFramePreserving e.contract)
    (stmt : ScalarCallStmt) (readable writable : List MemRange)
    (env : SlotEnv) (mem : Mem)
    (hsafe : StmtSafe linkTable readable writable stmt env mem) :
    memFramePreserved mem (evalScalarCallStmt linkTable stmt env mem).2 writable := by
  induction stmt generalizing env mem with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ =>
    exact memFramePreserved_refl mem writable
  | call dst cIdx cHash args =>
    rcases hsafe with ⟨e, hget, hpre⟩
    simp only [evalScalarCallStmt, hget]
    exact hcontracts e (List.mem_of_getElem? hget) _ _ _ _ mem readable writable hpre
  | ifNz cond t e iht ihe =>
    simp only [StmtSafe] at hsafe
    simp only [evalScalarCallStmt]
    split at hsafe
    · rename_i hc; simp [hc]; exact iht env mem hsafe
    · rename_i hc; simp [hc]; exact ihe env mem hsafe
  | forLoop countSlot iterSlot body ihb =>
    rcases hsafe with ⟨_, hiter⟩
    simp only [evalScalarCallStmt]
    exact evalForIter_frame_preserved (fun _ e m hs => by
      dsimp only
      exact ihb e m hs) 0 _ _ _ hiter
  | pair s1 s2 ih1 ih2 =>
    rcases hsafe with ⟨hs1, hs2⟩
    simp only [evalScalarCallStmt]
    exact memFramePreserved_trans (ih1 env mem hs1) (ih2 _ _ hs2)

/-- Maximum extra stack bytes required by any `call` reachable inside `stmt`:
each `call` pushes an 8-byte return address plus `entry.contract.calleeStackBytes`. -/
def maxCalleeCallStack (linkTable : List LinkEntry) : ScalarCallStmt → Nat
  | .nop => 0
  | .setConst _ _ => 0
  | .copy _ _ => 0
  | .binOp _ _ _ _ => 0
  | .load _ _ _ _ => 0
  | .call _ calleeIdx _ _ =>
    match linkTable[calleeIdx]? with
    | some e => 8 + e.contract.calleeStackBytes
    | none   => 0
  | .ifNz _ t e => Nat.max (maxCalleeCallStack linkTable t) (maxCalleeCallStack linkTable e)
  | .forLoop _ _ body => maxCalleeCallStack linkTable body
  | .pair s1 s2 => Nat.max (maxCalleeCallStack linkTable s1) (maxCalleeCallStack linkTable s2)

/-- Exact statically computed stack bound (in bytes) of a non-recursive caller DAG:
`8` (saved `rbx`) + `prog.frameBytes` (local slots, 16-byte aligned) + `maxCalleeCallStack`. -/
def staticStackBound (prog : ScalarCallProg) (linkTable : List LinkEntry) : Nat :=
  8 + prog.frameBytes + maxCalleeCallStack linkTable prog.body

/-! ============================================================================
    SECTION 3: Real x86_64 Call + Stack-Frame Operational Semantics
    ============================================================================ -/

/-- Exact little-endian byte encoders/decoders (shared with Rust emitter). -/
@[simp] def u32le (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256) ]

@[simp] def i32le (x : Int) : List UInt8 :=
  u32le (BitVec.ofInt 32 x).toNat

@[simp] def u64le (v : BitVec 64) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256) ]

@[simp] def leBytesToU32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32
    (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

@[simp] def leBytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat +
     b1.toNat * 256 +
     b2.toNat * 65536 +
     b3.toNat * 16777216 +
     b4.toNat * 4294967296 +
     b5.toNat * 1099511627776 +
     b6.toNat * 281474976710656 +
     b7.toNat * 72057594037927936)

private theorem uint8_ofNat_toNat_mod (k : Nat) : (UInt8.ofNat k).toNat = k % 256 := by
  simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]

theorem leBytesToU32_u32le (n : Nat) (hn : n < 2 ^ 32) :
    leBytesToU32
      (UInt8.ofNat (n % 256))
      (UInt8.ofNat ((n / 256) % 256))
      (UInt8.ofNat ((n / 65536) % 256))
      (UInt8.ofNat ((n / 16777216) % 256)) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [leBytesToU32, BitVec.toNat_ofNat, uint8_ofNat_toNat_mod]
  omega

theorem leBytesToU32_i32le_toInt (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    let v := BitVec.ofInt 32 x
    (leBytesToU32
      (UInt8.ofNat (v.toNat % 256))
      (UInt8.ofNat ((v.toNat / 256) % 256))
      (UInt8.ofNat ((v.toNat / 65536) % 256))
      (UInt8.ofNat ((v.toNat / 16777216) % 256))).toInt = x := by
  intro v
  have hv_lt : v.toNat < 2 ^ 32 := v.isLt
  rw [leBytesToU32_u32le v.toNat hv_lt]
  have hvv : BitVec.ofNat 32 v.toNat = v := BitVec.eq_of_toNat_eq (by simp)
  rw [hvv]
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt]
  change x.bmod 4294967296 = x
  rw [Int.bmod]
  have hlo' : -2147483648 ≤ x := hlo
  have hhi' : x < 2147483648 := hhi
  omega

theorem leBytesToU64_u64le (v : BitVec 64) :
    leBytesToU64
      (UInt8.ofNat (v.toNat % 256))
      (UInt8.ofNat ((v.toNat / 256) % 256))
      (UInt8.ofNat ((v.toNat / 65536) % 256))
      (UInt8.ofNat ((v.toNat / 16777216) % 256))
      (UInt8.ofNat ((v.toNat / 4294967296) % 256))
      (UInt8.ofNat ((v.toNat / 1099511627776) % 256))
      (UInt8.ofNat ((v.toNat / 281474976710656) % 256))
      (UInt8.ofNat ((v.toNat / 72057594037927936) % 256)) = v := by
  apply BitVec.eq_of_toNat_eq
  have hv_lt : v.toNat < 2 ^ 64 := v.isLt
  simp only [leBytesToU64, BitVec.toNat_ofNat, uint8_ofNat_toNat_mod]
  omega

/-- Slot register selector for `[rsp + disp32]` loads/stores. -/
inductive SlotReg where
  | rax | rcx | rdx | rsi | rdi
  deriving DecidableEq, Repr

/-- Decoded x86_64 instruction in the compositional call + stack-frame subset. -/
inductive CallLinkInstr where
  | pushRbx
  | popRbx
  | subRspImm32  (imm : Nat)
  | addRspImm32  (imm : Nat)
  | loadSlot     (r : SlotReg) (disp : Nat)
  | storeSlot    (r : SlotReg) (disp : Nat)
  | movabsRax    (imm : BitVec 64)
  | addRaxRcx
  | subRaxRcx
  | imulRaxRcx
  | andRaxRcx
  | orRaxRcx
  | xorRaxRcx
  | shlRaxCl
  | shrRaxCl
  | cmpRaxRcx
  | seteAl
  | setneAl
  | setbAl
  | setbeAl
  | setlAl
  | setleAl
  | movzxRaxAl
  | loadMem      (w : LoadWidth)
  | testRaxRax
  | jeRel32      (disp : BitVec 32)
  | jaeRel32     (disp : BitVec 32)
  | jmpRel32     (disp : BitVec 32)
  | callRel32    (disp : BitVec 32)
  | xorEaxEax
  | incRax
  | ret
  deriving DecidableEq, Repr

private def decodeRexW81 : List UInt8 → Option (CallLinkInstr × Nat)
  | 0xec :: b0 :: b1 :: b2 :: b3 :: _ => some (.subRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat, 7)
  | 0xc4 :: b0 :: b1 :: b2 :: b3 :: _ => some (.addRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat, 7)
  | _ => none

private def decodeRexW8B : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x04 :: 0x0f :: _ => some (.loadMem .u64, 4)
  | _ => none

private def decodeRexW89 : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | _ => none

private def decodeRexW0F : List UInt8 → Option (CallLinkInstr × Nat)
  | 0xaf :: 0xc1 :: _ => some (.imulRaxRcx, 4)
  | 0xb6 :: 0xc0 :: _ => some (.movzxRaxAl, 4)
  | 0xb6 :: 0x04 :: 0x0f :: _ => some (.loadMem .u8, 5)
  | 0xb7 :: 0x04 :: 0x0f :: _ => some (.loadMem .u16, 5)
  | _ => none

private def decodeRexWD3 : List UInt8 → Option (CallLinkInstr × Nat)
  | 0xe0 :: _ => some (.shlRaxCl, 3)
  | 0xe8 :: _ => some (.shrRaxCl, 3)
  | _ => none

/-- Structured first-byte dispatch makes `decodeCallLinkBytes_prefix_mono` O(1) and instant. -/
private def decodeRexW : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x81 :: r => decodeRexW81 r
  | 0x8b :: r => decodeRexW8B r
  | 0x89 :: r => decodeRexW89 r
  | 0x0f :: r => decodeRexW0F r
  | 0xd3 :: r => decodeRexWD3 r
  | 0xb8 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    some (.movabsRax (leBytesToU64 b0 b1 b2 b3 b4 b5 b6 b7), 10)
  | 0x01 :: 0xc8 :: _ => some (.addRaxRcx, 3)
  | 0x29 :: 0xc8 :: _ => some (.subRaxRcx, 3)
  | 0x21 :: 0xc8 :: _ => some (.andRaxRcx, 3)
  | 0x09 :: 0xc8 :: _ => some (.orRaxRcx, 3)
  | 0x31 :: 0xc8 :: _ => some (.xorRaxRcx, 3)
  | 0x39 :: 0xc8 :: _ => some (.cmpRaxRcx, 3)
  | 0x85 :: 0xc0 :: _ => some (.testRaxRax, 3)
  | 0xff :: 0xc0 :: _ => some (.incRax, 3)
  | _ => none

private def decode0F : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x84 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jeRel32 (leBytesToU32 b0 b1 b2 b3), 6)
  | 0x83 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jaeRel32 (leBytesToU32 b0 b1 b2 b3), 6)
  | 0x94 :: 0xc0 :: _ => some (.seteAl, 3)
  | 0x95 :: 0xc0 :: _ => some (.setneAl, 3)
  | 0x92 :: 0xc0 :: _ => some (.setbAl, 3)
  | 0x96 :: 0xc0 :: _ => some (.setbeAl, 3)
  | 0x9c :: 0xc0 :: _ => some (.setlAl, 3)
  | 0x9e :: 0xc0 :: _ => some (.setleAl, 3)
  | _ => none

/-- Exact x86_64 instruction decoder operating directly on raw bytes `code.drop pc`. -/
def decodeCallLinkBytes : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x53 :: _ => some (.pushRbx, 1)
  | 0x5b :: _ => some (.popRbx, 1)
  | 0xc3 :: _ => some (.ret, 1)
  | 0x31 :: 0xc0 :: _ => some (.xorEaxEax, 2)
  | 0x8b :: 0x04 :: 0x0f :: _ => some (.loadMem .u32, 3)
  | 0xe8 :: b0 :: b1 :: b2 :: b3 :: _ =>
    some (.callRel32 (leBytesToU32 b0 b1 b2 b3), 5)
  | 0xe9 :: b0 :: b1 :: b2 :: b3 :: _ =>
    some (.jmpRel32 (leBytesToU32 b0 b1 b2 b3), 5)
  | 0x0f :: rest => decode0F rest
  | 0x48 :: rest => decodeRexW rest
  | _ => none

@[simp] def decodeCallLinkAt (code : List UInt8) (pc : Nat) : Option (CallLinkInstr × Nat) :=
  decodeCallLinkBytes (code.drop pc)

/-- Slice predicate: `code` contains the exact bytes `bs` starting at byte offset `pc`. -/
def hasBytesAt (code : List UInt8) (pc : Nat) (bs : List UInt8) : Prop :=
  code.drop pc = bs ++ code.drop (pc + bs.length)

theorem hasBytesAt_nil (code : List UInt8) (pc : Nat) : hasBytesAt code pc [] := by
  simp [hasBytesAt]

theorem hasBytesAt_append {code : List UInt8} {pc : Nat} {bs1 bs2 : List UInt8} :
    hasBytesAt code pc (bs1 ++ bs2) ↔
    hasBytesAt code pc bs1 ∧ hasBytesAt code (pc + bs1.length) bs2 := by
  unfold hasBytesAt
  constructor
  · intro h
    have h2 : code.drop (pc + bs1.length) = bs2 ++ code.drop (pc + bs1.length + bs2.length) := by
      have hd := congrArg (List.drop bs1.length) h
      rw [List.drop_drop, List.append_assoc, List.drop_left,
          List.length_append, ← Nat.add_assoc] at hd
      exact hd
    refine ⟨?_, h2⟩
    have h1 : code.drop pc = bs1 ++ (bs2 ++ code.drop (pc + bs1.length + bs2.length)) := by
      simpa [List.append_assoc, List.length_append, Nat.add_assoc] using h
    rw [h1, ← h2]
  · rintro ⟨h1, h2⟩
    rw [h1, h2, ← List.append_assoc]
    simp [List.length_append, Nat.add_assoc]

theorem hasBytesAt_append_right {callerBytes rest : List UInt8} {pc : Nat} {bs : List UInt8}
    (h : hasBytesAt callerBytes pc bs) (hle : pc + bs.length ≤ callerBytes.length) :
    hasBytesAt (callerBytes ++ rest) pc bs := by
  unfold hasBytesAt at h ⊢
  rw [List.drop_append_of_le_length (by omega), h, List.append_assoc,
      List.drop_append_of_le_length hle]

/-- Concrete boolean x86_64 status flags for the scalar call-link machine. -/
structure CallFlags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  deriving DecidableEq, Repr

/-- Adversarial caller-saved register + flags havoc applied after every `call rel32`
(System V AMD64: `rcx, rdx, rsi, rdi, r8, r9, r10, r11, flags` are volatile across calls!). -/
structure CallerSavedHavoc where
  rcx   : BitVec 64
  rdx   : BitVec 64
  rsi   : BitVec 64
  rdi   : BitVec 64
  r8    : BitVec 64
  r9    : BitVec 64
  r10   : BitVec 64
  r11   : BitVec 64
  flags : CallFlags

/-- Full x86_64 execution state for compositional `call rel32` + stack-frame callers. -/
structure CallLinkState where
  rax          : BitVec 64
  rcx          : BitVec 64
  rdx          : BitVec 64
  rbx          : BitVec 64
  rsp          : BitVec 64
  rbp          : BitVec 64
  rsi          : BitVec 64
  rdi          : BitVec 64
  r8           : BitVec 64
  r9           : BitVec 64
  r10          : BitVec 64
  r11          : BitVec 64
  r12          : BitVec 64
  r13          : BitVec 64
  r14          : BitVec 64
  r15          : BitVec 64
  flags        : CallFlags
  mem          : Mem
  stackMem     : Mem
  rsp0         : BitVec 64
  stackDepth   : Nat
  stackAlloc   : Nat
  stackLimit   : Nat
  maxStackUsed : Nat
  savedRbx     : List (BitVec 64)
  readable     : List MemRange
  writable     : List MemRange
  pc           : Nat
  halted       : Bool
  retPc        : BitVec 64
  callCount    : Nat

@[simp] def initCallLinkState (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) : CallLinkState :=
  { rax := init.rax0, rcx := init.rcx, rdx := init.rdx, rbx := init.rbx0,
    rsp := init.rsp0, rbp := init.rbp0, rsi := init.rsi, rdi := init.rdi,
    r8 := init.r8_0, r9 := init.r9_0, r10 := init.r10_0, r11 := init.r11_0,
    r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
    flags := { zf := init.zf0.getD false, sf := init.sf0.getD false,
               of := init.of0.getD false, cf := init.cf0.getD false },
    mem := init.mem0,
    stackMem := emptyMem,
    rsp0 := init.rsp0,
    stackDepth := 0,
    stackAlloc := 0,
    stackLimit := stackLimit,
    maxStackUsed := 0,
    savedRbx := [],
    readable := init.readable,
    writable := writable,
    pc := 0,
    halted := false,
    retPc := init.retAddr,
    callCount := 0 }

@[simp] def getSlotReg (st : CallLinkState) : SlotReg → BitVec 64
  | .rax => st.rax
  | .rcx => st.rcx
  | .rdx => st.rdx
  | .rsi => st.rsi
  | .rdi => st.rdi

@[simp] def setSlotReg (st : CallLinkState) (r : SlotReg) (v : BitVec 64) : CallLinkState :=
  match r with
  | .rax => { st with rax := v }
  | .rcx => { st with rcx := v }
  | .rdx => { st with rdx := v }
  | .rsi => { st with rsi := v }
  | .rdi => { st with rdi := v }

@[simp] def cmpFlags64 (a b : BitVec 64) : CallFlags :=
  let diff := a - b
  let aNeg := a.msb
  let bNeg := b.msb
  let dNeg := diff.msb
  { zf := diff == 0#64,
    sf := dNeg,
    of := (aNeg != bNeg) && (aNeg != dNeg),
    cf := BitVec.ult a b }

private theorem cmpFlags64_zf (a b : BitVec 64) :
    (cmpFlags64 a b).zf = (a == b) := by
  simp only [cmpFlags64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by
      intro hz; apply h
      have h1 : (a - b) + b = 0#64 + b := congrArg (· + b) hz
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h1
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem bv64_msb_iff_ge (x : BitVec 64) :
    x.msb = true ↔ 2 ^ 63 ≤ x.toNat := by
  rw [BitVec.msb_eq_decide]
  simp

private theorem bv64_toInt_eq (x : BitVec 64) :
    x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
  rw [BitVec.toInt]
  split <;> split <;> omega

private theorem cmpFlags64_sf_xor_of (a b : BitVec 64) :
    ((cmpFlags64 a b).sf != (cmpFlags64 a b).of) = BitVec.slt a b := by
  simp only [cmpFlags64, BitVec.slt]
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  have ha_iff := bv64_msb_iff_ge a
  have hb_iff := bv64_msb_iff_ge b
  have hd_iff := bv64_msb_iff_ge (a - b)
  rw [bv64_toInt_eq a, bv64_toInt_eq b]
  cases ha : a.msb <;> cases hb : b.msb <;> cases hd : (a - b).msb <;>
    simp only [ha, hb, hd, Bool.bne_false, Bool.bne_true, Bool.false_and, Bool.true_and,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, true_iff, false_iff] at ha_iff hb_iff hd_iff ⊢
  all_goals
    first
    | (symm; rw [decide_eq_true_eq]; split <;> split <;> omega)
    | (symm; rw [decide_eq_false_iff_not]; split <;> split <;> omega)
    | omega

private theorem cmpFlags64_le_signed (a b : BitVec 64) :
    ((cmpFlags64 a b).zf || ((cmpFlags64 a b).sf != (cmpFlags64 a b).of)) = BitVec.sle a b := by
  rw [cmpFlags64_zf, cmpFlags64_sf_xor_of]
  simp only [BitVec.sle, BitVec.slt]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a == b) = false := beq_false_of_ne h
    rw [hne, Bool.false_or]
    have hneq : a.toInt ≠ b.toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
    by_cases hlt : a.toInt < b.toInt
    · simp [hlt, Int.le_of_lt hlt]
    · have hgt : ¬ a.toInt ≤ b.toInt := by omega
      simp [hlt, hgt]

private theorem cmpFlags64_ule (a b : BitVec 64) :
    ((cmpFlags64 a b).cf || (cmpFlags64 a b).zf) = BitVec.ule a b := by
  rw [cmpFlags64_zf]
  simp only [cmpFlags64, BitVec.ult, BitVec.ule]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a == b) = false := beq_false_of_ne h
    rw [hne, Bool.or_false]
    have hneq : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
    by_cases hlt : a.toNat < b.toNat
    · simp [hlt, Nat.le_of_lt hlt]
    · have hgt : ¬ a.toNat ≤ b.toNat := by omega
      simp [hlt, hgt]

/-- Single-step x86_64 transition (compositional abstract-call semantics).
A `call rel32` step is represented as a relation `StepCallLink` because `CalleeContract.precond`
is a general `Prop` (potentially involving universal quantifiers over unbounded spans). -/
inductive StepCallLink (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : CallLinkState → CallLinkState → Prop where
  | pushRbx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.pushRbx, 1))
      (hlim : st.stackDepth + 8 ≤ st.stackLimit) :
      StepCallLink code linkEnv havoc st
        { st with
          rsp := st.rsp - 8#64,
          stackDepth := st.stackDepth + 8,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8),
          savedRbx := st.rbx :: st.savedRbx,
          pc := st.pc + 1 }
  | popRbx {st : CallLinkState} {v : BitVec 64} {rest : List (BitVec 64)}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.popRbx, 1))
      (hsaved : st.savedRbx = v :: rest)
      (halloc : st.stackAlloc = 0)
      (hdepth : 8 ≤ st.stackDepth) :
      StepCallLink code linkEnv havoc st
        { st with
          rbx := v,
          rsp := st.rsp + 8#64,
          stackDepth := st.stackDepth - 8,
          savedRbx := rest,
          pc := st.pc + 1 }
  | subRspImm32 {st : CallLinkState} {imm : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.subRspImm32 imm, 7))
      (hlim : st.stackDepth + imm ≤ st.stackLimit) :
      StepCallLink code linkEnv havoc st
        { st with
          rsp := st.rsp - BitVec.ofNat 64 imm,
          stackDepth := st.stackDepth + imm,
          stackAlloc := st.stackAlloc + imm,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + imm),
          pc := st.pc + 7 }
  | addRspImm32 {st : CallLinkState} {imm : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.addRspImm32 imm, 7))
      (halloc : imm ≤ st.stackAlloc)
      (hdepth : imm ≤ st.stackDepth) :
      StepCallLink code linkEnv havoc st
        { st with
          rsp := st.rsp + BitVec.ofNat 64 imm,
          stackDepth := st.stackDepth - imm,
          stackAlloc := st.stackAlloc - imm,
          pc := st.pc + 7 }
  | loadSlot {st : CallLinkState} {r : SlotReg} {disp : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.loadSlot r disp, 8))
      (hbound : disp + 8 ≤ st.stackAlloc) :
      StepCallLink code linkEnv havoc st
        { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp)) with
          pc := st.pc + 8 }
  | storeSlot {st : CallLinkState} {r : SlotReg} {disp : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.storeSlot r disp, 8))
      (hbound : disp + 8 ≤ st.stackAlloc) :
      StepCallLink code linkEnv havoc st
        { st with
          stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp) (getSlotReg st r),
          pc := st.pc + 8 }
  | movabsRax {st : CallLinkState} {imm : BitVec 64}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.movabsRax imm, 10)) :
      StepCallLink code linkEnv havoc st { st with rax := imm, pc := st.pc + 10 }
  | addRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.addRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax + st.rcx, pc := st.pc + 3 }
  | subRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.subRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax - st.rcx, pc := st.pc + 3 }
  | imulRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.imulRaxRcx, 4)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax * st.rcx, pc := st.pc + 4 }
  | andRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.andRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax &&& st.rcx, pc := st.pc + 3 }
  | orRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.orRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax ||| st.rcx, pc := st.pc + 3 }
  | xorRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.xorRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax ^^^ st.rcx, pc := st.pc + 3 }
  | shlRaxCl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.shlRaxCl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := st.rax <<< (st.rcx.toNat % 64), pc := st.pc + 3 }
  | shrRaxCl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.shrRaxCl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := st.rax >>> (st.rcx.toNat % 64), pc := st.pc + 3 }
  | cmpRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st
        { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }
  | seteAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.seteAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setneAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setneAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if !st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setbAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setbAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.cf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setbeAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setbeAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.cf || st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setlAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setlAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.sf != st.flags.of then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setleAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setleAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.zf || (st.flags.sf != st.flags.of) then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | movzxRaxAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.movzxRaxAl, 4)) :
      StepCallLink code linkEnv havoc st
        { st with rax := st.rax &&& 0xff#64, pc := st.pc + 4 }
  | loadMem {st : CallLinkState} {w : LoadWidth} {ilen : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.loadMem w, ilen))
      (hauth : inAnyRangeSpanB (st.rdi + st.rcx) w.byteWidth st.readable = true) :
      StepCallLink code linkEnv havoc st
        { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) w, pc := st.pc + ilen }
  | testRaxRax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.testRaxRax, 3)) :
      StepCallLink code linkEnv havoc st
        { st with flags := { zf := st.rax == 0#64, sf := st.rax.msb, of := false, cf := false },
                  pc := st.pc + 3 }
  | jeRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.jeRel32 disp, 6))
      (htarget : if st.flags.zf then (st.pc + 6 : Int) + disp.toInt = (nextPc : Int)
                 else nextPc = st.pc + 6) :
      StepCallLink code linkEnv havoc st { st with pc := nextPc }
  | jaeRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.jaeRel32 disp, 6))
      (htarget : if !st.flags.cf then (st.pc + 6 : Int) + disp.toInt = (nextPc : Int)
                 else nextPc = st.pc + 6) :
      StepCallLink code linkEnv havoc st { st with pc := nextPc }
  | jmpRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.jmpRel32 disp, 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (nextPc : Int)) :
      StepCallLink code linkEnv havoc st { st with pc := nextPc }
  | callRel32 {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat} {c : CalleeContract}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hlink : linkEnv (BitVec.ofNat 64 targetOff) = some c)
      (halign : st.rsp.toNat % 16 = 0)
      (hlim : st.stackDepth + 8 + c.calleeStackBytes ≤ st.stackLimit)
      (hpre : c.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable) :
      StepCallLink code linkEnv havoc st
        { st with
          rax := c.specRet st.rdi st.rsi st.rdx st.rcx st.mem,
          mem := c.specMem st.rdi st.rsi st.rdx st.rcx st.mem,
          rcx := (havoc st.callCount).rcx, rdx := (havoc st.callCount).rdx,
          rsi := (havoc st.callCount).rsi, rdi := (havoc st.callCount).rdi,
          r8 := (havoc st.callCount).r8, r9 := (havoc st.callCount).r9,
          r10 := (havoc st.callCount).r10, r11 := (havoc st.callCount).r11,
          flags := (havoc st.callCount).flags,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + c.calleeStackBytes),
          pc := st.pc + 5,
          callCount := st.callCount + 1 }
  | xorEaxEax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.xorEaxEax, 2)) :
      StepCallLink code linkEnv havoc st { st with rax := 0#64, pc := st.pc + 2 }
  | incRax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.incRax, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax + 1#64, pc := st.pc + 3 }
  | ret {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.ret, 1))
      (hdepth : st.stackDepth = 0)
      (halloc : st.stackAlloc = 0)
      (hsaved : st.savedRbx = []) :
      StepCallLink code linkEnv havoc st
        { st with rsp := st.rsp + 8#64, halted := true }

/-- Multi-step execution relation (exact `n`-step trace). -/
inductive ExecCallLink (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecCallLink code linkEnv havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepCallLink code linkEnv havoc s0 s1)
      (h2 : ExecCallLink code linkEnv havoc n s1 s2) :
      ExecCallLink code linkEnv havoc (n + 1) s0 s2

theorem ExecCallLink.trans {code linkEnv havoc n1 n2 s0 s1 s2}
    (h1 : ExecCallLink code linkEnv havoc n1 s0 s1)
    (h2 : ExecCallLink code linkEnv havoc n2 s1 s2) :
    ExecCallLink code linkEnv havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h2)

theorem ExecCallLink.single {code linkEnv havoc s0 s1}
    (h : StepCallLink code linkEnv havoc s0 s1) :
    ExecCallLink code linkEnv havoc 1 s0 s1 :=
  .step h (.zero s1)

/-- Top-level abstract-call refinement statement for a caller binary `callerBytes`. -/
def CallerRefinesAbstract (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (callerBytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (havoc : Nat → CallerSavedHavoc),
    init.rsp0.toNat % 16 = 8 →
    staticStackBound prog linkTable ≤ stackLimit →
    ProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps : Nat) (post : CallLinkState),
      ExecCallLink callerBytes (mkLinkEnv linkTable) havoc steps
        (initCallLinkState init writable stackLimit) post ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable

/-! ============================================================================
    SECTION 4: Concrete Linked Binary Semantics & `compositional_call_link_sound`
    ============================================================================ -/

/-- A concrete separately-certified callee linked into a contiguous `.text` image. -/
structure LinkedCallee where
  targetOff   : Nat
  contract    : CalleeContract
  calleeBytes : List UInt8
  execFn      : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState
  sound       : CalleeSound execFn calleeBytes contract

def LinkedCallee.toLinkEntry (lc : LinkedCallee) : LinkEntry :=
  { targetOff := lc.targetOff, contract := lc.contract }

/-- Every linked callee's exact machine bytes sit at `lc.targetOff` inside `linkedImage`,
and `callerBytes` is a `< 2 GiB` prefix of `linkedImage`. -/
def LinkedImageLayout (callerBytes linkedImage : List UInt8) (callees : List LinkedCallee) : Prop :=
  callerBytes.length < 2 ^ 31 ∧
  (∃ tail, linkedImage = callerBytes ++ tail) ∧
  (∀ lc ∈ callees, hasBytesAt linkedImage lc.targetOff lc.calleeBytes)

/-- Concrete linked-binary step relation: non-`call` instructions fetch and execute directly
from `linkedImage`, while `call rel32` looks up the concrete `LinkedCallee` at `targetOff`,
verifies its exact bytes sit at `linkedImage[targetOff..]`, invokes its REAL concrete machine
executor `lc.execFn lc.calleeBytes`, and resumes the caller at `pc + 5`! -/
inductive StepLinkedBinary (linkedImage : List UInt8) (callees : List LinkedCallee) :
    CallLinkState → CallLinkState → Prop where
  | callerInstr {st st' : CallLinkState} {havoc : Nat → CallerSavedHavoc}
      (hnotCall : ∀ disp, decodeCallLinkAt linkedImage st.pc ≠ some (.callRel32 disp, 5))
      (hstep : StepCallLink linkedImage (fun _ => none) havoc st st') :
      StepLinkedBinary linkedImage callees st st'
  | concreteCall {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat}
      {lc : LinkedCallee} {fuel : Nat} {cPost : MemAbiPostState}
      {hv : CallerSavedHavoc}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt linkedImage st.pc = some (.callRel32 disp, 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hmem_lc : lc ∈ callees)
      (hoff_eq : lc.targetOff = targetOff)
      (hbytes : hasBytesAt linkedImage targetOff lc.calleeBytes)
      (halign : st.rsp.toNat % 16 = 0)
      (hlim : st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit)
      (hpre : lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable)
      (hcalleeExec :
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        lc.execFn lc.calleeBytes st.writable fuel cInit = some cPost ∧
        cPost.rsp = st.rsp ∧
        cPost.retPc = BitVec.ofNat 64 (st.pc + 5)) :
      StepLinkedBinary linkedImage callees st
        { st with
          rax := cPost.rax,
          mem := cPost.mem,
          rbx := cPost.rbx, rbp := cPost.rbp,
          r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
          rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
          r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
          flags := hv.flags,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
          pc := st.pc + 5,
          callCount := st.callCount + 1 }

inductive ExecLinkedBinary (linkedImage : List UInt8) (callees : List LinkedCallee) :
    Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecLinkedBinary linkedImage callees 0 st st
  | step {n : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepLinkedBinary linkedImage callees s0 s1)
      (h2 : ExecLinkedBinary linkedImage callees n s1 s2) :
      ExecLinkedBinary linkedImage callees (n + 1) s0 s2

private theorem decode0F_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decode0F bs = some (ins, n)) :
    decode0F (bs ++ tail) = some (ins, n) := by
  unfold decode0F at h ⊢
  split at h <;> try contradiction
  all_goals
    simp only [List.cons_append]
    exact h

private theorem decodeRexW81_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW81 bs = some (ins, n)) : decodeRexW81 (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW81 at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW8B_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW8B bs = some (ins, n)) : decodeRexW8B (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW8B at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW89_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW89 bs = some (ins, n)) : decodeRexW89 (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW89 at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW0F_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW0F bs = some (ins, n)) : decodeRexW0F (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW0F at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexWD3_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexWD3 bs = some (ins, n)) : decodeRexWD3 (bs ++ tail) = some (ins, n) := by
  unfold decodeRexWD3 at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW bs = some (ins, n)) :
    decodeRexW (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW at h ⊢
  split at h <;> try contradiction
  · simp only [List.cons_append]; exact decodeRexW81_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW8B_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW89_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW0F_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexWD3_prefix_mono h
  all_goals simp only [List.cons_append]; exact h

private theorem decodeCallLinkBytes_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeCallLinkBytes bs = some (ins, n)) :
    decodeCallLinkBytes (bs ++ tail) = some (ins, n) := by
  unfold decodeCallLinkBytes at h ⊢
  split at h <;> try contradiction
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact decode0F_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW_prefix_mono h

private theorem decodeCallLinkAt_append_right {callerBytes tail : List UInt8} {pc : Nat}
    {ins : CallLinkInstr} {n : Nat}
    (h : decodeCallLinkAt callerBytes pc = some (ins, n)) :
    decodeCallLinkAt (callerBytes ++ tail) pc = some (ins, n) := by
  unfold decodeCallLinkAt at h ⊢
  by_cases hle : pc ≤ callerBytes.length
  · rw [List.drop_append_of_le_length hle]
    exact decodeCallLinkBytes_prefix_mono h
  · have hnil : callerBytes.drop pc = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at h
    simp [decodeCallLinkBytes] at h

private theorem find_linkedCallee_of_mkLinkEnv {callees : List LinkedCallee} {targetOff : Nat}
    {c : CalleeContract}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (ht_lt : targetOff < 2 ^ 31)
    (hlink : mkLinkEnv (callees.map LinkedCallee.toLinkEntry) (BitVec.ofNat 64 targetOff) = some c) :
    ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
  unfold mkLinkEnv at hlink
  cases hf : (callees.map LinkedCallee.toLinkEntry).find?
      (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
  | none => rw [hf] at hlink; cases hlink
  | some e =>
    rw [hf] at hlink
    injection hlink with hc
    have hmem_e := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
    subst hlc_eq
    have hlc_lt : lc.targetOff < 2 ^ 31 :=
      (linkTargetsDistinctAux_bound hwf lc.toLinkEntry (List.mem_map_of_mem hlc_mem)).1
    have heq_bv : BitVec.ofNat 64 lc.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
    have hnat : lc.targetOff = targetOff := by
      have := congrArg BitVec.toNat heq_bv
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    exact ⟨lc, hlc_mem, hnat, hc⟩

/-- Two `CallLinkState`s agree if all fields are identical and `mem` is pointwise equal. -/
private def StateExtEq (s1 s2 : CallLinkState) : Prop :=
  s1.rax = s2.rax ∧ s1.rcx = s2.rcx ∧ s1.rdx = s2.rdx ∧ s1.rbx = s2.rbx ∧
  s1.rsp = s2.rsp ∧ s1.rbp = s2.rbp ∧ s1.rsi = s2.rsi ∧ s1.rdi = s2.rdi ∧
  s1.r8 = s2.r8 ∧ s1.r9 = s2.r9 ∧ s1.r10 = s2.r10 ∧ s1.r11 = s2.r11 ∧
  s1.r12 = s2.r12 ∧ s1.r13 = s2.r13 ∧ s1.r14 = s2.r14 ∧ s1.r15 = s2.r15 ∧
  s1.flags = s2.flags ∧ (∀ a, s1.mem a = s2.mem a) ∧ s1.stackMem = s2.stackMem ∧
  s1.rsp0 = s2.rsp0 ∧ s1.stackDepth = s2.stackDepth ∧ s1.stackAlloc = s2.stackAlloc ∧
  s1.stackLimit = s2.stackLimit ∧ s1.maxStackUsed = s2.maxStackUsed ∧
  s1.savedRbx = s2.savedRbx ∧ s1.readable = s2.readable ∧ s1.writable = s2.writable ∧
  s1.pc = s2.pc ∧ s1.halted = s2.halted ∧ s1.retPc = s2.retPc ∧ s1.callCount = s2.callCount

private theorem mem_funext {m1 m2 : Mem} (h : ∀ a, m1 a = m2 a) : m1 = m2 := funext h

private theorem step_lift_abstract_to_linked
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hstep : StepCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    StepLinkedBinary linkedImage callees s0 s1 := by
  rcases hlayout with ⟨hlen_lt, ⟨tail, rfl⟩, hcalleeBytes⟩
  cases hstep with
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeCallLinkAt, hnil, decodeCallLinkBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have ht_lt64 : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        subst hlc_eq
        have hlc_lt : lc.targetOff < 2 ^ 31 :=
          (linkTargetsDistinctAux_bound hwf lc.toLinkEntry (List.mem_map_of_mem hlc_mem)).1
        have heq_bv : BitVec.ofNat 64 lc.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
        have hnat : lc.targetOff = targetOff := by
          have := congrArg BitVec.toNat heq_bv
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ht_lt64] at this
          exact this
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hlc_mem, hlc_off, hlc_c⟩
    subst hlc_c
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    rcases lc.sound cInit s0.writable hpre with
      ⟨fuel, cPost, hexec, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hrsp' : cPost.rsp = s0.rsp := by
      rw [hrsp]; exact BitVec.sub_add_cancel s0.rsp 8#64
    have hmem' : cPost.mem = lc.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem :=
      funext hmem
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    have hbytes_lc : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hlc_off]; exact hcalleeBytes lc hlc_mem
    have hcc := StepLinkedBinary.concreteCall (linkedImage := callerBytes ++ tail) (callees := callees)
      (st := s0) (disp := disp) (targetOff := targetOff) (lc := lc) (fuel := fuel)
      (cPost := cPost) (hv := havoc s0.callCount)
      hrun hdec' htarget hlc_mem hlc_off hbytes_lc halign hlim hpre
      ⟨hexec, hrsp', hret⟩
    simpa [hrax, hmem', hrbx, hrbp, hr12, hr13, hr14, hr15, cInit] using hcc
  | pushRbx hrun hdec hlim =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.pushRbx hrun hdec' hlim)
  | popRbx hrun hdec hsaved halloc hdepth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.popRbx hrun hdec' hsaved halloc hdepth)
  | subRspImm32 hrun hdec hlim =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.subRspImm32 hrun hdec' hlim)
  | addRspImm32 hrun hdec halloc hdepth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.addRspImm32 hrun hdec' halloc hdepth)
  | loadSlot hrun hdec hbound =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.loadSlot hrun hdec' hbound)
  | storeSlot hrun hdec hbound =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.storeSlot hrun hdec' hbound)
  | movabsRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.movabsRax hrun hdec')
  | addRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.addRaxRcx hrun hdec')
  | subRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.subRaxRcx hrun hdec')
  | imulRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.imulRaxRcx hrun hdec')
  | andRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.andRaxRcx hrun hdec')
  | orRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.orRaxRcx hrun hdec')
  | xorRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.xorRaxRcx hrun hdec')
  | shlRaxCl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.shlRaxCl hrun hdec')
  | shrRaxCl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.shrRaxCl hrun hdec')
  | cmpRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.cmpRaxRcx hrun hdec')
  | seteAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.seteAl hrun hdec')
  | setneAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.setneAl hrun hdec')
  | setbAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.setbAl hrun hdec')
  | setbeAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.setbeAl hrun hdec')
  | setlAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.setlAl hrun hdec')
  | setleAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.setleAl hrun hdec')
  | movzxRaxAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.movzxRaxAl hrun hdec')
  | loadMem hrun hdec hauth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.loadMem hrun hdec' hauth)
  | testRaxRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.testRaxRax hrun hdec')
  | jeRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.jeRel32 hrun hdec' htarget)
  | jaeRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.jaeRel32 hrun hdec' htarget)
  | jmpRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.jmpRel32 hrun hdec' htarget)
  | xorEaxEax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.xorEaxEax hrun hdec')
  | incRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.incRax hrun hdec')
  | ret hrun hdec hdepth halloc hsaved =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (havoc := havoc) (fun d heq => by rw [hdec'] at heq; cases heq)
      (.ret hrun hdec' hdepth halloc hsaved)

private theorem exec_lift_abstract_to_linked
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hex : ExecCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n s0 s1) :
    ExecLinkedBinary linkedImage callees n s0 s1 := by
  induction hex with
  | zero st => exact .zero st
  | step hs _ ih =>
    exact .step (step_lift_abstract_to_linked hlayout hwf hs) ih

/-- **Compositional Linking Soundness Theorem (`compositional_call_link_sound`)**:
If:
1. Caller binary `callerBytes` satisfies abstract-call refinement against `callees.map toLinkEntry`
   (which depends ONLY on each callee's exported `CalleeContract` — NEVER unfolding callee bytes!),
2. `linkedImage = callerBytes ++ tail` embeds every concrete `lc.calleeBytes` at `lc.targetOff`,
3. Each `lc` carries its separately certified `lc.sound : CalleeSound`,
then the **concrete linked binary `linkedImage`** refines the composed Noble SSA program
`evalScalarCallProg`, preserves all 6 callee-saved GPRs, restores `rsp = rsp0 + 8`, preserves
caller memory outside `writable`, and obeys the exact `staticStackBound`! -/
theorem compositional_call_link_sound
    (prog : ScalarCallProg)
    (callees : List LinkedCallee)
    (callerBytes linkedImage : List UInt8)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hcaller : CallerRefinesAbstract prog (callees.map LinkedCallee.toLinkEntry) callerBytes)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : staticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hsafe : ProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary linkedImage callees steps (initCallLinkState init writable stackLimit) post ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable := by
  let linkTable := callees.map LinkedCallee.toLinkEntry
  let defaultHavoc : Nat → CallerSavedHavoc := fun _ =>
    { rcx := 0#64, rdx := 0#64, rsi := 0#64, rdi := 0#64,
      r8 := 0#64, r9 := 0#64, r10 := 0#64, r11 := 0#64,
      flags := { zf := false, sf := false, of := false, cf := false } }
  rcases hcaller init writable stackLimit defaultHavoc halign hstack hsafe with
    ⟨steps, post, hex, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hlinked := exec_lift_abstract_to_linked hlayout hwf hex
  have hframe_spec : memFramePreserved init.mem0
      (evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2 writable := by
    unfold evalScalarCallProg
    apply evalScalarCallStmt_frame_preserved linkTable _ prog.body init.readable writable _ init.mem0 hsafe
    intro e he
    rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩
    exact hframes lc hlc
  have hframe_post : memFramePreserved init.mem0 post.mem writable := by
    intro addr hout
    rw [hmem addr]
    exact hframe_spec addr hout
  exact ⟨steps, post, hlinked, hhalt, hrax, hmem, hframe_post,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-! ============================================================================
    SECTION 5: Single-Pass Linear Generic Validator (`validateScalarCallProg`)
    ============================================================================ -/

/-- Non-structure multi-constructor streaming scan results so Lean's kernel uses
`casesOn` (strict WHNF forcing, ZERO primitive-projection thunk chains!) and `nanoda_bin`
checks 4 KB+ callers in O(N) time and O(log N) stack depth on strict 8 MB stack (`ulimit -s 8192`). -/
inductive PopRes where
  | none
  | some (b : UInt8) (cur : List UInt8) (rest : List (List UInt8))
  deriving DecidableEq, Repr

inductive ScanRes where
  | err
  | ok (cur : List UInt8) (rest : List (List UInt8))
  deriving DecidableEq, Repr

inductive ScanResPc where
  | err
  | ok (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat)
  deriving DecidableEq, Repr

def popFromRest : List (List UInt8) → PopRes
  | [] => .none
  | [] :: rs => popFromRest rs
  | (b :: bs) :: rs => .some b bs rs

def consumeBytes : List UInt8 → List UInt8 → List (List UInt8) → ScanRes
  | [], cur, rest => .ok cur rest
  | e :: es, b :: bs, rest =>
    if b == e then consumeBytes es bs rest else .err
  | e :: es, [], rest =>
    match popFromRest rest with
    | .none => .err
    | .some b bs rs => if b == e then consumeBytes es bs rs else .err

def consumeBytesAt (expected : List UInt8) (cur : List UInt8) (rest : List (List UInt8))
    (pc : Nat) : ScanResPc :=
  match consumeBytes expected cur rest with
  | .err => .err
  | .ok cur' rest' =>
    let pc' := pc + expected.length
    if pc' < 2 ^ 31 then .ok cur' rest' pc' else .err

def isEmptyRest : List (List UInt8) → Bool
  | [] => true
  | [] :: rs => isEmptyRest rs
  | (_ :: _) :: _ => false

def isEmptyChunks : List UInt8 → List (List UInt8) → Bool
  | _ :: _, _ => false
  | [], rest => isEmptyRest rest

private theorem isEmptyRest_sound :
    ∀ (rs : List (List UInt8)), isEmptyRest rs = true → rs.flatten = []
  | [], _ => rfl
  | [] :: rs, h => by simpa [List.flatten] using isEmptyRest_sound rs h
  | (_ :: _) :: _, h => by simp [isEmptyRest] at h

private theorem isEmptyChunks_sound (cur : List UInt8) (rest : List (List UInt8))
    (h : isEmptyChunks cur rest = true) : cur ++ rest.flatten = [] := by
  cases cur with
  | nil => simpa using isEmptyRest_sound rest h
  | cons _ _ => simp [isEmptyChunks] at h

private theorem popFromRest_sound :
    ∀ (rest : List (List UInt8)) (b : UInt8) (bs : List UInt8) (rs : List (List UInt8)),
      popFromRest rest = .some b bs rs →
      rest.flatten = b :: (bs ++ rs.flatten)
  | [], _, _, _, h => by simp [popFromRest] at h
  | (b0 :: bs0) :: cs, b, bs, rs, h => by
    simp only [popFromRest, PopRes.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | [] :: cs, b, bs, rs, h => by
    simp only [popFromRest] at h
    simpa [List.flatten] using popFromRest_sound cs b bs rs h

private theorem consumeBytes_sound (expected : List UInt8) :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      consumeBytes expected cur rest = .ok cur' rest' →
      cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  induction expected with
  | nil =>
    intro cur rest cur' rest' h
    simp only [consumeBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons e es ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [consumeBytes] at h
      cases hbeq : (b == e) with
      | false => rw [hbeq] at h; simp at h
      | true =>
        rw [hbeq] at h; simp only [↓reduceIte] at h
        have hbe : b = e := eq_of_beq hbeq
        subst hbe
        have htail := ih bs rest cur' rest' h
        simp only [List.cons_append, htail]
    | nil =>
      simp only [consumeBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        cases hbeq : (b == e) with
        | false => rw [hbeq] at h; simp at h
        | true =>
          rw [hbeq] at h; simp only [↓reduceIte] at h
          have hbe : b = e := eq_of_beq hbeq
          subst hbe
          have hpop := popFromRest_sound rest b bs rs hp
          have htail := ih bs rs cur' rest' h
          simp only [List.nil_append, hpop, htail, List.cons_append]

private theorem consumeBytesAt_sound (expected : List UInt8) (cur : List UInt8)
    (rest : List (List UInt8)) (pc : Nat) (cur' : List UInt8) (rest' : List (List UInt8)) (pc' : Nat)
    (h : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    pc' = pc + expected.length ∧ pc' < 2 ^ 31 ∧
    cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  unfold consumeBytesAt at h
  cases hc : consumeBytes expected cur rest with
  | err => rw [hc] at h; cases h
  | ok c1 r1 =>
    rw [hc] at h
    dsimp only at h
    split at h
    · rename_i hlt
      simp only [ScanResPc.ok.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hlt, consumeBytes_sound expected cur rest c1 r1 hc⟩
    · cases h

/-- Invariant linking a streaming chunk cursor `(cur, rest, pc)` to the flat machine binary `code`. -/
def CursorMatches (code : List UInt8) (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) : Prop :=
  code.drop pc = cur ++ rest.flatten ∧ pc ≤ code.length

private theorem cursorMatches_consumeAt {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    {expected : List UInt8}
    (hm : CursorMatches code cur rest pc)
    (hcon : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧ CursorMatches code cur' rest' pc' ∧
    pc' = pc + expected.length ∧ pc' < 2 ^ 31 := by
  rcases hm with ⟨hdrop, hle⟩
  rcases consumeBytesAt_sound expected cur rest pc cur' rest' pc' hcon with ⟨hpc, hlt, hflat⟩
  have hdrop_eq : code.drop pc = expected ++ (cur' ++ rest'.flatten) := by rw [hdrop, hflat]
  have hdrop' : code.drop pc' = cur' ++ rest'.flatten := by
    have hd := congrArg (List.drop expected.length) hdrop_eq
    rw [List.drop_drop, List.drop_left] at hd
    rw [hpc]; exact hd
  have hle' : pc' ≤ code.length := by
    have hlen := congrArg List.length hdrop_eq
    simp only [List.length_drop, List.length_append] at hlen
    omega
  refine ⟨?_, ⟨hdrop', hle'⟩, hpc, hlt⟩
  unfold hasBytesAt
  rw [hdrop_eq, ← hpc, hdrop']

/-- Exact canonical x86_64 byte emitters (shared byte-for-byte with Rust `nssa_call_emit.rs`). -/
@[simp] def loadSlotBytes (r : SlotReg) (s : Nat) : List UInt8 :=
  let modrm : UInt8 := match r with
    | .rax => 0x84 | .rcx => 0x8c | .rdx => 0x94 | .rsi => 0xb4 | .rdi => 0xbc
  [0x48, 0x8b, modrm, 0x24] ++ u32le (8 * s)

@[simp] def storeSlotBytes (r : SlotReg) (s : Nat) : List UInt8 :=
  let modrm : UInt8 := match r with
    | .rax => 0x84 | .rcx => 0x8c | .rdx => 0x94 | .rsi => 0xb4 | .rdi => 0xbc
  [0x48, 0x89, modrm, 0x24] ++ u32le (8 * s)

@[simp] def prologueBytes (frameBytes : Nat) : List UInt8 :=
  [0x53, 0x48, 0x81, 0xec] ++ u32le frameBytes ++
  storeSlotBytes .rdi 0 ++ storeSlotBytes .rsi 1 ++
  storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3

@[simp] def epilogueBytes (retSlot frameBytes : Nat) : List UInt8 :=
  loadSlotBytes .rax retSlot ++ [0x48, 0x81, 0xc4] ++ u32le frameBytes ++ [0x5b, 0xc3]

@[simp] def binOpCoreBytes : ScalarBinOp → List UInt8
  | .add  => [0x48, 0x01, 0xc8]
  | .sub  => [0x48, 0x29, 0xc8]
  | .mul  => [0x48, 0x0f, 0xaf, 0xc1]
  | .band => [0x48, 0x21, 0xc8]
  | .bor  => [0x48, 0x09, 0xc8]
  | .bxor => [0x48, 0x31, 0xc8]
  | .shl  => [0x48, 0xd3, 0xe0]
  | .shr  => [0x48, 0xd3, 0xe8]
  | .eq   => [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .ne   => [0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .ult  => [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .ule  => [0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .slt  => [0x48, 0x39, 0xc8, 0x0f, 0x9c, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .sle  => [0x48, 0x39, 0xc8, 0x0f, 0x9e, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]

@[simp] def loadCoreBytes : LoadWidth → List UInt8
  | .u8  => [0x48, 0x0f, 0xb6, 0x04, 0x0f]
  | .u16 => [0x48, 0x0f, 0xb7, 0x04, 0x0f]
  | .u32 => [0x8b, 0x04, 0x0f]
  | .u64 => [0x48, 0x8b, 0x04, 0x0f]

def callArgRegs : List SlotReg := [.rdi, .rsi, .rdx, .rcx]

def marshalArgsBytes : List SlotReg → List Nat → List UInt8
  | _, [] => []
  | [], _ => []
  | r :: rs, s :: ss => loadSlotBytes r s ++ marshalArgsBytes rs ss

/-- Exact static byte length of any `ScalarCallStmt`. -/
def stmtByteLen : ScalarCallStmt → Nat
  | .nop => 0
  | .setConst _ _ => 18
  | .copy _ _ => 16
  | .binOp op _ _ _ => 16 + (binOpCoreBytes op).length + 8
  | .load w _ _ _ => 16 + (loadCoreBytes w).length + 8
  | .call _ _ _ args => 8 * args.length + 13
  | .ifNz _ t e => 22 + stmtByteLen t + stmtByteLen e
  | .forLoop _ _ b => 59 + stmtByteLen b
  | .pair s1 s2 => stmtByteLen s1 + stmtByteLen s2

/-- Single-pass linear statement validator over chunk stream (`O(log N)` stack, zero projection thunks). -/
def validateCallArgs (numSlots : Nat) :
    List SlotReg → List Nat → List UInt8 → List (List UInt8) → Nat → ScanResPc
  | _, [], cur, rest, pc => .ok cur rest pc
  | [], _ :: _, _, _, _ => .err
  | r :: rs, s :: ss, cur, rest, pc =>
    if s < numSlots then
      match consumeBytesAt (loadSlotBytes r s) cur rest pc with
      | .ok cur1 rest1 pc1 => validateCallArgs numSlots rs ss cur1 rest1 pc1
      | .err => .err
    else .err

def validateStmt (numSlots : Nat) (linkTable : List LinkEntry) :
    ScalarCallStmt → List UInt8 → List (List UInt8) → Nat → ScanResPc
  | .nop, cur, rest, pc => .ok cur rest pc
  | .setConst dst imm, cur, rest, pc =>
    if dst < numSlots then
      consumeBytesAt ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .copy dst src, cur, rest, pc =>
    if dst < numSlots && src < numSlots then
      consumeBytesAt (loadSlotBytes .rax src ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .binOp op dst lhs rhs, cur, rest, pc =>
    if dst < numSlots && lhs < numSlots && rhs < numSlots then
      consumeBytesAt (loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++
        binOpCoreBytes op ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .load w dst base idx, cur, rest, pc =>
    if dst < numSlots && base < numSlots && idx < numSlots then
      consumeBytesAt (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++
        loadCoreBytes w ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .call dst calleeIdx calleeHash args, cur, rest, pc =>
    if dst < numSlots && args.length ≤ 4 then
      match linkTable[calleeIdx]? with
      | some e =>
        if e.contract.fnHash == calleeHash && e.contract.arity == args.length then
          match validateCallArgs numSlots callArgRegs args cur rest pc with
          | .ok cur1 rest1 pc1 =>
            if pc1 + 5 < 2 ^ 31 then
              let disp : Int := (e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)
              consumeBytesAt ([0xe8] ++ i32le disp ++ storeSlotBytes .rax dst) cur1 rest1 pc1
            else .err
          | .err => .err
        else .err
      | none => .err
    else .err
  | .ifNz cond thenBody elseBody, cur, rest, pc =>
    if cond < numSlots then
      let thenLen := stmtByteLen thenBody
      let elseLen := stmtByteLen elseBody
      if thenLen + 5 < 2 ^ 31 && elseLen < 2 ^ 31 then
        match consumeBytesAt (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (thenLen + 5 : Nat)) cur rest pc with
        | .ok cur1 rest1 pc1 =>
          match validateStmt numSlots linkTable thenBody cur1 rest1 pc1 with
          | .ok cur2 rest2 pc2 =>
            if pc2 == pc1 + thenLen then
              match consumeBytesAt ([0xe9] ++ i32le (elseLen : Nat)) cur2 rest2 pc2 with
              | .ok cur3 rest3 pc3 =>
                match validateStmt numSlots linkTable elseBody cur3 rest3 pc3 with
                | .ok cur4 rest4 pc4 => if pc4 == pc3 + elseLen then .ok cur4 rest4 pc4 else .err
                | .err => .err
              | .err => .err
            else .err
          | .err => .err
        | .err => .err
      else .err
    else .err
  | .forLoop countSlot iterSlot body, cur, rest, pc =>
    if countSlot < numSlots && iterSlot < numSlots &&
       countSlot != iterSlot &&
       slotNotWritten countSlot body && slotNotWritten iterSlot body then
      let bodyLen := stmtByteLen body
      if bodyLen + 49 < 2 ^ 31 then
        let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                   loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                   [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (bodyLen + 24 : Nat)
        match consumeBytesAt hdr cur rest pc with
        | .ok cur1 rest1 pc1 =>
          match validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | .ok cur2 rest2 pc2 =>
            if pc2 == pc1 + bodyLen then
              let backDisp : Int := -((bodyLen + 49 : Nat) : Int)
              let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                           storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le backDisp
              consumeBytesAt latch cur2 rest2 pc2
            else .err
          | .err => .err
        | .err => .err
      else .err
    else .err
  | .pair s1 s2, cur, rest, pc =>
    match validateStmt numSlots linkTable s1 cur rest pc with
    | .ok cur1 rest1 pc1 => validateStmt numSlots linkTable s2 cur1 rest1 pc1
    | .err => .err

/-- **THE ONE Generic Pure-Kernel Validator (`validateScalarCallProg`)**:
Checks ANY unseen `ScalarCallProg` against its BLAKE3-indexed `linkTable` and raw chunked
x86_64 `.text` bytes (`codeChunks`, where `codeChunks.flatten` is the exact flat binary)
in a SINGLE linear O(N) pass with O(log N) stack depth (strict 8 MB `nanoda_bin` safe)! -/
def validateScalarCallProg (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (codeChunks : List (List UInt8)) : Bool :=
  if 4 ≤ prog.numSlots &&
     prog.retSlot < prog.numSlots &&
     prog.frameBytes % 16 == 0 &&
     8 * prog.numSlots ≤ prog.frameBytes &&
     prog.frameBytes < 2 ^ 31 &&
     linkTableWellFormed linkTable then
    match consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | .ok cur1 rest1 pc1 =>
      match validateStmt prog.numSlots linkTable prog.body cur1 rest1 pc1 with
      | .ok cur2 rest2 pc2 =>
        match consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2 with
        | .ok cur3 rest3 _ => isEmptyChunks cur3 rest3
        | .err => false
      | .err => false
    | .err => false
  else false

/-- Canonical reference x86_64 emitter matching `validateScalarCallProg` byte-for-byte
(useful for Lean self-demos and fuzz vector generation; untrusted in PCC!). -/
def emitStmtBytes (linkTable : List LinkEntry) : ScalarCallStmt → Nat → List UInt8
  | .nop, _ => []
  | .setConst dst imm, _ => [0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst
  | .copy dst src, _ => loadSlotBytes .rax src ++ storeSlotBytes .rax dst
  | .binOp op dst lhs rhs, _ =>
    loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++ binOpCoreBytes op ++ storeSlotBytes .rax dst
  | .load w dst base idx, _ =>
    loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadCoreBytes w ++ storeSlotBytes .rax dst
  | .call dst calleeIdx _ args, pc =>
    let argBs := marshalArgsBytes callArgRegs args
    let callPc := pc + argBs.length
    let targetOff := match linkTable[calleeIdx]? with | some e => e.targetOff | none => 0
    let disp : Int := (targetOff : Int) - ((callPc + 5 : Nat) : Int)
    argBs ++ [0xe8] ++ i32le disp ++ storeSlotBytes .rax dst
  | .ifNz cond t e, pc =>
    let thenLen := stmtByteLen t
    let elseLen := stmtByteLen e
    let hdr := loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (thenLen + 5 : Nat)
    let tBs := emitStmtBytes linkTable t (pc + hdr.length)
    let jmpBs := [0xe9] ++ i32le (elseLen : Nat)
    let eBs := emitStmtBytes linkTable e (pc + hdr.length + tBs.length + jmpBs.length)
    hdr ++ tBs ++ jmpBs ++ eBs
  | .forLoop countSlot iterSlot body, pc =>
    let bodyLen := stmtByteLen body
    let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
               loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
               [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (bodyLen + 24 : Nat)
    let bBs := emitStmtBytes linkTable body (pc + hdr.length)
    let backDisp : Int := -((bodyLen + 49 : Nat) : Int)
    let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                 storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le backDisp
    hdr ++ bBs ++ latch
  | .pair s1 s2, pc =>
    let b1 := emitStmtBytes linkTable s1 pc
    b1 ++ emitStmtBytes linkTable s2 (pc + b1.length)

def emitScalarCallProg (prog : ScalarCallProg) (linkTable : List LinkEntry) : List UInt8 :=
  let pro := prologueBytes prog.frameBytes
  let bodyBs := emitStmtBytes linkTable prog.body pro.length
  pro ++ bodyBs ++ epilogueBytes prog.retSlot prog.frameBytes

/-- Split any flat `List UInt8` into `≤ 64`-byte chunks (`(chunkBytes64 bs).flatten = bs`). -/
def chunkBytesAux (n : Nat) : Nat → List UInt8 → List (List UInt8)
  | _, [] => []
  | 0, bs => [bs]
  | fuel + 1, bs => bs.take n :: chunkBytesAux n fuel (bs.drop n)

def chunkBytes64 (bs : List UInt8) : List (List UInt8) :=
  chunkBytesAux 64 (bs.length / 64 + 1) bs

/-! ### Stack-Slot Non-Aliasing & Per-Instruction Execution Helpers -/

/-- Local stack-frame correspondence: every slot `s < numSlots` holds `env s` at `[rsp + 8*s]`. -/
def FrameMatches (numSlots : Nat) (rsp : BitVec 64) (stackMem : Mem) (env : SlotEnv) : Prop :=
  ∀ s : Nat, s < numSlots → readU64 stackMem (rsp + BitVec.ofNat 64 (8 * s)) = env s

private theorem bv64_add_off_ne {rsp : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    rsp + BitVec.ofNat 64 a ≠ rsp + BitVec.ofNat 64 b := by
  intro heq
  have hsub : (rsp + BitVec.ofNat 64 a) - rsp = (rsp + BitVec.ofNat 64 b) - rsp :=
    congrArg (· - rsp) heq
  rw [BitVec.add_comm rsp, BitVec.add_sub_cancel, BitVec.add_comm rsp, BitVec.add_sub_cancel] at hsub
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hne hnat

private theorem writeU8Bv_read_ne (m : Mem) (p q : BitVec 64) (v : BitVec 8) (hne : p ≠ q) :
    writeU8Bv m p v q = m q := by
  unfold writeU8Bv writeU8
  have hf : (q == p) = false := beq_false_of_ne (Ne.symm hne)
  simp [hf]

private theorem writeU64_read_byte_ne (m : Mem) (p q : BitVec 64) (v : BitVec 64)
    (h0 : p + 0#64 ≠ q) (h1 : p + 1#64 ≠ q) (h2 : p + 2#64 ≠ q) (h3 : p + 3#64 ≠ q)
    (h4 : p + 4#64 ≠ q) (h5 : p + 5#64 ≠ q) (h6 : p + 6#64 ≠ q) (h7 : p + 7#64 ≠ q) :
    writeU64 m p v q = m q := by
  unfold writeU64
  rw [writeU8Bv_read_ne _ _ q _ h7, writeU8Bv_read_ne _ _ q _ h6,
      writeU8Bv_read_ne _ _ q _ h5, writeU8Bv_read_ne _ _ q _ h4,
      writeU8Bv_read_ne _ _ q _ h3, writeU8Bv_read_ne _ _ q _ h2,
      writeU8Bv_read_ne _ _ q _ h1, writeU8Bv_read_ne _ _ q _ (by simpa using h0)]

private theorem readU64_writeU64_slot_ne (m : Mem) (rsp : BitVec 64) (s1 s2 : Nat) (v : BitVec 64)
    (h1 : 8 * s1 + 8 < 2 ^ 32) (h2 : 8 * s2 + 8 < 2 ^ 32) (hne : s1 ≠ s2) :
    readU64 (writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v) (rsp + BitVec.ofNat 64 (8 * s2)) =
      readU64 m (rsp + BitVec.ofNat 64 (8 * s2)) := by
  have hbyte : ∀ j : Nat, j < 8 →
      writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) =
      m (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) := by
    intro j hj
    have hne_k : ∀ k : Nat, k < 8 →
        rsp + BitVec.ofNat 64 (8 * s1) + BitVec.ofNat 64 k ≠
        rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j := by
      intro k hk
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bv64_add_off_ne (by omega) (by omega) (by omega)
    exact writeU64_read_byte_ne m _ _ v
      (hne_k 0 (by omega)) (hne_k 1 (by omega)) (hne_k 2 (by omega)) (hne_k 3 (by omega))
      (hne_k 4 (by omega)) (hne_k 5 (by omega)) (hne_k 6 (by omega)) (hne_k 7 (by omega))
  unfold readU64
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega)
  have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega)
  have b7 := hbyte 7 (by omega)
  simp only [BitVec.add_zero] at b0
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

/-- Pure-kernel `readU64 (writeU64 m p v) p = v` with ZERO `bv_decide` native axioms! -/
private theorem readU64_writeU64_same_pure (m : Mem) (p v : BitVec 64) :
    readU64 (writeU64 m p v) p = v := by
  have hne : ∀ (a b : Nat), a < 8 → b < 8 → a ≠ b →
      ((p + BitVec.ofNat 64 a) == (p + BitVec.ofNat 64 b)) = false :=
    fun a b ha hb hab => beq_false_of_ne (bv64_add_off_ne (by omega) (by omega) hab)
  have hne0 : ∀ (b : Nat), 0 < b → b < 8 → (p == (p + BitVec.ofNat 64 b)) = false := by
    intro b hb0 hb8
    simpa [BitVec.add_zero] using hne 0 b (by omega) hb8 (by omega)
  have hb0 : (writeU64 m p v p).toBitVec = BitVec.extractLsb' 0 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne0 7 (by omega) (by omega), hne0 6 (by omega) (by omega), hne0 5 (by omega) (by omega),
      hne0 4 (by omega) (by omega), hne0 3 (by omega) (by omega), hne0 2 (by omega) (by omega),
      hne0 1 (by omega) (by omega), beq_self_eq_true, Bool.cond_false, Bool.cond_true,
      UInt8.toBitVec_ofBitVec]
  have hb1 : (writeU64 m p v (p + 1#64)).toBitVec = BitVec.extractLsb' 8 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 1 7 (by omega) (by omega) (by omega), hne 1 6 (by omega) (by omega) (by omega),
      hne 1 5 (by omega) (by omega) (by omega), hne 1 4 (by omega) (by omega) (by omega),
      hne 1 3 (by omega) (by omega) (by omega), hne 1 2 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb2 : (writeU64 m p v (p + 2#64)).toBitVec = BitVec.extractLsb' 16 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 2 7 (by omega) (by omega) (by omega), hne 2 6 (by omega) (by omega) (by omega),
      hne 2 5 (by omega) (by omega) (by omega), hne 2 4 (by omega) (by omega) (by omega),
      hne 2 3 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb3 : (writeU64 m p v (p + 3#64)).toBitVec = BitVec.extractLsb' 24 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 3 7 (by omega) (by omega) (by omega), hne 3 6 (by omega) (by omega) (by omega),
      hne 3 5 (by omega) (by omega) (by omega), hne 3 4 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb4 : (writeU64 m p v (p + 4#64)).toBitVec = BitVec.extractLsb' 32 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 4 7 (by omega) (by omega) (by omega), hne 4 6 (by omega) (by omega) (by omega),
      hne 4 5 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb5 : (writeU64 m p v (p + 5#64)).toBitVec = BitVec.extractLsb' 40 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 5 7 (by omega) (by omega) (by omega), hne 5 6 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb6 : (writeU64 m p v (p + 6#64)).toBitVec = BitVec.extractLsb' 48 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 6 7 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb7 : (writeU64 m p v (p + 7#64)).toBitVec = BitVec.extractLsb' 56 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      beq_self_eq_true, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  unfold readU64
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, Nat.zero_add]
  have hbyteTerm : ∀ (k : Nat), k < 64 →
      (BitVec.zeroExtend 64 (BitVec.extractLsb' k 8 v) <<< BitVec.ofNat 64 k).getLsbD i =
      if k ≤ i ∧ i < k + 8 then v.getLsbD i else false := by
    intro k hk
    have hlt : k < 2 ^ 64 := by omega
    simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    by_cases hki : k ≤ i ∧ i < k + 8
    · have h1 : decide (i < k) = false := decide_eq_false (by omega)
      have h2 : decide (i - k < 8) = true := decide_eq_true (by omega)
      have h3 : k + (i - k) = i := by omega
      simp [hki, h1, h2, h3, hi]
    · simp only [hki, ↓reduceIte]
      by_cases hlt' : i < k
      · simp [decide_eq_true hlt']
      · have h2 : decide (i - k < 8) = false := decide_eq_false (by omega)
        simp [h2]
  rw [hbyteTerm 8 (by omega), hbyteTerm 16 (by omega), hbyteTerm 24 (by omega),
      hbyteTerm 32 (by omega), hbyteTerm 40 (by omega), hbyteTerm 48 (by omega),
      hbyteTerm 56 (by omega)]
  by_cases h0 : i < 8
  · simp [h0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
      show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp only [h0, decide_false, Bool.false_and, Bool.false_or]
    have hcases : (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases hcases with hc | hc | hc | hc | hc | hc | hc
    · simp [hc, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega]

private theorem frameMatches_update {numSlots : Nat} {rsp : BitVec 64} {stackMem : Mem}
    {env : SlotEnv} {dst : Nat} {v : BitVec 64}
    (hf : FrameMatches numSlots rsp stackMem env)
    (hdst : dst < numSlots) (hbound : 8 * numSlots < 2 ^ 32) :
    FrameMatches numSlots rsp (writeU64 stackMem (rsp + BitVec.ofNat 64 (8 * dst)) v)
      (updateSlot env dst v) := by
  intro s hs
  by_cases heq : s = dst
  · subst heq
    simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
    exact readU64_writeU64_same_pure stackMem (rsp + BitVec.ofNat 64 (8 * s)) v
  · have hne : (s == dst) = false := beq_false_of_ne heq
    simp only [updateSlot, hne, Bool.false_eq_true, ↓reduceIte]
    rw [readU64_writeU64_slot_ne stackMem rsp dst s v (by omega) (by omega) (Ne.symm heq)]
    exact hf s hs

private theorem readU64_emptyMem (addr : BitVec 64) : readU64 emptyMem addr = 0#64 := by
  simp [readU64, emptyMem]

private theorem rsp_aligned_after_prologue (rsp0 : BitVec 64) (frameBytes : Nat)
    (halign : rsp0.toNat % 16 = 8) (hfr : frameBytes % 16 = 0) :
    (rsp0 - 8#64 - BitVec.ofNat 64 frameBytes).toNat % 16 = 0 := by
  have h1 : (rsp0 - 8#64).toNat = (2 ^ 64 - 8 + rsp0.toNat) % 2 ^ 64 := BitVec.toNat_sub rsp0 8#64
  have h2 : (rsp0 - 8#64 - BitVec.ofNat 64 frameBytes).toNat =
      (2 ^ 64 - (BitVec.ofNat 64 frameBytes).toNat + (rsp0 - 8#64).toNat) % 2 ^ 64 :=
    BitVec.toNat_sub (rsp0 - 8#64) (BitVec.ofNat 64 frameBytes)
  have h3 : (BitVec.ofNat 64 frameBytes).toNat = frameBytes % 2 ^ 64 := BitVec.toNat_ofNat frameBytes 64
  have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
  omega

/-- Per-instruction decode lemmas from `hasBytesAt` (factored flat for 8 MB `nanoda_bin` stack!). -/
private theorem decode_loadSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (loadSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeCallLinkAt code pc = some (.loadSlot r (8 * s), 8) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;>
    simp only [loadSlotBytes, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes,
      decodeRexW, decodeRexW8B, hle, hmod]

private theorem decode_storeSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (storeSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeCallLinkAt code pc = some (.storeSlot r (8 * s), 8) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;>
    simp only [storeSlotBytes, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes,
      decodeRexW, decodeRexW89, hle, hmod]

private theorem decode_movabsRax {code : List UInt8} {pc : Nat} {imm : BitVec 64}
    (hb : hasBytesAt code pc ([0x48, 0xb8] ++ u64le imm)) :
    decodeCallLinkAt code pc = some (.movabsRax imm, 10) := by
  unfold decodeCallLinkAt
  rw [hb]
  simp only [u64le, List.cons_append, List.nil_append, decodeCallLinkBytes, decodeRexW,
    leBytesToU64_u64le imm]

private theorem decode_callRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe8] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.callRel32 (BitVec.ofInt 32 x), 5) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, hle, hbv]

private theorem decode_jmpRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe9] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.jmpRel32 (BitVec.ofInt 32 x), 5) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, hle, hbv]

private theorem decode_jeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x84] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.jeRel32 (BitVec.ofInt 32 x), 6) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decode0F, hle, hbv]

private theorem decode_jaeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x83] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.jaeRel32 (BitVec.ofInt 32 x), 6) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decode0F, hle, hbv]

private theorem bv32_ofInt_toInt_exact (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  change x.bmod 4294967296 = x
  rw [Int.bmod]
  have hlo' : -2147483648 ≤ x := hlo
  have hhi' : x < 2147483648 := hhi
  omega

private theorem setcc_movzx_mask (old : BitVec 64) (b : Bool) :
    (((old &&& 0xffffffffffffff00#64) ||| (if b then 1#64 else 0#64)) &&& 0xff#64) =
      (if b then 1#64 else 0#64) := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  have hz : (0xffffffffffffff00#64 &&& 0xff#64) = 0#64 := rfl
  rw [hz, BitVec.and_zero, BitVec.zero_or]
  cases b <;> rfl

private theorem exec_binOpCore {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {op : ScalarBinOp} {st : CallLinkState}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (binOpCoreBytes op)) :
    ∃ steps st',
      ExecCallLink code linkEnv havoc steps st st' ∧
      st'.rax = evalScalarBinOp op st.rax st.rcx ∧
      st'.pc = st.pc + (binOpCoreBytes op).length ∧
      st'.halted = false ∧
      st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
      st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
      st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
      st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackDepth = st.stackDepth ∧ st'.stackAlloc = st.stackAlloc ∧
      st'.stackLimit = st.stackLimit ∧ st'.maxStackUsed = st.maxStackUsed ∧
      st'.savedRbx = st.savedRbx ∧ st'.readable = st.readable ∧
      st'.writable = st.writable ∧ st'.retPc = st.retPc := by
  cases op with
  | add =>
    have hdec : decodeCallLinkAt code st.pc = some (.addRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.addRaxRcx hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sub =>
    have hdec : decodeCallLinkAt code st.pc = some (.subRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.subRaxRcx hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mul =>
    have hdec : decodeCallLinkAt code st.pc = some (.imulRaxRcx, 4) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.imulRaxRcx hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | band =>
    have hdec : decodeCallLinkAt code st.pc = some (.andRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.andRaxRcx hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bor =>
    have hdec : decodeCallLinkAt code st.pc = some (.orRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.orRaxRcx hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bxor =>
    have hdec : decodeCallLinkAt code st.pc = some (.xorRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.xorRaxRcx hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | shl =>
    have hdec : decodeCallLinkAt code st.pc = some (.shlRaxCl, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.shlRaxCl hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | shr =>
    have hdec : decodeCallLinkAt code st.pc = some (.shrRaxCl, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.shrRaxCl hrun hdec), rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | eq =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x94, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.seteAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.seteAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_zf]
  | ne =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x95, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setneAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setneAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_zf, bne]
  | ult =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x92, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setbAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setbAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact setcc_movzx_mask st.rax (BitVec.ult st.rax st.rcx)
  | ule =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x96, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setbeAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setbeAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_ule]
  | slt =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9c, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setlAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setlAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_sf_xor_of]
  | sle =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9e, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setleAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setleAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_le_signed]

private theorem decode_loadCore {code : List UInt8} {pc : Nat} {w : LoadWidth}
    (hb : hasBytesAt code pc (loadCoreBytes w)) :
    decodeCallLinkAt code pc = some (.loadMem w, (loadCoreBytes w).length) := by
  unfold decodeCallLinkAt; rw [hb]
  cases w <;> rfl

/-- Helper for marshalling up to 4 call arguments from stack slots into `rdi, rsi, rdx, rcx`. -/
private theorem exec_validateCallArgs {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {numSlots frameBytes : Nat}
    (hfr_bound : 8 * numSlots ≤ frameBytes) (hfr_lt : frameBytes < 2 ^ 31) :
    ∀ (regs : List SlotReg) (args : List Nat)
      (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat)
      (st : CallLinkState) (env : SlotEnv),
      regs.Nodup →
      CursorMatches code cur rest pc →
      validateCallArgs numSlots regs args cur rest pc = .ok curEnd restEnd pcEnd →
      st.halted = false → st.pc = pc → st.stackAlloc = frameBytes →
      FrameMatches numSlots st.rsp st.stackMem env →
      ∃ steps st',
        ExecCallLink code linkEnv havoc steps st st' ∧
        CursorMatches code curEnd restEnd pcEnd ∧
        st'.pc = pcEnd ∧ st'.halted = false ∧
        (∀ (i : Nat) (r : SlotReg) (s : Nat), regs[i]? = some r → args[i]? = some s → getSlotReg st' r = env s) ∧
        (∀ r, r ∉ regs → getSlotReg st' r = getSlotReg st r) ∧
        st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
        st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
        st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
        st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
        st'.stackDepth = st.stackDepth ∧ st'.stackAlloc = st.stackAlloc ∧
        st'.stackLimit = st.stackLimit ∧ st'.maxStackUsed = st.maxStackUsed ∧
        st'.savedRbx = st.savedRbx ∧ st'.readable = st.readable ∧
        st'.writable = st.writable ∧ st'.retPc = st.retPc := by
  intro regs
  induction regs with
  | nil =>
    intro args cur curEnd rest restEnd pc pcEnd st env _ hm hv hrun hpc halloc hf
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨0, st, .zero st, hm, hpc, hrun,
        fun i r s hr => by simp at hr, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp [validateCallArgs] at hv
  | cons r rs ih =>
    intro args cur curEnd rest restEnd pc pcEnd st env hnodup hm hv hrun hpc halloc hf
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨0, st, .zero st, hm, hpc, hrun,
        fun i _ _ _ ha => by simp at ha, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons s ss =>
      simp only [validateCallArgs] at hv
      split at hv
      · rename_i hs_lt
        cases hcon : consumeBytesAt (loadSlotBytes r s) cur rest pc with
        | err => rw [hcon] at hv; cases hv
        | ok cur1 rest1 pc1 =>
          rw [hcon] at hv
          rcases cursorMatches_consumeAt hm hcon with ⟨hb, hm1, hpc1, _⟩
          have hdec : decodeCallLinkAt code st.pc = some (.loadSlot r (8 * s), 8) := by
            rw [hpc]; exact decode_loadSlot hb (by omega)
          have hstep1 : StepCallLink code linkEnv havoc st
              { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * s))) with
                pc := st.pc + 8 } :=
            .loadSlot hrun hdec (by omega)
          let st1 := { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * s))) with
                       pc := st.pc + 8 }
          have hst1_pc : st1.pc = pc1 := by
            have hlen : (loadSlotBytes r s).length = 8 := by cases r <;> rfl
            simp only [st1, hpc, hpc1, hlen]
          have hst1_run : st1.halted = false := by cases r <;> exact hrun
          have hst1_alloc : st1.stackAlloc = frameBytes := by cases r <;> exact halloc
          have hst1_fm : FrameMatches numSlots st1.rsp st1.stackMem env := by
            cases r <;> exact hf
          have hnodup_rs : rs.Nodup := (List.nodup_cons.mp hnodup).2
          have hr_not_rs : r ∉ rs := (List.nodup_cons.mp hnodup).1
          rcases ih ss cur1 curEnd rest1 restEnd pc1 pcEnd st1 env hnodup_rs hm1 hv hst1_run hst1_pc hst1_alloc hst1_fm with
            ⟨steps2, st', hex2, hmEnd, hpcEnd, hrunEnd, hargs2, hpres2,
             hmem2, hsmem2, hrbx2, hrbp2, hr12_2, hr13_2, hr14_2, hr15_2,
             hrsp2, hrsp0_2, hsd2, hsa2, hsl2, hms2, hsr2, hrd2, hwr2, hret2⟩
          refine ⟨steps2 + 1, st', .step hstep1 hex2, hmEnd, hpcEnd, hrunEnd, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i r' s' hr' hs'
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hr' hs'
              subst hr'; subst hs'
              rw [hpres2 r hr_not_rs]
              have hget_st1 : getSlotReg st1 r = readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * s)) := by
                cases r <;> rfl
              rw [hget_st1, hf s hs_lt]
            | succ j =>
              exact hargs2 j r' s' hr' hs'
          · intro r' hr'_not
            have hne : r' ≠ r := fun heq => hr'_not (heq ▸ List.mem_cons_self ..)
            have hnot_rs : r' ∉ rs := fun hm' => hr'_not (List.mem_cons_of_mem _ hm')
            rw [hpres2 r' hnot_rs]
            cases r <;> cases r' <;> first | exact absurd rfl hne | rfl
          · exact hmem2.trans (by cases r <;> rfl)
          · exact hsmem2.trans (by cases r <;> rfl)
          · exact hrbx2.trans (by cases r <;> rfl)
          · exact hrbp2.trans (by cases r <;> rfl)
          · exact hr12_2.trans (by cases r <;> rfl)
          · exact hr13_2.trans (by cases r <;> rfl)
          · exact hr14_2.trans (by cases r <;> rfl)
          · exact hr15_2.trans (by cases r <;> rfl)
          · exact hrsp2.trans (by cases r <;> rfl)
          · exact hrsp0_2.trans (by cases r <;> rfl)
          · exact hsd2.trans (by cases r <;> rfl)
          · exact hsa2.trans (by cases r <;> rfl)
          · exact hsl2.trans (by cases r <;> rfl)
          · exact hms2.trans (by cases r <;> rfl)
          · exact hsr2.trans (by cases r <;> rfl)
          · exact hrd2.trans (by cases r <;> rfl)
          · exact hwr2.trans (by cases r <;> rfl)
          · exact hret2.trans (by cases r <;> rfl)
      · cases hv

private theorem validateCallArgs_pc (numSlots : Nat) :
    ∀ (regs : List SlotReg) (args : List Nat)
      (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat),
      validateCallArgs numSlots regs args cur rest pc = .ok curEnd restEnd pcEnd →
      pcEnd = pc + 8 * args.length := by
  intro regs
  induction regs with
  | nil =>
    intro args cur curEnd rest restEnd pc pcEnd h
    cases args with
    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h; rcases h with ⟨_, _, rfl⟩; simp
    | cons _ _ => simp [validateCallArgs] at h
  | cons r rs ih =>
    intro args cur curEnd rest restEnd pc pcEnd h
    cases args with
    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h; rcases h with ⟨_, _, rfl⟩; simp
    | cons s ss =>
      simp only [validateCallArgs] at h
      split at h
      · cases hcon : consumeBytesAt (loadSlotBytes r s) cur rest pc with
        | err => rw [hcon] at h; cases h
        | ok cur1 rest1 pc1 =>
          rw [hcon] at h
          have hpc1 := (consumeBytesAt_sound (loadSlotBytes r s) cur rest pc cur1 rest1 pc1 hcon).1
          have hlen : (loadSlotBytes r s).length = 8 := by cases r <;> rfl
          have hpc2 := ih ss cur1 curEnd rest1 restEnd pc1 pcEnd h
          simp only [List.length_cons, hpc2, hpc1, hlen]; omega
      · cases h

private theorem validateStmt_pc_exact (numSlots : Nat) (linkTable : List LinkEntry) :
    ∀ (stmt : ScalarCallStmt) (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat),
      validateStmt numSlots linkTable stmt cur rest pc = .ok curEnd restEnd pcEnd →
      pcEnd = pc + stmtByteLen stmt := by
  intro stmt
  induction stmt with
  | nop =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt, ScanResPc.ok.injEq] at h; rcases h with ⟨_, _, rfl⟩; simp [stmtByteLen]
  | setConst dst imm =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have hlen : ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst).length = 18 := rfl
      simp [stmtByteLen, hpc]
    · cases h
  | copy dst src =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have hlen : (loadSlotBytes .rax src ++ storeSlotBytes .rax dst).length = 16 := rfl
      simp [stmtByteLen, hpc]
    · cases h
  | binOp op dst lhs rhs =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have h1 : (loadSlotBytes .rax lhs).length = 8 := rfl
      have h2 : (loadSlotBytes .rcx rhs).length = 8 := rfl
      have h3 : (storeSlotBytes .rax dst).length = 8 := rfl
      simp only [stmtByteLen, hpc, List.length_append, h1, h2, h3]
    · cases h
  | load w dst base idx =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have h1 : (loadSlotBytes .rdi base).length = 8 := rfl
      have h2 : (loadSlotBytes .rcx idx).length = 8 := rfl
      have h3 : (storeSlotBytes .rax dst).length = 8 := rfl
      simp only [stmtByteLen, hpc, List.length_append, h1, h2, h3]
    · cases h
  | call dst calleeIdx calleeHash args =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · cases hget : linkTable[calleeIdx]? with
      | none => rw [hget] at h; simp at h
      | some e =>
        rw [hget] at h; simp only at h
        by_cases hhc : (e.contract.fnHash == calleeHash && e.contract.arity == args.length) = true
        · simp only [hhc, ↓reduceIte] at h
          cases hma : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [hma] at h; simp at h
          | ok cur1 rest1 pc1 =>
            rw [hma] at h; simp only at h
            by_cases hc1_lt : pc1 + 5 < 2 ^ 31
            · simp only [hc1_lt, ↓reduceIte] at h
              have hpc1 := validateCallArgs_pc numSlots callArgRegs args cur cur1 rest rest1 pc pc1 hma
              have hpc2 := (consumeBytesAt_sound _ cur1 rest1 pc1 curEnd restEnd pcEnd h).1
              have hlen : ([0xe8] ++ i32le ((e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)) ++
                  storeSlotBytes .rax dst).length = 13 := rfl
              rw [hlen] at hpc2
              simp only [stmtByteLen, hpc2, hpc1]
              omega
            · simp only [hc1_lt, ↓reduceIte] at h; cases h
        · simp only [hhc] at h; cases h
    · cases h
  | ifNz cond t e iht ihe =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable t cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · cases h3 : consumeBytesAt _ cur2 rest2 pc2 with
              | err => rw [h3] at h; simp at h
              | ok cur3 rest3 pc3 =>
                rw [h3] at h; dsimp only at h
                cases h4 : validateStmt numSlots linkTable e cur3 rest3 pc3 with
                | err => rw [h4] at h; simp at h
                | ok cur4 rest4 pc4 =>
                  rw [h4] at h; dsimp only at h; split at h
                  · simp only [ScanResPc.ok.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    have hp1 := (consumeBytesAt_sound _ cur rest pc cur1 rest1 pc1 h1).1
                    have hp2 := iht cur1 cur2 rest1 rest2 pc1 pc2 h2
                    have hp3 := (consumeBytesAt_sound _ cur2 rest2 pc2 cur3 rest3 pc3 h3).1
                    have hp4 := ihe cur3 cur4 rest3 rest4 pc3 pc4 h4
                    have hl1 : (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++
                        i32le (stmtByteLen t + 5 : Nat)).length = 17 := rfl
                    have hl3 : ([0xe9] ++ i32le (stmtByteLen e : Nat)).length = 5 := rfl
                    simp only [stmtByteLen, hp4, hp3, hp2, hp1, hl1, hl3]; omega
                  · cases h
            · cases h
      · cases h
    · cases h
  | forLoop countSlot iterSlot body ihb =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · have hp1 := (consumeBytesAt_sound _ cur rest pc cur1 rest1 pc1 h1).1
              have hp2 := ihb cur1 cur2 rest1 rest2 pc1 pc2 h2
              have hp3 := (consumeBytesAt_sound _ cur2 rest2 pc2 curEnd restEnd pcEnd h).1
              have hl1 : ([0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                  loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                  [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (stmtByteLen body + 24 : Nat)).length = 35 := rfl
              have hl3 : (loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                  storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le (-((stmtByteLen body + 49 : Nat) : Int))).length = 24 := rfl
              simp only [stmtByteLen, hp3, hp2, hp1, hl1, hl3]; omega
            · cases h
      · cases h
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h
    cases h1 : validateStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at h; cases h
    | ok cur1 rest1 pc1 =>
      rw [h1] at h
      have hp1 := ih1 cur cur1 rest rest1 pc pc1 h1
      have hp2 := ih2 cur1 curEnd rest1 restEnd pc1 pcEnd h
      simp only [stmtByteLen, hp2, hp1]; omega

private theorem validateStmt_cursor_mono {code : List UInt8} {numSlots : Nat}
    {linkTable : List LinkEntry} :
    ∀ (stmt : ScalarCallStmt) (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat),
      CursorMatches code cur rest pc →
      validateStmt numSlots linkTable stmt cur rest pc = .ok curEnd restEnd pcEnd →
      CursorMatches code curEnd restEnd pcEnd := by
  intro stmt
  induction stmt with
  | nop =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt, ScanResPc.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hm
  | setConst _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | copy _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | binOp _ _ _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | load _ _ _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | call _ calleeIdx calleeHash args =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h; split at h
    · cases hget : linkTable[calleeIdx]? with
      | none => rw [hget] at h; simp at h
      | some e =>
        rw [hget] at h; simp only at h
        by_cases hhc : (e.contract.fnHash == calleeHash && e.contract.arity == args.length) = true
        · simp only [hhc, ↓reduceIte] at h
          cases hma : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [hma] at h; simp at h
          | ok cur1 rest1 pc1 =>
            rw [hma] at h; simp only at h
            by_cases hc1_lt : pc1 + 5 < 2 ^ 31
            · simp only [hc1_lt, ↓reduceIte] at h
              have hm1 : CursorMatches code cur1 rest1 pc1 := by
                have aux : ∀ regs as c0 c0' r0 r0' p0 p0', CursorMatches code c0 r0 p0 →
                    validateCallArgs numSlots regs as c0 r0 p0 = .ok c0' r0' p0' →
                    CursorMatches code c0' r0' p0' := by
                  intro regs
                  induction regs with
                  | nil => intro as c0 c0' r0 r0' p0 p0' hm0 h0; cases as <;> simp_all [validateCallArgs]
                  | cons r rs ih =>
                    intro as c0 c0' r0 r0' p0 p0' hm0 h0
                    cases as with
                    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl, rfl⟩; exact hm0
                    | cons s ss =>
                      simp only [validateCallArgs] at h0; split at h0
                      · cases hc : consumeBytesAt _ c0 r0 p0 with
                        | err => rw [hc] at h0; simp at h0
                        | ok cm rm pm => rw [hc] at h0; exact ih ss cm c0' rm r0' pm p0' (cursorMatches_consumeAt hm0 hc).2.1 h0
                      · cases h0
                exact aux callArgRegs args cur cur1 rest rest1 pc pc1 hm hma
              exact (cursorMatches_consumeAt hm1 h).2.1
            · simp only [hc1_lt, ↓reduceIte] at h; cases h
        · simp only [hhc] at h; cases h
    · cases h
  | ifNz _ t e iht ihe =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable t cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · cases h3 : consumeBytesAt _ cur2 rest2 pc2 with
              | err => rw [h3] at h; simp at h
              | ok cur3 rest3 pc3 =>
                rw [h3] at h; dsimp only at h
                cases h4 : validateStmt numSlots linkTable e cur3 rest3 pc3 with
                | err => rw [h4] at h; simp at h
                | ok cur4 rest4 pc4 =>
                  rw [h4] at h; dsimp only at h; split at h
                  · simp only [ScanResPc.ok.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    exact ihe cur3 cur4 rest3 rest4 pc3 pc4
                      (cursorMatches_consumeAt (iht cur1 cur2 rest1 rest2 pc1 pc2 (cursorMatches_consumeAt hm h1).2.1 h2) h3).2.1 h4
                  · cases h
            · cases h
      · cases h
    · cases h
  | forLoop _ _ body ihb =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · exact (cursorMatches_consumeAt (ihb cur1 cur2 rest1 rest2 pc1 pc2 (cursorMatches_consumeAt hm h1).2.1 h2) h).2.1
            · cases h
      · cases h
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h
    cases h1 : validateStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at h; cases h
    | ok cur1 rest1 pc1 => rw [h1] at h; exact ih2 cur1 curEnd rest1 restEnd pc1 pcEnd (ih1 cur cur1 rest rest1 pc pc1 hm h1) h

/-- Structural preservation bundle for `validateStmt_sound` (keeps statement concise & flat). -/
structure StmtPostInv (numSlots : Nat) (st st' : CallLinkState) (endPc : Nat)
    (env' : SlotEnv) (mem' : Mem) (callStack : Nat) : Prop where
  halted_false : st'.halted = false
  pc_eq        : st'.pc = endPc
  frame        : FrameMatches numSlots st'.rsp st'.stackMem env'
  mem_eq       : st'.mem = mem'
  rbx_eq       : st'.rbx = st.rbx
  rbp_eq       : st'.rbp = st.rbp
  r12_eq       : st'.r12 = st.r12
  r13_eq       : st'.r13 = st.r13
  r14_eq       : st'.r14 = st.r14
  r15_eq       : st'.r15 = st.r15
  rsp_eq       : st'.rsp = st.rsp
  rsp0_eq      : st'.rsp0 = st.rsp0
  depth_eq     : st'.stackDepth = st.stackDepth
  alloc_eq     : st'.stackAlloc = st.stackAlloc
  limit_eq     : st'.stackLimit = st.stackLimit
  saved_eq     : st'.savedRbx = st.savedRbx
  readable_eq  : st'.readable = st.readable
  writable_eq  : st'.writable = st.writable
  retPc_eq     : st'.retPc = st.retPc
  maxStack_le  : st'.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + callStack)

private theorem validateStmt_sound
    {code : List UInt8} {numSlots frameBytes : Nat} {linkTable : List LinkEntry}
    {havoc : Nat → CallerSavedHavoc}
    (hfr_bound : 8 * numSlots ≤ frameBytes)
    (hfr_lt : frameBytes < 2 ^ 31)
    (hwf : linkTableWellFormed linkTable = true) :
    ∀ (stmt : ScalarCallStmt)
      (curStart curEnd : List UInt8) (restStart restEnd : List (List UInt8)) (pcStart pcEnd : Nat)
      (st : CallLinkState) (env : SlotEnv),
      CursorMatches code curStart restStart pcStart →
      validateStmt numSlots linkTable stmt curStart restStart pcStart = .ok curEnd restEnd pcEnd →
      pcEnd < 2 ^ 31 →
      st.halted = false →
      st.pc = pcStart →
      st.rsp.toNat % 16 = 0 →
      st.stackAlloc = frameBytes →
      st.stackDepth + maxCalleeCallStack linkTable stmt ≤ st.stackLimit →
      FrameMatches numSlots st.rsp st.stackMem env →
      StmtSafe linkTable st.readable st.writable stmt env st.mem →
      let res := evalScalarCallStmt linkTable stmt env st.mem
      ∃ steps st',
        ExecCallLink code (mkLinkEnv linkTable) havoc steps st st' ∧
        CursorMatches code curEnd restEnd pcEnd ∧
        StmtPostInv numSlots st st' pcEnd res.1 res.2 (maxCalleeCallStack linkTable stmt) := by
  intro stmt
  induction stmt with
  | nop =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv _ hrun hpc _ _ _ hf _
    simp only [validateStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩
    exact ⟨0, st, .zero st, hm,
      ⟨hrun, hpc, hf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       Nat.le_max_left _ _⟩⟩
  | setConst dst imm =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv _ hrun hpc _ halloc _ hf _
    simp only [validateStmt] at hv
    split at hv
    · rename_i hdst
      rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
      rcases hasBytesAt_append.mp (by simpa [List.append_assoc] using hb :
          hasBytesAt code pcStart (([0x48, 0xb8] ++ u64le imm) ++ storeSlotBytes .rax dst)) with
        ⟨hb1, hb2⟩
      have hd1 : decodeCallLinkAt code st.pc = some (.movabsRax imm, 10) := by
        rw [hpc]; exact decode_movabsRax hb1
      have hlen1 : ([0x48, 0xb8] ++ u64le imm).length = 10 := rfl
      have hd2 : decodeCallLinkAt code (st.pc + 10) = some (.storeSlot .rax (8 * dst), 8) := by
        rw [hpc, ← hlen1]; exact decode_storeSlot hb2 (by omega)
      have hstep := ExecCallLink.step (.movabsRax (linkEnv := mkLinkEnv linkTable) (havoc := havoc) hrun hd1)
        (.single (.storeSlot hrun hd2 (by simp only [halloc]; omega)))
      refine ⟨2, _, hstep, hmEnd,
        ⟨hrun, by simp [hpcEnd, hpc],
         frameMatches_update hf hdst (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩
    · cases hv
  | copy dst src =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv _ hrun hpc _ halloc _ hf _
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
    split at hv
    · rename_i hds
      rcases hds with ⟨hdst, hsrc⟩
      rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
      rcases hasBytesAt_append.mp hb with ⟨hb1, hb2⟩
      have hd1 : decodeCallLinkAt code st.pc = some (.loadSlot .rax (8 * src), 8) := by
        rw [hpc]; exact decode_loadSlot hb1 (by omega)
      have hlen1 : (loadSlotBytes .rax src).length = 8 := rfl
      have hd2 : decodeCallLinkAt code (st.pc + 8) = some (.storeSlot .rax (8 * dst), 8) := by
        rw [hpc, ← hlen1]; exact decode_storeSlot hb2 (by omega)
      have hstep := ExecCallLink.step (.loadSlot (linkEnv := mkLinkEnv linkTable) (havoc := havoc) hrun hd1 (by omega))
        (.single (.storeSlot hrun hd2 (by simp only [setSlotReg, halloc]; omega)))
      have hval : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * src)) = env src := hf src hsrc
      refine ⟨2, _, hstep, hmEnd,
        ⟨hrun, by simp [hpcEnd, hpc], ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩
      simp only [evalScalarCallStmt, getSlotReg, setSlotReg, hval]
      exact frameMatches_update hf hdst (by omega)
    · cases hv
  | binOp op dst lhs rhs =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv _ hrun hpc _ halloc _ hf _
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
    split at hv
    · rename_i hdlr
      rcases hdlr with ⟨⟨hdst, hlhs⟩, hrhs⟩
      rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
      have hb_assoc : hasBytesAt code pcStart
          (loadSlotBytes .rax lhs ++ (loadSlotBytes .rcx rhs ++
            (binOpCoreBytes op ++ storeSlotBytes .rax dst))) := by
        simpa [List.append_assoc] using hb
      rcases hasBytesAt_append.mp hb_assoc with ⟨hb1, hb234⟩
      rcases hasBytesAt_append.mp hb234 with ⟨hb2, hb34⟩
      rcases hasBytesAt_append.mp hb34 with ⟨hb3, hb4⟩
      have hd1 : decodeCallLinkAt code st.pc = some (.loadSlot .rax (8 * lhs), 8) := by
        rw [hpc]; exact decode_loadSlot hb1 (by omega)
      have hlen1 : (loadSlotBytes .rax lhs).length = 8 := rfl
      have hlen2 : (loadSlotBytes .rcx rhs).length = 8 := rfl
      have hd2 : decodeCallLinkAt code (st.pc + 8) = some (.loadSlot .rcx (8 * rhs), 8) := by
        rw [hpc, ← hlen1]; exact decode_loadSlot hb2 (by omega)
      let st1 := { setSlotReg st .rax (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * lhs))) with pc := st.pc + 8 }
      have hstep1 : StepCallLink code (mkLinkEnv linkTable) havoc st st1 :=
        .loadSlot hrun hd1 (by omega)
      have hstep2 : StepCallLink code (mkLinkEnv linkTable) havoc st1 _ :=
        .loadSlot hrun hd2 (by simp only [st1, setSlotReg, halloc]; omega)
      let st2 := { setSlotReg st1 .rcx (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * rhs))) with pc := st.pc + 8 + 8 }
      have hst2_rax : st2.rax = env lhs := hf lhs hlhs
      have hst2_rcx : st2.rcx = env rhs := hf rhs hrhs
      have hb3' : hasBytesAt code st2.pc (binOpCoreBytes op) := by
        simpa [st2, hpc, hlen1, hlen2, Nat.add_assoc] using hb3
      rcases exec_binOpCore (linkEnv := mkLinkEnv linkTable) (havoc := havoc) (st := st2) hrun hb3' with
        ⟨sCore, st3, hexCore, hrax3, hpc3, hrun3, hmem3, hsmem3, hrbx3, hrbp3,
         hr12_3, hr13_3, hr14_3, hr15_3, hrsp3, hrsp0_3, hsd3, hsa3, hsl3, hms3, hsr3, hrd3, hwr3, hret3⟩
      have hd4 : decodeCallLinkAt code st3.pc = some (.storeSlot .rax (8 * dst), 8) := by
        rw [hpc3]
        have hpc_eq : st2.pc + (binOpCoreBytes op).length =
            pcStart + (loadSlotBytes .rax lhs).length + (loadSlotBytes .rcx rhs).length + (binOpCoreBytes op).length := by
          simp [st2, hpc]
        rw [hpc_eq]
        exact decode_storeSlot hb4 (by omega)
      have hstep4 : StepCallLink code (mkLinkEnv linkTable) havoc st3 _ :=
        .storeSlot hrun3 hd4 (by rw [hsa3]; simp only [st2, st1, setSlotReg, halloc]; omega)
      have hexAll : ExecCallLink code (mkLinkEnv linkTable) havoc (2 + (sCore + 1)) st _ :=
        ExecCallLink.trans (ExecCallLink.step hstep1 (.single hstep2))
          (ExecCallLink.trans hexCore (.single hstep4))
      have hlenStore : (storeSlotBytes .rax dst).length = 8 := rfl
      refine ⟨2 + (sCore + 1), _, hexAll, hmEnd,
        ⟨hrun3, ?_, ?_, hmem3, hrbx3, hrbp3, hr12_3, hr13_3, hr14_3, hr15_3, hrsp3, hrsp0_3,
         hsd3, hsa3, hsl3, hsr3, hrd3, hwr3, hret3, by rw [hms3]; exact Nat.le_max_left _ _⟩⟩
      · simp only [hpcEnd, hpc3, st2, hpc, List.length_append, hlen1, hlen2, hlenStore]
        omega
      · simp only [evalScalarCallStmt, getSlotReg, hrax3, hst2_rax, hst2_rcx, hrsp3, hsmem3]
        exact frameMatches_update hf hdst (by omega)
    · cases hv
  | load w dst base idx =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv _ hrun hpc _ halloc _ hf hsafe
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
    split at hv
    · rename_i hdbi
      rcases hdbi with ⟨⟨hdst, hbase⟩, hidx⟩
      rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
      have hb_assoc : hasBytesAt code pcStart
          (loadSlotBytes .rdi base ++ (loadSlotBytes .rcx idx ++
            (loadCoreBytes w ++ storeSlotBytes .rax dst))) := by
        simpa [List.append_assoc] using hb
      rcases hasBytesAt_append.mp hb_assoc with ⟨hb1, hb234⟩
      rcases hasBytesAt_append.mp hb234 with ⟨hb2, hb34⟩
      rcases hasBytesAt_append.mp hb34 with ⟨hb3, hb4⟩
      have hlen1 : (loadSlotBytes .rdi base).length = 8 := rfl
      have hlen2 : (loadSlotBytes .rcx idx).length = 8 := rfl
      have hlen4 : (storeSlotBytes .rax dst).length = 8 := rfl
      have hd1 : decodeCallLinkAt code st.pc = some (.loadSlot .rdi (8 * base), 8) := by
        rw [hpc]; exact decode_loadSlot hb1 (by omega)
      have hd2 : decodeCallLinkAt code (st.pc + 8) = some (.loadSlot .rcx (8 * idx), 8) := by
        rw [hpc, ← hlen1]; exact decode_loadSlot hb2 (by omega)
      have hd3 : decodeCallLinkAt code (st.pc + 8 + 8) = some (.loadMem w, (loadCoreBytes w).length) := by
        have hpc3 : st.pc + 8 + 8 = pcStart + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length := by
          simp [hpc]
        rw [hpc3]; exact decode_loadCore hb3
      have hd4 : decodeCallLinkAt code (st.pc + 8 + 8 + (loadCoreBytes w).length) =
          some (.storeSlot .rax (8 * dst), 8) := by
        have hpc4 : st.pc + 8 + 8 + (loadCoreBytes w).length =
            pcStart + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length + (loadCoreBytes w).length := by
          simp [hpc]
        rw [hpc4]; exact decode_storeSlot hb4 (by omega)
      have hbase_eq : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * base)) = env base := hf base hbase
      have hidx_eq : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * idx)) = env idx := hf idx hidx
      have hauth : inAnyRangeSpanB (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * base)) +
          readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * idx))) w.byteWidth st.readable = true := by
        rw [hbase_eq, hidx_eq]; exact hsafe
      have hstep := ExecCallLink.step (.loadSlot (linkEnv := mkLinkEnv linkTable) (havoc := havoc) hrun hd1 (by omega))
        (ExecCallLink.step (.loadSlot hrun hd2 (by simp only [setSlotReg, halloc]; omega))
          (ExecCallLink.step (.loadMem hrun hd3 hauth)
            (.single (.storeSlot hrun hd4 (by simp only [setSlotReg, halloc]; omega)))))
      refine ⟨4, _, hstep, hmEnd,
        ⟨hrun, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, Nat.le_max_left _ _⟩⟩
      · simp only [hpcEnd, hpc, List.length_append, hlen1, hlen2, hlen4]; omega
      · simp only [evalScalarCallStmt, getSlotReg, setSlotReg, hbase_eq, hidx_eq]
        exact frameMatches_update hf hdst (by omega)
    · cases hv
  | call dst calleeIdx calleeHash args =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
    split at hv
    · rename_i hda
      rcases hda with ⟨hdst, hargs_le⟩
      cases hget : linkTable[calleeIdx]? with
      | none => rw [hget] at hv; simp at hv
      | some e =>
        rw [hget] at hv; simp only at hv
        by_cases hhc : (e.contract.fnHash == calleeHash) = true ∧ (e.contract.arity == args.length) = true
        · simp only [hhc] at hv
          cases hma : validateCallArgs numSlots callArgRegs args curStart restStart pcStart with
          | err => rw [hma] at hv; simp at hv
          | ok cur1 rest1 pc1 =>
            rw [hma] at hv; simp only at hv
            by_cases hc1_lt : pc1 + 5 < 2 ^ 31
            · simp only [hc1_lt, ↓reduceIte] at hv
              have hnodup : callArgRegs.Nodup := by decide
              rcases exec_validateCallArgs (linkEnv := mkLinkEnv linkTable) (havoc := havoc)
                  hfr_bound hfr_lt callArgRegs args curStart cur1 restStart rest1 pcStart pc1 st env hnodup hm hma hrun hpc halloc hf with
                ⟨sArgs, st1, hexArgs, hm1, hpc1, hrun1, hargVals, _,
                 hmem1, hsmem1, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1,
                 hrsp1, hrsp0_1, hsd1, hsa1, hsl1, hms1, hsr1, hrd1, hwr1, hret1⟩
              rcases cursorMatches_consumeAt hm1 hv with ⟨hbRest, hmEnd, hpcEnd, _⟩
              let dispInt : Int := (e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)
              have hbRest_assoc : hasBytesAt code pc1 (([0xe8] ++ i32le dispInt) ++ storeSlotBytes .rax dst) := by
                simpa [dispInt, List.append_assoc] using hbRest
              rcases hasBytesAt_append.mp hbRest_assoc with ⟨hbCall, hbStore⟩
              have hdCall : decodeCallLinkAt code st1.pc = some (.callRel32 (BitVec.ofInt 32 dispInt), 5) := by
                rw [hpc1]; exact decode_callRel32 hbCall
              have hlenCall : ([0xe8] ++ i32le dispInt).length = 5 := rfl
              have hdStore : decodeCallLinkAt code (st1.pc + 5) = some (.storeSlot .rax (8 * dst), 8) := by
                rw [hpc1, ← hlenCall]; exact decode_storeSlot hbStore (by omega)
              have he_lt : e.targetOff < 2 ^ 31 := (linkTableWellFormed_entry hwf hget).1
              have hdisp_exact : (BitVec.ofInt 32 dispInt).toInt = dispInt :=
                bv32_ofInt_toInt_exact dispInt (by simp [dispInt]; omega) (by simp [dispInt]; omega)
              have htarget : (st1.pc + 5 : Int) + (BitVec.ofInt 32 dispInt).toInt = (e.targetOff : Int) := by
                rw [hdisp_exact, hpc1]; simp [dispInt]; omega
              have hlink : mkLinkEnv linkTable (BitVec.ofNat 64 e.targetOff) = some e.contract :=
                mkLinkEnv_getElem hwf hget
              rcases hsafe with ⟨e', hget', hpre_eval⟩
              rw [hget] at hget'
              injection hget' with heq_e
              subst heq_e
              simp only [beq_iff_eq] at hhc
              have harity : e.contract.arity = args.length := hhc.2
              have harg_eq : ∀ i, i < e.contract.arity →
                  (match i with | 0 => st1.rdi | 1 => st1.rsi | 2 => st1.rdx | _ => st1.rcx) =
                  evalArgAt env args i := by
                intro i hi
                have hi_len : i < args.length := by omega
                have hs_some : ∃ s, args[i]? = some s := by
                  exact ⟨args[i]'hi_len, List.getElem?_eq_getElem hi_len⟩
                rcases hs_some with ⟨s, hs⟩
                simp only [evalArgAt, hs]
                match i with
                | 0 => exact hargVals 0 .rdi s rfl hs
                | 1 => exact hargVals 1 .rsi s rfl hs
                | 2 => exact hargVals 2 .rdx s rfl hs
                | 3 => exact hargVals 3 .rcx s rfl hs
                | k + 4 => omega
              have h_ar := e.contract.arity_ok
                st1.rdi st1.rsi st1.rdx st1.rcx
                (evalArgAt env args 0) (evalArgAt env args 1)
                (evalArgAt env args 2) (evalArgAt env args 3)
                st1.mem st1.readable st1.writable
                (fun h => harg_eq 0 h) (fun h => harg_eq 1 h)
                (fun h => harg_eq 2 h) (fun h => harg_eq 3 h)
              have hpre1 : e.contract.precond st1.rdi st1.rsi st1.rdx st1.rcx
                  st1.mem st1.readable st1.writable := by
                rw [h_ar.1, hmem1, hrd1, hwr1]
                exact hpre_eval
              have halign1 : st1.rsp.toNat % 16 = 0 := by rw [hrsp1]; exact halign
              have hlim1 : st1.stackDepth + 8 + e.contract.calleeStackBytes ≤ st1.stackLimit := by
                rw [hsd1, hsl1]
                simp only [maxCalleeCallStack, hget] at hstack
                omega
              let st2 : CallLinkState :=
                { st1 with
                  rax := e.contract.specRet st1.rdi st1.rsi st1.rdx st1.rcx st1.mem,
                  mem := e.contract.specMem st1.rdi st1.rsi st1.rdx st1.rcx st1.mem,
                  rcx := (havoc st1.callCount).rcx, rdx := (havoc st1.callCount).rdx,
                  rsi := (havoc st1.callCount).rsi, rdi := (havoc st1.callCount).rdi,
                  r8 := (havoc st1.callCount).r8, r9 := (havoc st1.callCount).r9,
                  r10 := (havoc st1.callCount).r10, r11 := (havoc st1.callCount).r11,
                  flags := (havoc st1.callCount).flags,
                  maxStackUsed := Nat.max st1.maxStackUsed (st1.stackDepth + 8 + e.contract.calleeStackBytes),
                  pc := st1.pc + 5,
                  callCount := st1.callCount + 1 }
              have hstepCall : StepCallLink code (mkLinkEnv linkTable) havoc st1 st2 :=
                .callRel32 hrun1 hdCall htarget hlink halign1 hlim1 hpre1
              have hstepStore : StepCallLink code (mkLinkEnv linkTable) havoc st2 _ :=
                .storeSlot hrun1 hdStore (by simp only [st2, hsa1]; omega)
              have hexAll := ExecCallLink.trans hexArgs
                (ExecCallLink.step hstepCall (.single hstepStore))
              have hpcEnd' : pcEnd = pc1 + 13 := by
                have hlen : ([0xe8] ++ i32le ((e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)) ++
                  storeSlotBytes .rax dst).length = 13 := rfl
                simpa [hlen] using hpcEnd
              refine ⟨sArgs + 2, _, hexAll, hmEnd,
                ⟨hrun1, ?_, ?_, ?_, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1,
                 hrsp1, hrsp0_1, hsd1, hsa1, hsl1, hsr1, hrd1, hwr1, hret1, ?_⟩⟩
              · simp only [st2, hpcEnd', hpc1]
              · simp only [st2, evalScalarCallStmt, hget, getSlotReg, hrsp1, hsmem1]
                rw [h_ar.2.1, hmem1]
                exact frameMatches_update hf hdst (by omega)
              · simp only [st2, evalScalarCallStmt, hget]
                rw [h_ar.2.2, hmem1]
              · simp only [st2, maxCalleeCallStack, hget, hms1, hsd1, Nat.add_assoc]
                exact Nat.le_refl _
            · simp only [hc1_lt, ↓reduceIte] at hv; cases hv
        · simp only [hhc, ↓reduceIte] at hv; cases hv
    · cases hv
  | ifNz cond thenBody elseBody iht ihe =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
    split at hv
    · rename_i hcond
      split at hv
      · rename_i hlens
        rcases hlens with ⟨htlen_lt, helen_lt⟩
        cases h1 : consumeBytesAt _ curStart restStart pcStart with
        | err => rw [h1] at hv; simp at hv
        | ok cur1 rest1 pc1 =>
          rw [h1] at hv; dsimp only at hv
          cases h2 : validateStmt numSlots linkTable thenBody cur1 rest1 pc1 with
          | err => rw [h2] at hv; simp at hv
          | ok cur2 rest2 pc2 =>
            rw [h2] at hv; dsimp only at hv
            split at hv
            · rename_i hc2_eq
              simp only [beq_iff_eq] at hc2_eq
              cases h3 : consumeBytesAt _ cur2 rest2 pc2 with
              | err => rw [h3] at hv; simp at hv
              | ok cur3 rest3 pc3 =>
                rw [h3] at hv; dsimp only at hv
                cases h4 : validateStmt numSlots linkTable elseBody cur3 rest3 pc3 with
                | err => rw [h4] at hv; simp at hv
                | ok cur4 rest4 pc4 =>
                  rw [h4] at hv; dsimp only at hv
                  split at hv
                  · rename_i hc4_eq
                    simp only [beq_iff_eq] at hc4_eq
                    simp only [ScanResPc.ok.injEq] at hv
                    rcases hv with ⟨rfl, rfl, rfl⟩
                    rcases cursorMatches_consumeAt hm h1 with ⟨hbHdr, hm1, hpc1, _⟩
                    have hm2 : CursorMatches code cur2 rest2 pc2 := validateStmt_cursor_mono thenBody cur1 cur2 rest1 rest2 pc1 pc2 hm1 h2
                    rcases cursorMatches_consumeAt hm2 h3 with ⟨hbJmp, hm3, hpc3, _⟩
                    have hm4 : CursorMatches code cur4 rest4 pc4 := validateStmt_cursor_mono elseBody cur3 cur4 rest3 rest4 pc3 pc4 hm3 h4
                    have hbHdr' : hasBytesAt code pcStart
                        (loadSlotBytes .rax cond ++ ([0x48, 0x85, 0xc0] ++ ([0x0f, 0x84] ++ i32le (stmtByteLen thenBody + 5 : Nat)))) := by
                      simpa [List.append_assoc] using hbHdr
                    rcases hasBytesAt_append.mp hbHdr' with ⟨hbLd, hbTestJe⟩
                    rcases hasBytesAt_append.mp hbTestJe with ⟨hbTest, hbJe⟩
                    have hdLd : decodeCallLinkAt code st.pc = some (.loadSlot .rax (8 * cond), 8) := by
                      rw [hpc]; exact decode_loadSlot hbLd (by omega)
                    have hlenLd : (loadSlotBytes .rax cond).length = 8 := rfl
                    have hdTest : decodeCallLinkAt code (st.pc + 8) = some (.testRaxRax, 3) := by
                      unfold decodeCallLinkAt; rw [hpc, ← hlenLd, hbTest]; rfl
                    have hdJe : decodeCallLinkAt code (st.pc + 8 + 3) =
                        some (.jeRel32 (BitVec.ofInt 32 (stmtByteLen thenBody + 5 : Nat)), 6) := by
                      rw [hpc, ← hlenLd]; exact decode_jeRel32 hbJe
                    have hlenHdr : (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++
                        i32le (stmtByteLen thenBody + 5 : Nat)).length = 17 := rfl
                    have hlenJmp : ([0xe9] ++ i32le (stmtByteLen elseBody : Nat)).length = 5 := rfl
                    have hcond_val : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * cond)) = env cond :=
                      hf cond hcond
                    let stL : CallLinkState :=
                      { setSlotReg st .rax (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * cond))) with pc := st.pc + 8 }
                    let stT : CallLinkState :=
                      { stL with flags := { zf := stL.rax == 0#64, sf := stL.rax.msb, of := false, cf := false },
                                 pc := st.pc + 8 + 3 }
                    have hstepLd : StepCallLink code (mkLinkEnv linkTable) havoc st stL :=
                      .loadSlot hrun hdLd (by omega)
                    have hstepTest : StepCallLink code (mkLinkEnv linkTable) havoc stL stT :=
                      .testRaxRax hrun hdTest
                    by_cases hnz : (env cond != 0#64) = true
                    · -- THEN branch taken (zf = false)
                      have hzf : (env cond == 0#64) = false := by
                        simp only [bne, Bool.not_eq_true'] at hnz; exact hnz
                      let stJ : CallLinkState := { stT with pc := pc1 }
                      have hstepJe : StepCallLink code (mkLinkEnv linkTable) havoc stT stJ :=
                        .jeRel32 hrun hdJe (nextPc := pc1) (by
                          simp only [stT, stL, setSlotReg, hcond_val, hzf, Bool.false_eq_true, ↓reduceIte,
                            hpc1, hpc, hlenHdr])
                      have hexPre : ExecCallLink code (mkLinkEnv linkTable) havoc 3 st stJ :=
                        ExecCallLink.step hstepLd (ExecCallLink.step hstepTest (.single hstepJe))
                      have hst_lim_t : stJ.stackDepth + maxCalleeCallStack linkTable thenBody ≤ stJ.stackLimit :=
                        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hstack
                      have hsafe_t : StmtSafe linkTable stJ.readable stJ.writable thenBody env stJ.mem := by
                        simpa [StmtSafe, hnz, stJ, stT, stL] using hsafe
                      have hc2_lt : pc2 < 2 ^ 31 := by omega
                      rcases iht cur1 cur2 rest1 rest2 pc1 pc2 stJ env hm1 h2 hc2_lt hrun rfl halign halloc hst_lim_t hf hsafe_t with
                        ⟨sThen, st2, hexThen, _, hinv2⟩
                      have hdJmp : decodeCallLinkAt code st2.pc =
                          some (.jmpRel32 (BitVec.ofInt 32 (stmtByteLen elseBody : Nat)), 5) := by
                        rw [hinv2.pc_eq]; exact decode_jmpRel32 hbJmp
                      have hdisp_e : (BitVec.ofInt 32 (stmtByteLen elseBody : Nat)).toInt =
                          (stmtByteLen elseBody : Int) :=
                        bv32_ofInt_toInt_exact _ (by omega) (by omega)
                      have hstepJmp : StepCallLink code (mkLinkEnv linkTable) havoc st2 { st2 with pc := pc4 } :=
                        .jmpRel32 hinv2.halted_false hdJmp (nextPc := pc4) (by
                          rw [hdisp_e, hinv2.pc_eq, hc4_eq, hpc3, hlenJmp]; omega)
                      refine ⟨3 + (sThen + 1), _, ExecCallLink.trans hexPre (ExecCallLink.trans hexThen (.single hstepJmp)),
                        hm4, ⟨hinv2.halted_false, rfl, ?_, ?_,
                         hinv2.rbx_eq, hinv2.rbp_eq, hinv2.r12_eq, hinv2.r13_eq, hinv2.r14_eq, hinv2.r15_eq,
                         hinv2.rsp_eq, hinv2.rsp0_eq, hinv2.depth_eq, hinv2.alloc_eq, hinv2.limit_eq,
                         hinv2.saved_eq, hinv2.readable_eq, hinv2.writable_eq, hinv2.retPc_eq, ?_⟩⟩
                      · simpa [evalScalarCallStmt, hnz, stJ, stT, stL] using hinv2.frame
                      · simpa [evalScalarCallStmt, hnz, stJ, stT, stL] using hinv2.mem_eq
                      · exact Nat.le_trans hinv2.maxStack_le
                          (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                            Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) (Nat.le_max_right _ _)⟩)
                    · -- ELSE branch taken (zf = true)
                      have hzf : (env cond == 0#64) = true := by
                        cases hb : (env cond == 0#64)
                        · exfalso; apply hnz; simp [bne, hb]
                        · rfl
                      have hdisp_t : (BitVec.ofInt 32 (stmtByteLen thenBody + 5 : Nat)).toInt =
                          ((stmtByteLen thenBody + 5 : Nat) : Int) :=
                        bv32_ofInt_toInt_exact _ (by omega) (by omega)
                      let stJ : CallLinkState := { stT with pc := pc3 }
                      have hstepJe : StepCallLink code (mkLinkEnv linkTable) havoc stT stJ :=
                        .jeRel32 hrun hdJe (nextPc := pc3) (by
                          simp only [stT, stL, setSlotReg, hcond_val, hzf, ↓reduceIte, hdisp_t,
                            hpc3, hc2_eq, hpc1, hpc, hlenHdr, hlenJmp]
                          omega)
                      have hexPre : ExecCallLink code (mkLinkEnv linkTable) havoc 3 st stJ :=
                        ExecCallLink.step hstepLd (ExecCallLink.step hstepTest (.single hstepJe))
                      have hst_lim_e : stJ.stackDepth + maxCalleeCallStack linkTable elseBody ≤ stJ.stackLimit :=
                        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hstack
                      have hnz_f : (env cond != 0#64) = false := by
                        cases hb : (env cond != 0#64) <;> simp_all
                      have hsafe_e : StmtSafe linkTable stJ.readable stJ.writable elseBody env stJ.mem := by
                        simpa [StmtSafe, hnz_f, stJ, stT, stL] using hsafe
                      rcases ihe cur3 cur4 rest3 rest4 pc3 pc4 stJ env hm3 h4 hpcEnd_lt hrun rfl halign halloc hst_lim_e hf hsafe_e with
                        ⟨sElse, st4, hexElse, _, hinv4⟩
                      refine ⟨3 + sElse, st4, ExecCallLink.trans hexPre hexElse, hm4,
                        ⟨hinv4.halted_false, hinv4.pc_eq, ?_, ?_,
                         hinv4.rbx_eq, hinv4.rbp_eq, hinv4.r12_eq, hinv4.r13_eq, hinv4.r14_eq, hinv4.r15_eq,
                         hinv4.rsp_eq, hinv4.rsp0_eq, hinv4.depth_eq, hinv4.alloc_eq, hinv4.limit_eq,
                         hinv4.saved_eq, hinv4.readable_eq, hinv4.writable_eq, hinv4.retPc_eq, ?_⟩⟩
                      · simpa [evalScalarCallStmt, hnz_f, stJ, stT, stL] using hinv4.frame
                      · simpa [evalScalarCallStmt, hnz_f, stJ, stT, stL] using hinv4.mem_eq
                      · exact Nat.le_trans hinv4.maxStack_le
                          (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                            Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)⟩)
                  · cases hv
            · cases hv
      · cases hv
    · cases hv
  | forLoop countSlot iterSlot body ihb =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    split at hv
    · rename_i hconds
      rcases hconds with ⟨⟨⟨⟨hcnt_lt, hiter_lt⟩, hci_ne⟩, hnw_cnt⟩, hnw_iter⟩
      split at hv
      · rename_i hblen_lt
        cases h1 : consumeBytesAt _ curStart restStart pcStart with
        | err => rw [h1] at hv; simp at hv
        | ok cur1 rest1 pc1 =>
          rw [h1] at hv; dsimp only at hv
          cases h2 : validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | err => rw [h2] at hv; simp at hv
          | ok cur2 rest2 pc2 =>
            rw [h2] at hv; dsimp only at hv
            split at hv
            · rename_i hc2_eq
              simp only [beq_iff_eq] at hc2_eq
              rcases cursorMatches_consumeAt hm h1 with ⟨hbHdr, hm1, hpc1, _⟩
              have hm2 : CursorMatches code cur2 rest2 pc2 := validateStmt_cursor_mono body cur1 cur2 rest1 rest2 pc1 pc2 hm1 h2
              rcases cursorMatches_consumeAt hm2 hv with ⟨hbLatch, hmEnd, hpcEnd, _⟩
              -- Split header bytes: xorEaxEax (2) + storeIter (8) + [headPc]: loadIter (8) + loadCnt (8) + cmp (3) + jae (6)
              have hbHdr' : hasBytesAt code pcStart
                  ([0x31, 0xc0] ++ (storeSlotBytes .rax iterSlot ++
                    (loadSlotBytes .rax iterSlot ++ (loadSlotBytes .rcx countSlot ++
                      ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x83] ++ i32le (stmtByteLen body + 24 : Nat))))))) := by
                simpa [List.append_assoc] using hbHdr
              rcases hasBytesAt_append.mp hbHdr' with ⟨hbXor, hbR1⟩
              rcases hasBytesAt_append.mp hbR1 with ⟨hbSt0, hbR2⟩
              rcases hasBytesAt_append.mp hbR2 with ⟨hbLdI, hbR3⟩
              rcases hasBytesAt_append.mp hbR3 with ⟨hbLdC, hbR4⟩
              rcases hasBytesAt_append.mp hbR4 with ⟨hbCmp, hbJae⟩
              -- Split latch bytes: loadIter (8) + incRax (3) + storeIter (8) + jmp (5)
              have hbLatch' : hasBytesAt code pc2
                  (loadSlotBytes .rax iterSlot ++ ([0x48, 0xff, 0xc0] ++
                    (storeSlotBytes .rax iterSlot ++ ([0xe9] ++ i32le (-((stmtByteLen body + 49 : Nat) : Int)))))) := by
                simpa [List.append_assoc] using hbLatch
              rcases hasBytesAt_append.mp hbLatch' with ⟨hbLLd, hbL1⟩
              rcases hasBytesAt_append.mp hbL1 with ⟨hbLInc, hbL2⟩
              rcases hasBytesAt_append.mp hbL2 with ⟨hbLSt, hbLJmp⟩
              let headPc := pcStart + 10
              have hlenStI : (storeSlotBytes .rax iterSlot).length = 8 := rfl
              have hlenLdI : (loadSlotBytes .rax iterSlot).length = 8 := rfl
              have hlenLdC : (loadSlotBytes .rcx countSlot).length = 8 := rfl
              have hlenHdr : ([0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                  loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                  [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (stmtByteLen body + 24 : Nat)).length = 35 := rfl
              have hlenLatch : (loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                  storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le (-((stmtByteLen body + 49 : Nat) : Int))).length = 24 := rfl
              have hlenXor : ([0x31, 0xc0] : List UInt8).length = 2 := rfl
              have hlenCmp : ([0x48, 0x39, 0xc8] : List UInt8).length = 3 := rfl
              have hlenInc : ([0x48, 0xff, 0xc0] : List UInt8).length = 3 := rfl
              have hdXor : decodeCallLinkAt code st.pc = some (.xorEaxEax, 2) := by
                unfold decodeCallLinkAt; rw [hpc, hbXor]; rfl
              have hdSt0 : decodeCallLinkAt code (st.pc + 2) = some (.storeSlot .rax (8 * iterSlot), 8) := by
                rw [hpc, ← hlenXor]; exact decode_storeSlot hbSt0 (by omega)
              have hdLdI : decodeCallLinkAt code headPc = some (.loadSlot .rax (8 * iterSlot), 8) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length = headPc := by
                  simp [headPc, hlenXor]
                rw [← this]; exact decode_loadSlot hbLdI (by omega)
              have hdLdC : decodeCallLinkAt code (headPc + 8) = some (.loadSlot .rcx (8 * countSlot), 8) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length +
                    (loadSlotBytes .rax iterSlot).length = headPc + 8 := by
                  simp [headPc, hlenXor]
                rw [← this]; exact decode_loadSlot hbLdC (by omega)
              have hdCmp : decodeCallLinkAt code (headPc + 16) = some (.cmpRaxRcx, 3) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length +
                    (loadSlotBytes .rax iterSlot).length + (loadSlotBytes .rcx countSlot).length = headPc + 16 := by
                  simp [headPc, hlenXor]
                unfold decodeCallLinkAt; rw [← this, hbCmp]; rfl
              have hdJae : decodeCallLinkAt code (headPc + 19) =
                  some (.jaeRel32 (BitVec.ofInt 32 (stmtByteLen body + 24 : Nat)), 6) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length +
                    (loadSlotBytes .rax iterSlot).length + (loadSlotBytes .rcx countSlot).length +
                    ([0x48, 0x39, 0xc8] : List UInt8).length = headPc + 19 := by
                  simp [headPc, hlenXor, hlenCmp]
                rw [← this]; exact decode_jaeRel32 hbJae
              have hdLLd : decodeCallLinkAt code pc2 = some (.loadSlot .rax (8 * iterSlot), 8) :=
                decode_loadSlot hbLLd (by omega)
              have hdLInc : decodeCallLinkAt code (pc2 + 8) = some (.incRax, 3) := by
                unfold decodeCallLinkAt; rw [← hlenLdI, hbLInc]; rfl
              have hdLSt : decodeCallLinkAt code (pc2 + 11) = some (.storeSlot .rax (8 * iterSlot), 8) := by
                have : pc2 + (loadSlotBytes .rax iterSlot).length + ([0x48, 0xff, 0xc0] : List UInt8).length = pc2 + 11 := by
                  simp [hlenInc]
                rw [← this]; exact decode_storeSlot hbLSt (by omega)
              have hdLJmp : decodeCallLinkAt code (pc2 + 19) =
                  some (.jmpRel32 (BitVec.ofInt 32 (-((stmtByteLen body + 49 : Nat) : Int))), 5) := by
                have : pc2 + (loadSlotBytes .rax iterSlot).length + ([0x48, 0xff, 0xc0] : List UInt8).length +
                    (storeSlotBytes .rax iterSlot).length = pc2 + 19 := by
                  simp [hlenInc]
                rw [← this]; exact decode_jmpRel32 hbLJmp
              -- Execute init: xor eax, eax; storeSlot iterSlot
              let stInit1 : CallLinkState := { st with rax := 0#64, pc := st.pc + 2 }
              let st0 : CallLinkState :=
                { stInit1 with
                  stackMem := writeU64 stInit1.stackMem (stInit1.rsp + BitVec.ofNat 64 (8 * iterSlot)) (getSlotReg stInit1 .rax),
                  pc := stInit1.pc + 8 }
              have hstepInit : ExecCallLink code (mkLinkEnv linkTable) havoc 2 st st0 :=
                ExecCallLink.step (.xorEaxEax hrun hdXor)
                  (.single (.storeSlot (st := stInit1) hrun hdSt0 (by simp only [stInit1, halloc]; omega)))
              have hst0_pc : st0.pc = headPc := by simp [st0, stInit1, headPc, hpc]
              let env0 := updateSlot env iterSlot 0#64
              have hfm0 : FrameMatches numSlots st0.rsp st0.stackMem env0 :=
                frameMatches_update hf hiter_lt (by omega)
              rcases hsafe with ⟨hcnt_bound, hiterSafe⟩
              let cnt := (env countSlot).toNat
              let stepEval := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
                let (e1, m1) := evalScalarCallStmt linkTable body e m
                (updateSlot e1 iterSlot (i + 1#64), m1)
              let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (m : Mem) =>
                StmtSafe linkTable st.readable st.writable body e m
              -- Loop induction over remaining iterations `rem` starting at `base` with `base + rem = cnt`
              have hloop :
                  ∀ (rem base : Nat) (curSt : CallLinkState) (curEnv : SlotEnv),
                    base + rem = cnt →
                    curSt.halted = false →
                    curSt.pc = headPc →
                    curSt.rsp.toNat % 16 = 0 →
                    curSt.stackAlloc = frameBytes →
                    curSt.stackDepth + maxCalleeCallStack linkTable body ≤ curSt.stackLimit →
                    curSt.readable = st.readable →
                    curSt.writable = st.writable →
                    FrameMatches numSlots curSt.rsp curSt.stackMem curEnv →
                    curEnv iterSlot = BitVec.ofNat 64 base →
                    curEnv countSlot = BitVec.ofNat 64 cnt →
                    ForIterSafe stepEval stepSafe base rem curEnv curSt.mem →
                    let res := evalForIter stepEval base rem curEnv curSt.mem
                    ∃ steps finSt,
                      ExecCallLink code (mkLinkEnv linkTable) havoc steps curSt finSt ∧
                      StmtPostInv numSlots curSt finSt pcEnd res.1 res.2 (maxCalleeCallStack linkTable body) := by
                intro rem
                induction rem with
                | zero =>
                  intro base curSt curEnv hsum hrunC hpcC _ hallocC _ _ _ hfC hiterC hcntC _
                  have hbe : base = cnt := by omega
                  subst hbe
                  have hldI_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot)) =
                      BitVec.ofNat 64 cnt := (hfC iterSlot hiter_lt).trans hiterC
                  have hldC_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * countSlot)) =
                      BitVec.ofNat 64 cnt := (hfC countSlot hcnt_lt).trans hcntC
                  let stH1 : CallLinkState :=
                    { setSlotReg curSt .rax (readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot))) with
                      pc := curSt.pc + 8 }
                  let stH2 : CallLinkState :=
                    { setSlotReg stH1 .rcx (readU64 stH1.stackMem (stH1.rsp + BitVec.ofNat 64 (8 * countSlot))) with
                      pc := stH1.pc + 8 }
                  let stH3 : CallLinkState :=
                    { stH2 with flags := cmpFlags64 stH2.rax stH2.rcx, pc := stH2.pc + 3 }
                  let stH4 : CallLinkState := { stH3 with pc := pcEnd }
                  have hs1 : StepCallLink code (mkLinkEnv linkTable) havoc curSt stH1 :=
                    .loadSlot hrunC (by rw [hpcC]; exact hdLdI) (by omega)
                  have hs2 : StepCallLink code (mkLinkEnv linkTable) havoc stH1 stH2 :=
                    .loadSlot hrunC (by simp only [stH1, hpcC]; exact hdLdC) (by simp only [stH1, setSlotReg, hallocC]; omega)
                  have hs3 : StepCallLink code (mkLinkEnv linkTable) havoc stH2 stH3 :=
                    .cmpRaxRcx hrunC (by simp only [stH2, stH1, hpcC]; exact hdCmp)
                  have hdisp_exit : (BitVec.ofInt 32 (stmtByteLen body + 24 : Nat)).toInt =
                      ((stmtByteLen body + 24 : Nat) : Int) :=
                    bv32_ofInt_toInt_exact _ (by omega) (by omega)
                  have hcf_f : BitVec.ult (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 cnt) = false := by
                    simp [BitVec.ult]
                  have hs4 : StepCallLink code (mkLinkEnv linkTable) havoc stH3 stH4 :=
                    .jaeRel32 hrunC (by simp only [stH3, stH2, stH1, hpcC]; exact hdJae) (nextPc := pcEnd) (by
                      simp only [stH3, stH2, stH1, setSlotReg, cmpFlags64, hldI_val, hldC_val, hcf_f,
                        Bool.not_false, ↓reduceIte, hdisp_exit, hpcEnd, hc2_eq, hpc1, hpcC,
                        headPc, hlenHdr, hlenLatch]
                      omega)
                  exact ⟨4, stH4, ExecCallLink.step hs1 (ExecCallLink.step hs2 (ExecCallLink.step hs3 (.single hs4))),
                    ⟨hrunC, rfl, hfC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                     rfl, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩
                | succ k ihk =>
                  intro base curSt curEnv hsum hrunC hpcC halignC hallocC hlimC hrdC hwrC hfC hiterC hcntC hsafeC
                  rcases hsafeC with ⟨hbodySafe, hremSafe⟩
                  have hldI_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot)) =
                      BitVec.ofNat 64 base := by rw [hfC iterSlot hiter_lt, hiterC]
                  have hldC_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * countSlot)) =
                      BitVec.ofNat 64 cnt := by rw [hfC countSlot hcnt_lt, hcntC]
                  let stH1 : CallLinkState :=
                    { setSlotReg curSt .rax (readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot))) with
                      pc := curSt.pc + 8 }
                  let stH2 : CallLinkState :=
                    { setSlotReg stH1 .rcx (readU64 stH1.stackMem (stH1.rsp + BitVec.ofNat 64 (8 * countSlot))) with
                      pc := stH1.pc + 8 }
                  let stH3 : CallLinkState :=
                    { stH2 with flags := cmpFlags64 stH2.rax stH2.rcx, pc := stH2.pc + 3 }
                  let stH4 : CallLinkState := { stH3 with pc := pc1 }
                  have hs1 : StepCallLink code (mkLinkEnv linkTable) havoc curSt stH1 :=
                    .loadSlot hrunC (by rw [hpcC]; exact hdLdI) (by omega)
                  have hs2 : StepCallLink code (mkLinkEnv linkTable) havoc stH1 stH2 :=
                    .loadSlot hrunC (by simp only [stH1, hpcC]; exact hdLdC) (by simp only [stH1, setSlotReg, hallocC]; omega)
                  have hs3 : StepCallLink code (mkLinkEnv linkTable) havoc stH2 stH3 :=
                    .cmpRaxRcx hrunC (by simp only [stH2, stH1, hpcC]; exact hdCmp)
                  have hcf_t : BitVec.ult (BitVec.ofNat 64 base) (BitVec.ofNat 64 cnt) = true := by
                    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hs4 : StepCallLink code (mkLinkEnv linkTable) havoc stH3 stH4 :=
                    .jaeRel32 hrunC (by simp only [stH3, stH2, stH1, hpcC]; exact hdJae) (nextPc := pc1) (by
                      simp only [stH3, stH2, stH1, setSlotReg, cmpFlags64, hldI_val, hldC_val, hcf_t,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc1, hpcC, headPc, hlenHdr])
                  have hexHead : ExecCallLink code (mkLinkEnv linkTable) havoc 4 curSt stH4 :=
                    ExecCallLink.step hs1 (ExecCallLink.step hs2 (ExecCallLink.step hs3 (.single hs4)))
                  have hc2_lt : pc2 < 2 ^ 31 := by omega
                  have hbodySafe' : StmtSafe linkTable stH4.readable stH4.writable body curEnv stH4.mem := by
                    simp only [stH4, stH3, stH2, stH1, setSlotReg, hrdC, hwrC]; exact hbodySafe
                  rcases ihb cur1 cur2 rest1 rest2 pc1 pc2 stH4 curEnv hm1 h2 hc2_lt hrunC rfl halignC hallocC hlimC hfC hbodySafe' with
                    ⟨sBody, stB, hexBody, _, hinvB⟩
                  -- Latch: load iter, inc rax, store iter, jmp headPc
                  let envB := (evalScalarCallStmt linkTable body curEnv curSt.mem).1
                  have hiterB : envB iterSlot = BitVec.ofNat 64 base := by
                    dsimp only [envB]
                    rw [evalScalarCallStmt_preserves_unwritten linkTable body iterSlot hnw_iter curEnv curSt.mem, hiterC]
                  have hcntB : envB countSlot = BitVec.ofNat 64 cnt := by
                    dsimp only [envB]
                    rw [evalScalarCallStmt_preserves_unwritten linkTable body countSlot hnw_cnt curEnv curSt.mem, hcntC]
                  have hfB : FrameMatches numSlots stB.rsp stB.stackMem envB := hinvB.frame
                  have hldI_B : readU64 stB.stackMem (stB.rsp + BitVec.ofNat 64 (8 * iterSlot)) =
                      BitVec.ofNat 64 base := (hfB iterSlot hiter_lt).trans hiterB
                  have hallocB : stB.stackAlloc = frameBytes := hinvB.alloc_eq.trans hallocC
                  let stL1 : CallLinkState :=
                    { setSlotReg stB .rax (readU64 stB.stackMem (stB.rsp + BitVec.ofNat 64 (8 * iterSlot))) with
                      pc := stB.pc + 8 }
                  let stL2 : CallLinkState := { stL1 with rax := stL1.rax + 1#64, pc := stL1.pc + 3 }
                  let stL3 : CallLinkState :=
                    { stL2 with
                      stackMem := writeU64 stL2.stackMem (stL2.rsp + BitVec.ofNat 64 (8 * iterSlot)) (getSlotReg stL2 .rax),
                      pc := stL2.pc + 8 }
                  let stL4 : CallLinkState := { stL3 with pc := headPc }
                  have hl1 : StepCallLink code (mkLinkEnv linkTable) havoc stB stL1 :=
                    .loadSlot hinvB.halted_false (by rw [hinvB.pc_eq]; exact hdLLd) (by rw [hallocB]; omega)
                  have hl2 : StepCallLink code (mkLinkEnv linkTable) havoc stL1 stL2 :=
                    .incRax hinvB.halted_false (by simp only [stL1, hinvB.pc_eq]; exact hdLInc)
                  have hl3 : StepCallLink code (mkLinkEnv linkTable) havoc stL2 stL3 :=
                    .storeSlot hinvB.halted_false (by simp only [stL2, stL1, hinvB.pc_eq]; exact hdLSt)
                      (by simp only [stL2, stL1, setSlotReg, hallocB]; omega)
                  have hdisp_back : (BitVec.ofInt 32 (-((stmtByteLen body + 49 : Nat) : Int))).toInt =
                      -((stmtByteLen body + 49 : Nat) : Int) :=
                    bv32_ofInt_toInt_exact _ (by omega) (by omega)
                  have hl4 : StepCallLink code (mkLinkEnv linkTable) havoc stL3 stL4 :=
                    .jmpRel32 hinvB.halted_false (by simp only [stL3, stL2, stL1, hinvB.pc_eq]; exact hdLJmp)
                      (nextPc := headPc) (by
                        simp only [stL3, stL2, stL1, hdisp_back, hinvB.pc_eq, hc2_eq, hpc1, headPc, hlenHdr]
                        omega)
                  have hexLatch : ExecCallLink code (mkLinkEnv linkTable) havoc 4 stB stL4 :=
                    ExecCallLink.step hl1 (ExecCallLink.step hl2 (ExecCallLink.step hl3 (.single hl4)))
                  let envNext := updateSlot envB iterSlot (BitVec.ofNat 64 base + 1#64)
                  have hfmNext : FrameMatches numSlots stL4.rsp stL4.stackMem envNext := by
                    dsimp only [stL4, stL3, stL2, stL1, getSlotReg, setSlotReg]
                    rw [hldI_B]
                    exact frameMatches_update hfB hiter_lt (by omega)
                  have hiterNext : envNext iterSlot = BitVec.ofNat 64 (base + 1) := by
                    simp [envNext, updateSlot, BitVec.ofNat_add]
                  have hcntNext : envNext countSlot = BitVec.ofNat 64 cnt := by
                    simp [envNext, updateSlot, beq_false_of_ne hci_ne, hcntB]
                  have hlimNext : stL4.stackDepth + maxCalleeCallStack linkTable body ≤ stL4.stackLimit := by
                    simp only [stL4, stL3, stL2, stL1, setSlotReg, hinvB.depth_eq, hinvB.limit_eq]; exact hlimC
                  have halignNext : stL4.rsp.toNat % 16 = 0 := by
                    simp only [stL4, stL3, stL2, stL1, setSlotReg, hinvB.rsp_eq]; exact halignC
                  have hallocNext : stL4.stackAlloc = frameBytes := by
                    simp only [stL4, stL3, stL2, stL1, setSlotReg]; exact hallocB
                  have hrdNext : stL4.readable = st.readable := hinvB.readable_eq.trans hrdC
                  have hwrNext : stL4.writable = st.writable := hinvB.writable_eq.trans hwrC
                  have hremSafe' : ForIterSafe stepEval stepSafe (base + 1) k envNext stL4.mem := by
                    change ForIterSafe stepEval stepSafe (base + 1) k envNext stB.mem
                    rw [hinvB.mem_eq]; exact hremSafe
                  rcases ihk (base + 1) stL4 envNext (by omega) hinvB.halted_false rfl halignNext hallocNext
                      hlimNext hrdNext hwrNext hfmNext hiterNext hcntNext hremSafe' with
                    ⟨sRest, finSt, hexRest, hinvF⟩
                  refine ⟨4 + sBody + 4 + sRest, finSt,
                    ExecCallLink.trans (ExecCallLink.trans (ExecCallLink.trans hexHead hexBody) hexLatch) hexRest,
                    ⟨hinvF.halted_false, hinvF.pc_eq, ?_, ?_,
                     hinvF.rbx_eq.trans hinvB.rbx_eq, hinvF.rbp_eq.trans hinvB.rbp_eq,
                     hinvF.r12_eq.trans hinvB.r12_eq, hinvF.r13_eq.trans hinvB.r13_eq,
                     hinvF.r14_eq.trans hinvB.r14_eq, hinvF.r15_eq.trans hinvB.r15_eq,
                     hinvF.rsp_eq.trans hinvB.rsp_eq, hinvF.rsp0_eq.trans hinvB.rsp0_eq,
                     hinvF.depth_eq.trans hinvB.depth_eq, hinvF.alloc_eq.trans hinvB.alloc_eq,
                     hinvF.limit_eq.trans hinvB.limit_eq, hinvF.saved_eq.trans hinvB.saved_eq,
                     hinvF.readable_eq.trans hinvB.readable_eq, hinvF.writable_eq.trans hinvB.writable_eq,
                     hinvF.retPc_eq.trans hinvB.retPc_eq, ?_⟩⟩
                  · have hfr := hinvF.frame
                    change FrameMatches numSlots finSt.rsp finSt.stackMem
                      (evalForIter stepEval (base + 1) k envNext stB.mem).1 at hfr
                    rw [hinvB.mem_eq] at hfr
                    exact hfr
                  · have hmm := hinvF.mem_eq
                    change finSt.mem = (evalForIter stepEval (base + 1) k envNext stB.mem).2 at hmm
                    rw [hinvB.mem_eq] at hmm
                    exact hmm
                  · have hmB := hinvB.maxStack_le
                    have hmF := hinvF.maxStack_le
                    simp only [stL4, stL3, stL2, stL1, setSlotReg, hinvB.depth_eq] at hmF
                    exact Nat.le_trans hmF (Nat.max_le.mpr ⟨hmB, Nat.le_max_right _ _⟩)
              have hcnt0 : env0 countSlot = BitVec.ofNat 64 cnt := by
                simp only [env0, updateSlot, beq_false_of_ne hci_ne, Bool.false_eq_true, ↓reduceIte, cnt]
                exact (BitVec.eq_of_toNat_eq (by simp)).symm
              have hiter0 : env0 iterSlot = BitVec.ofNat 64 0 := by simp [env0, updateSlot]
              rcases hloop cnt 0 st0 env0 (Nat.zero_add cnt) hrun hst0_pc halign halloc hstack rfl rfl
                  hfm0 hiter0 hcnt0 hiterSafe with ⟨sLoop, finSt, hexLoop, hinvF⟩
              exact ⟨2 + sLoop, finSt, ExecCallLink.trans hstepInit hexLoop, hmEnd,
                ⟨hinvF.halted_false, hinvF.pc_eq, hinvF.frame, hinvF.mem_eq,
                 hinvF.rbx_eq, hinvF.rbp_eq, hinvF.r12_eq, hinvF.r13_eq, hinvF.r14_eq, hinvF.r15_eq,
                 hinvF.rsp_eq, hinvF.rsp0_eq, hinvF.depth_eq, hinvF.alloc_eq, hinvF.limit_eq,
                 hinvF.saved_eq, hinvF.readable_eq, hinvF.writable_eq, hinvF.retPc_eq, hinvF.maxStack_le⟩⟩
            · cases hv
      · cases hv
    · cases hv
  | pair s1 s2 ih1 ih2 =>
    intro curStart curEnd restStart restEnd pcStart pcEnd st env hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    simp only [validateStmt] at hv
    cases hv1 : validateStmt numSlots linkTable s1 curStart restStart pcStart with
    | err => rw [hv1] at hv; cases hv
    | ok cur1 rest1 pc1 =>
      rw [hv1] at hv
      rcases hsafe with ⟨hs1, hs2⟩
      have hst1_lim : st.stackDepth + maxCalleeCallStack linkTable s1 ≤ st.stackLimit :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hstack
      have hc1_le : pc1 ≤ pcEnd := by
        have hp1 := validateStmt_pc_exact numSlots linkTable s1 curStart cur1 restStart rest1 pcStart pc1 hv1
        have hp2 := validateStmt_pc_exact numSlots linkTable s2 cur1 curEnd rest1 restEnd pc1 pcEnd hv
        omega
      rcases ih1 curStart cur1 restStart rest1 pcStart pc1 st env hm hv1 (by omega) hrun hpc halign halloc hst1_lim hf hs1 with
        ⟨steps1, st1, hex1, hm1, hinv1⟩
      have hst2_lim : st1.stackDepth + maxCalleeCallStack linkTable s2 ≤ st1.stackLimit := by
        rw [hinv1.depth_eq, hinv1.limit_eq]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hstack
      have halign1 : st1.rsp.toNat % 16 = 0 := by rw [hinv1.rsp_eq]; exact halign
      have halloc1 : st1.stackAlloc = frameBytes := by rw [hinv1.alloc_eq]; exact halloc
      have hs2' : StmtSafe linkTable st1.readable st1.writable s2
          (evalScalarCallStmt linkTable s1 env st.mem).1 st1.mem := by
        rw [hinv1.readable_eq, hinv1.writable_eq, hinv1.mem_eq]; exact hs2
      rcases ih2 cur1 curEnd rest1 restEnd pc1 pcEnd st1 (evalScalarCallStmt linkTable s1 env st.mem).1 hm1 hv hpcEnd_lt
          hinv1.halted_false hinv1.pc_eq halign1 halloc1 hst2_lim hinv1.frame hs2' with
        ⟨steps2, st2, hex2, hm2, hinv2⟩
      refine ⟨steps1 + steps2, st2, ExecCallLink.trans hex1 hex2, hm2,
        ⟨hinv2.halted_false, hinv2.pc_eq, ?_, ?_,
         hinv2.rbx_eq.trans hinv1.rbx_eq, hinv2.rbp_eq.trans hinv1.rbp_eq,
         hinv2.r12_eq.trans hinv1.r12_eq, hinv2.r13_eq.trans hinv1.r13_eq,
         hinv2.r14_eq.trans hinv1.r14_eq, hinv2.r15_eq.trans hinv1.r15_eq,
         hinv2.rsp_eq.trans hinv1.rsp_eq, hinv2.rsp0_eq.trans hinv1.rsp0_eq,
         hinv2.depth_eq.trans hinv1.depth_eq, hinv2.alloc_eq.trans hinv1.alloc_eq,
         hinv2.limit_eq.trans hinv1.limit_eq, hinv2.saved_eq.trans hinv1.saved_eq,
         hinv2.readable_eq.trans hinv1.readable_eq, hinv2.writable_eq.trans hinv1.writable_eq,
         hinv2.retPc_eq.trans hinv1.retPc_eq, ?_⟩⟩
      · simpa [evalScalarCallStmt, hinv1.mem_eq] using hinv2.frame
      · simpa [evalScalarCallStmt, hinv1.mem_eq] using hinv2.mem_eq
      · have h1 := hinv1.maxStack_le
        have h2 := hinv2.maxStack_le
        rw [hinv1.depth_eq] at h2
        simp only [maxCalleeCallStack]
        have hml := Nat.le_max_left (maxCalleeCallStack linkTable s1) (maxCalleeCallStack linkTable s2)
        have hmr := Nat.le_max_right (maxCalleeCallStack linkTable s1) (maxCalleeCallStack linkTable s2)
        exact Nat.le_trans h2 (Nat.max_le.mpr
          ⟨Nat.le_trans h1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_left hml _) (Nat.le_max_right _ _)⟩),
           Nat.le_trans (Nat.add_le_add_left hmr _) (Nat.le_max_right _ _)⟩)

/-- **THE ONE Generic Soundness Theorem (`validateScalarCallProg_sound`) — ZERO Bespoke Per-Function Lean!**
For ANY unseen `ScalarCallProg` (512 B, 2 KB, 4 KB, ...), ANY hash-bound `linkTable`, and ANY
chunked x86_64 machine code `codeChunks`:
if `validateScalarCallProg prog linkTable codeChunks = true`, then the flat machine binary
`codeChunks.flatten` refines `evalScalarCallProg`, preserves all 6 callee-saved GPRs, restores
`rsp = rsp0 + 8`, and strictly obeys `staticStackBound prog linkTable`! -/
theorem validateScalarCallProg_sound
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (codeChunks : List (List UInt8))
    (hval : validateScalarCallProg prog linkTable codeChunks = true) :
    CallerRefinesAbstract prog linkTable codeChunks.flatten := by
  unfold validateScalarCallProg at hval
  split at hval
  · rename_i hmeta
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
    rcases hmeta with ⟨⟨⟨⟨⟨hslots_ge4, hret_lt⟩, hfr_align⟩, hfr_bound⟩, hfr_lt⟩, hwf⟩
    cases hpro : consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | err => rw [hpro] at hval; simp at hval
    | ok cur1 rest1 pc1 =>
      rw [hpro] at hval; dsimp only at hval
      cases hbody : validateStmt prog.numSlots linkTable prog.body cur1 rest1 pc1 with
      | err => rw [hbody] at hval; simp at hval
      | ok cur2 rest2 pc2 =>
        rw [hbody] at hval; dsimp only at hval
        cases hepi : consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2 with
        | err => rw [hepi] at hval; simp at hval
        | ok cur3 rest3 pc3 =>
          rw [hepi] at hval
          let code := codeChunks.flatten
          have hm0 : CursorMatches code [] codeChunks 0 := ⟨by simp [code], Nat.zero_le _⟩
          rcases cursorMatches_consumeAt hm0 hpro with ⟨hbPro, hm1, hpc1, _⟩
          have hm2 : CursorMatches code cur2 rest2 pc2 :=
            validateStmt_cursor_mono prog.body cur1 cur2 rest1 rest2 pc1 pc2 hm1 hbody
          rcases cursorMatches_consumeAt hm2 hepi with ⟨hbEpi, _, hpc3, hc3_lt⟩
          have hc2_lt : pc2 < 2 ^ 31 := by
            have hlenEpi : (epilogueBytes prog.retSlot prog.frameBytes).length = 17 := rfl
            omega
          -- Split prologue bytes: push rbx (1) + sub rsp (7) + store rdi/rsi/rdx/rcx (4x8)
          have hbPro' : hasBytesAt code 0
              ([0x53] ++ (([0x48, 0x81, 0xec] ++ u32le prog.frameBytes) ++
                (storeSlotBytes .rdi 0 ++ (storeSlotBytes .rsi 1 ++
                  (storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3))))) := by
            simpa [List.append_assoc] using hbPro
          rcases hasBytesAt_append.mp hbPro' with ⟨hbPush, hbP1⟩
          rcases hasBytesAt_append.mp hbP1 with ⟨hbSub, hbP2⟩
          rcases hasBytesAt_append.mp hbP2 with ⟨hbS0, hbP3⟩
          rcases hasBytesAt_append.mp hbP3 with ⟨hbS1, hbP4⟩
          rcases hasBytesAt_append.mp hbP4 with ⟨hbS2, hbS3⟩
          -- Split epilogue bytes: loadSlot rax retSlot (8) + add rsp (7) + pop rbx (1) + ret (1)
          have hbEpi' : hasBytesAt code pc2
              (loadSlotBytes .rax prog.retSlot ++ (([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes) ++
                ([0x5b] ++ [0xc3]))) := by
            simpa [List.append_assoc] using hbEpi
          rcases hasBytesAt_append.mp hbEpi' with ⟨hbE1, hbE234⟩
          rcases hasBytesAt_append.mp hbE234 with ⟨hbE2, hbE34⟩
          rcases hasBytesAt_append.mp hbE34 with ⟨hbE3, hbE4⟩
          -- Intro ABI quantification
          intro init writable stackLimit havoc halign hstack hsafe
          have hsub_len : ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length = 7 := rfl
          have hadd_len : ([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes).length = 7 := rfl
          have hpro_len : (prologueBytes prog.frameBytes).length = 40 := rfl
          have hdPush : decodeCallLinkAt code 0 = some (.pushRbx, 1) := by
            unfold decodeCallLinkAt; rw [hbPush]; rfl
          have hdSub : decodeCallLinkAt code 1 = some (.subRspImm32 prog.frameBytes, 7) := by
            have h1 : 0 + ([0x53] : List UInt8).length = 1 := rfl
            rw [h1] at hbSub
            unfold decodeCallLinkAt; rw [hbSub]
            have hle := leBytesToU32_u32le prog.frameBytes (by omega)
            have hmod : (BitVec.ofNat 32 prog.frameBytes).toNat = prog.frameBytes := by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show prog.frameBytes < 2 ^ 32 by omega)]
            simp only [u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decodeRexW,
              decodeRexW81, hle, hmod]
          have hdS0 : decodeCallLinkAt code 8 = some (.storeSlot .rdi 0, 8) := by
            have h8 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length = 8 := rfl
            rw [h8] at hbS0
            exact decode_storeSlot hbS0 (by omega)
          have hdS1 : decodeCallLinkAt code 16 = some (.storeSlot .rsi 8, 8) := by
            have h16 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length +
                (storeSlotBytes .rdi 0).length = 16 := rfl
            rw [h16] at hbS1
            exact decode_storeSlot hbS1 (by omega)
          have hdS2 : decodeCallLinkAt code 24 = some (.storeSlot .rdx 16, 8) := by
            have h24 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length +
                (storeSlotBytes .rdi 0).length + (storeSlotBytes .rsi 1).length = 24 := rfl
            rw [h24] at hbS2
            exact decode_storeSlot hbS2 (by omega)
          have hdS3 : decodeCallLinkAt code 32 = some (.storeSlot .rcx 24, 8) := by
            have h32 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length +
                (storeSlotBytes .rdi 0).length + (storeSlotBytes .rsi 1).length + (storeSlotBytes .rdx 2).length = 32 := rfl
            rw [h32] at hbS3
            exact decode_storeSlot hbS3 (by omega)
          have hstack_pro : 8 + prog.frameBytes ≤ stackLimit := by
            unfold staticStackBound at hstack; omega
          let stP0 : CallLinkState := initCallLinkState init writable stackLimit
          let stP1 : CallLinkState :=
            { stP0 with rsp := stP0.rsp - 8#64, stackDepth := 8, maxStackUsed := 8, savedRbx := [stP0.rbx], pc := 1 }
          let stP2 : CallLinkState :=
            { stP1 with rsp := stP1.rsp - BitVec.ofNat 64 prog.frameBytes, stackDepth := 8 + prog.frameBytes, stackAlloc := prog.frameBytes, maxStackUsed := 8 + prog.frameBytes, pc := 8 }
          let stP3 : CallLinkState :=
            { stP2 with stackMem := writeU64 stP2.stackMem (stP2.rsp + BitVec.ofNat 64 0) stP2.rdi, pc := 16 }
          let stP4 : CallLinkState :=
            { stP3 with stackMem := writeU64 stP3.stackMem (stP3.rsp + BitVec.ofNat 64 8) stP3.rsi, pc := 24 }
          let stP5 : CallLinkState :=
            { stP4 with stackMem := writeU64 stP4.stackMem (stP4.rsp + BitVec.ofNat 64 16) stP4.rdx, pc := 32 }
          let stP6 : CallLinkState :=
            { stP5 with stackMem := writeU64 stP5.stackMem (stP5.rsp + BitVec.ofNat 64 24) stP5.rcx, pc := 40 }
          have hp1 : StepCallLink code (mkLinkEnv linkTable) havoc stP0 stP1 := by
            simpa [stP0, stP1] using StepCallLink.pushRbx (code := code) (linkEnv := mkLinkEnv linkTable)
              (havoc := havoc) (st := stP0) rfl hdPush (by simp [stP0]; omega)
          have hp2 : StepCallLink code (mkLinkEnv linkTable) havoc stP1 stP2 := by
            have hm : Nat.max 8 (8 + prog.frameBytes) = 8 + prog.frameBytes := Nat.max_eq_right (by omega)
            simpa [stP1, stP2, stP0, hm, Nat.zero_add] using StepCallLink.subRspImm32 (code := code) (linkEnv := mkLinkEnv linkTable)
              (havoc := havoc) (st := stP1) (imm := prog.frameBytes) rfl hdSub (by simp [stP1, stP0]; omega)
          have hp3 : StepCallLink code (mkLinkEnv linkTable) havoc stP2 stP3 := by
            simpa [stP2, stP3] using StepCallLink.storeSlot (code := code) (linkEnv := mkLinkEnv linkTable)
              (havoc := havoc) (st := stP2) (r := .rdi) (disp := 0) rfl hdS0 (by simp [stP2]; omega)
          have hp4 : StepCallLink code (mkLinkEnv linkTable) havoc stP3 stP4 := by
            simpa [stP3, stP4] using StepCallLink.storeSlot (code := code) (linkEnv := mkLinkEnv linkTable)
              (havoc := havoc) (st := stP3) (r := .rsi) (disp := 8) rfl hdS1 (by simp [stP3, stP2]; omega)
          have hp5 : StepCallLink code (mkLinkEnv linkTable) havoc stP4 stP5 := by
            simpa [stP4, stP5] using StepCallLink.storeSlot (code := code) (linkEnv := mkLinkEnv linkTable)
              (havoc := havoc) (st := stP4) (r := .rdx) (disp := 16) rfl hdS2 (by simp [stP4, stP3, stP2]; omega)
          have hp6 : StepCallLink code (mkLinkEnv linkTable) havoc stP5 stP6 := by
            simpa [stP5, stP6] using StepCallLink.storeSlot (code := code) (linkEnv := mkLinkEnv linkTable)
              (havoc := havoc) (st := stP5) (r := .rcx) (disp := 24) rfl hdS3 (by simp [stP5, stP4, stP3, stP2]; omega)
          have hexPro : ExecCallLink code (mkLinkEnv linkTable) havoc 6 stP0 stP6 :=
            ExecCallLink.step hp1 (ExecCallLink.step hp2
              (ExecCallLink.step hp3 (ExecCallLink.step hp4 (ExecCallLink.step hp5 (.single hp6)))))
          let rspF := init.rsp0 - 8#64 - BitVec.ofNat 64 prog.frameBytes
          have hfm_empty : FrameMatches prog.numSlots rspF emptyMem (fun _ => 0#64) :=
            fun _ _ => readU64_emptyMem _
          have hfm_0 := frameMatches_update hfm_empty (dst := 0) (v := init.rdi) (by omega) (by omega)
          have hfm_1 := frameMatches_update hfm_0 (dst := 1) (v := init.rsi) (by omega) (by omega)
          have hfm_2 := frameMatches_update hfm_1 (dst := 2) (v := init.rdx) (by omega) (by omega)
          have hfm_3 := frameMatches_update hfm_2 (dst := 3) (v := init.rcx) (by omega) (by omega)
          have hfm_init : FrameMatches prog.numSlots rspF
              (writeU64 (writeU64 (writeU64 (writeU64 emptyMem (rspF + BitVec.ofNat 64 0) init.rdi)
                (rspF + BitVec.ofNat 64 8) init.rsi) (rspF + BitVec.ofNat 64 16) init.rdx)
                (rspF + BitVec.ofNat 64 24) init.rcx)
              (initSlotEnv init.rdi init.rsi init.rdx init.rcx) := by
            intro s hs
            have h := hfm_3 s hs
            have henv : updateSlot (updateSlot (updateSlot (updateSlot (fun _ => 0#64) 0 init.rdi) 1 init.rsi) 2 init.rdx) 3 init.rcx s =
                initSlotEnv init.rdi init.rsi init.rdx init.rcx s := by
              match s with
              | 0 | 1 | 2 | 3 | _ + 4 => rfl
            rw [henv] at h
            exact h
          have halignF : rspF.toNat % 16 = 0 := rsp_aligned_after_prologue init.rsp0 prog.frameBytes halign hfr_align
          have hpc_after_pro : stP6.pc = pc1 := by
            simp [stP6, hpc1]
          rcases validateStmt_sound (code := code) (havoc := havoc) hfr_bound hfr_lt hwf
              prog.body cur1 cur2 rest1 rest2 pc1 pc2 stP6 (initSlotEnv init.rdi init.rsi init.rdx init.rcx) hm1 hbody hc2_lt
              rfl hpc_after_pro halignF (by simp [stP6, stP5, stP4, stP3, stP2])
              (by simp only [stP6, stP5, stP4, stP3, stP2, stP1, stP0, initCallLinkState]; unfold staticStackBound at hstack; omega)
              hfm_init hsafe with ⟨sBody, stB, hexBody, _, hinvB⟩
          -- Execute epilogue: loadSlot retSlot, add rsp, pop rbx, ret
          have hdE1 : decodeCallLinkAt code stB.pc = some (.loadSlot .rax (8 * prog.retSlot), 8) := by
            rw [hinvB.pc_eq]; exact decode_loadSlot hbE1 (by omega)
          have hdE2 : decodeCallLinkAt code (stB.pc + 8) = some (.addRspImm32 prog.frameBytes, 7) := by
            unfold decodeCallLinkAt
            have hlenLd : (loadSlotBytes .rax prog.retSlot).length = 8 := rfl
            rw [hinvB.pc_eq, ← hlenLd, hbE2]
            have hle := leBytesToU32_u32le prog.frameBytes (by omega)
            have hmod : (BitVec.ofNat 32 prog.frameBytes).toNat = prog.frameBytes := by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show prog.frameBytes < 2 ^ 32 by omega)]
            simp only [u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decodeRexW,
              decodeRexW81, hle, hmod]
          have hdE3 : decodeCallLinkAt code (stB.pc + 8 + 7) = some (.popRbx, 1) := by
            unfold decodeCallLinkAt
            have hlenLd : (loadSlotBytes .rax prog.retSlot).length = 8 := rfl
            rw [hinvB.pc_eq, ← hlenLd, ← hadd_len, hbE3]; rfl
          have hdE4 : decodeCallLinkAt code (stB.pc + 8 + 7 + 1) = some (.ret, 1) := by
            unfold decodeCallLinkAt
            have hlenLd : (loadSlotBytes .rax prog.retSlot).length = 8 := rfl
            have hlenPop : ([0x5b] : List UInt8).length = 1 := rfl
            rw [hinvB.pc_eq, ← hlenLd, ← hadd_len, ← hlenPop, hbE4]; rfl
          let stE1 : CallLinkState :=
            { setSlotReg stB .rax (readU64 stB.stackMem (stB.rsp + BitVec.ofNat 64 (8 * prog.retSlot))) with
              pc := stB.pc + 8 }
          let stE2 : CallLinkState :=
            { stE1 with rsp := stE1.rsp + BitVec.ofNat 64 prog.frameBytes,
                        stackDepth := 8, stackAlloc := 0, pc := stB.pc + 8 + 7 }
          let stE3 : CallLinkState :=
            { stE2 with rbx := init.rbx0, rsp := stE2.rsp + 8#64,
                        stackDepth := 0, savedRbx := [], pc := stB.pc + 8 + 7 + 1 }
          let stE4 : CallLinkState :=
            { stE3 with rsp := stE3.rsp + 8#64, halted := true }
          have hstB_alloc : stB.stackAlloc = prog.frameBytes := hinvB.alloc_eq
          have hstB_depth : stB.stackDepth = 8 + prog.frameBytes := hinvB.depth_eq
          have hstB_saved : stB.savedRbx = [init.rbx0] := hinvB.saved_eq
          have he1 : StepCallLink code (mkLinkEnv linkTable) havoc stB stE1 :=
            .loadSlot hinvB.halted_false hdE1 (by rw [hstB_alloc]; omega)
          have he2 : StepCallLink code (mkLinkEnv linkTable) havoc stE1 stE2 := by
            have h1 : stE1.stackDepth - prog.frameBytes = 8 := by simp [stE1, hstB_depth]
            have h2 : stE1.stackAlloc - prog.frameBytes = 0 := by simp [stE1, hstB_alloc]
            have h3 : stE1.pc + 7 = stB.pc + 8 + 7 := rfl
            simpa [stE2, h1, h2, h3] using StepCallLink.addRspImm32 (code := code)
              (linkEnv := mkLinkEnv linkTable) (havoc := havoc) (st := stE1) (imm := prog.frameBytes)
              hinvB.halted_false hdE2 (by simp [stE1, hstB_alloc]) (by simp [stE1, hstB_depth])
          have he3 : StepCallLink code (mkLinkEnv linkTable) havoc stE2 stE3 := by
            simpa [stE2, stE3, stE1] using StepCallLink.popRbx (code := code)
              (linkEnv := mkLinkEnv linkTable) (havoc := havoc) (st := stE2)
              (v := init.rbx0) (rest := []) hinvB.halted_false hdE3 hstB_saved rfl (by simp [stE2])
          have he4 : StepCallLink code (mkLinkEnv linkTable) havoc stE3 stE4 :=
            .ret hinvB.halted_false hdE4 rfl rfl rfl
          have hexEpi : ExecCallLink code (mkLinkEnv linkTable) havoc 4 stB stE4 :=
            ExecCallLink.step he1 (ExecCallLink.step he2 (ExecCallLink.step he3 (.single he4)))
          have hexAll := ExecCallLink.trans hexPro (ExecCallLink.trans hexBody hexEpi)
          have hrax_final : stE4.rax =
              (evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).1 := by
            exact hinvB.frame prog.retSlot hret_lt
          have hrsp_final : stE4.rsp = init.rsp0 + 8#64 := by
            simp only [stE4, stE3, stE2, stE1, setSlotReg, hinvB.rsp_eq, stP6, stP5, stP4, stP3, stP2, stP1, stP0,
              initCallLinkState, BitVec.sub_add_cancel]
          have hmax_final : stE4.maxStackUsed ≤ staticStackBound prog linkTable := by
            have hm := hinvB.maxStack_le
            simp only [stE4, stE3, stE2, stE1, setSlotReg, stP6, stP5, stP4, stP3, stP2,
              staticStackBound] at hm ⊢
            exact Nat.le_trans hm (Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_refl _⟩)
          refine ⟨6 + (sBody + 4), stE4, hexAll, rfl, hrax_final,
            fun addr => by dsimp only [stE4, stE3, stE2, stE1, setSlotReg]; rw [hinvB.mem_eq]; rfl,
            rfl, hinvB.rbp_eq, hinvB.r12_eq, hinvB.r13_eq, hinvB.r14_eq, hinvB.r15_eq,
            hrsp_final, hinvB.retPc_eq, hmax_final⟩
  · exact Bool.noConfusion hval

/-- **Static Stack Bound Theorem (`static_stack_bound_sound`)**:
Any non-recursive caller validated by `validateScalarCallProg` never exceeds
`staticStackBound prog linkTable = 8 + prog.frameBytes + maxCalleeCallStack linkTable prog.body`
bytes of stack across its entire execution (including callee return address + callee stack). -/
theorem static_stack_bound_sound
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (codeChunks : List (List UInt8))
    (hval : validateScalarCallProg prog linkTable codeChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (havoc : Nat → CallerSavedHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hsafe : ProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    ∃ (steps : Nat) (post : CallLinkState),
      ExecCallLink codeChunks.flatten (mkLinkEnv linkTable) havoc steps
        (initCallLinkState init writable (staticStackBound prog linkTable)) post ∧
      post.halted = true ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable := by
  rcases validateScalarCallProg_sound prog linkTable codeChunks hval init writable
      (staticStackBound prog linkTable) havoc halign (Nat.le_refl _) hsafe with
    ⟨steps, post, hex, hhalt, _, _, _, _, _, _, _, _, _, _, hmax⟩
  exact ⟨steps, post, hex, hhalt, hmax⟩

/-! ============================================================================
    SECTION 6: Litmus Demos (ZERO Bespoke Per-Function Lean!) & Negative Controls
    ============================================================================ -/

/-- Accumulator-based chunked reference emitter (`O(log N)` depth, `≤ 40 B` chunks, zero quadratic `++`). -/
def emitStmtChunksAcc (linkTable : List LinkEntry) :
    ScalarCallStmt → Nat → List (List UInt8) → List (List UInt8)
  | .nop, _, acc => acc
  | .setConst dst imm, _, acc => ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst) :: acc
  | .copy dst src, _, acc => (loadSlotBytes .rax src ++ storeSlotBytes .rax dst) :: acc
  | .binOp op dst lhs rhs, _, acc =>
    (loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++ binOpCoreBytes op ++ storeSlotBytes .rax dst) :: acc
  | .load w dst base idx, _, acc =>
    (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadCoreBytes w ++ storeSlotBytes .rax dst) :: acc
  | .call dst calleeIdx _ args, pc, acc =>
    let argBs := marshalArgsBytes callArgRegs args
    let callPc := pc + argBs.length
    let targetOff := match linkTable[calleeIdx]? with | some e => e.targetOff | none => 0
    let disp : Int := (targetOff : Int) - ((callPc + 5 : Nat) : Int)
    (argBs ++ [0xe8] ++ i32le disp ++ storeSlotBytes .rax dst) :: acc
  | .ifNz cond t e, pc, acc =>
    let thenLen := stmtByteLen t
    let elseLen := stmtByteLen e
    let hdr := loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (thenLen + 5 : Nat)
    let jmpBs := [0xe9] ++ i32le (elseLen : Nat)
    let accE := emitStmtChunksAcc linkTable e (pc + 17 + thenLen + 5) acc
    hdr :: emitStmtChunksAcc linkTable t (pc + 17) (jmpBs :: accE)
  | .forLoop countSlot iterSlot body, pc, acc =>
    let bodyLen := stmtByteLen body
    let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
               loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
               [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (bodyLen + 24 : Nat)
    let backDisp : Int := -((bodyLen + 49 : Nat) : Int)
    let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                 storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le backDisp
    hdr :: emitStmtChunksAcc linkTable body (pc + 35) (latch :: acc)
  | .pair s1 s2, pc, acc =>
    emitStmtChunksAcc linkTable s1 pc (emitStmtChunksAcc linkTable s2 (pc + stmtByteLen s1) acc)

def emitProgChunks (prog : ScalarCallProg) (linkTable : List LinkEntry) : List (List UInt8) :=
  prologueBytes prog.frameBytes ::
    emitStmtChunksAcc linkTable prog.body 40 [epilogueBytes prog.retSlot prog.frameBytes]

def align16 (n : Nat) : Nat := ((n + 15) / 16) * 16

def progByteLen (prog : ScalarCallProg) : Nat :=
  40 + stmtByteLen prog.body + 17

/-- Build a contiguous linked `.text` image `[caller | INT3-align16 | callee0 | INT3-align16 | ...]`. -/
def buildLinkedImage (callerBytes : List UInt8) (callees : List (Nat × List UInt8)) : List UInt8 :=
  callees.foldl (fun img (off, bs) =>
    let pad := if img.length ≤ off then List.replicate (off - img.length) 0xCC else []
    img ++ pad ++ bs) callerBytes

/-! ### Demo 1: Bounded Open-Addressed KV Lookup Caller (`fnv1a_hash_u8` + `bytes_eq_avx512`) -/

/-- Bounded open-addressed KV lookup caller:
  `int64_t kv_lookup(const uint8_t *key_ptr, uint64_t key_len, const uint8_t *table_ptr, uint64_t table_mask)`
  Each 32-byte table slot at `table_ptr + (idx << 5)` holds:
  `[+0] entry_hash`, `[+8] entry_key_ptr`, `[+16] entry_key_len`, `[+24] entry_val`.
  Calls separately certified `fnv1a_hash_u8` (callee 0) and `bytes_eq_avx512` (callee 1),
  probing up to 8 linear-probe slots and returning `entry_val` on hit or `0xFFFFFFFFFFFFFFFF` (`-1`) on miss. -/
def kvLookupProg : ScalarCallProg :=
  -- Slots:
  -- 0: key_ptr, 1: key_len, 2: table_ptr, 3: table_mask
  -- 4: h (fnv1a), 5: found, 6: result, 7: idx, 8: maxProbes(8), 9: iter
  -- 10: c0(0), 11: c1(1), 12: c5(5), 13: c8(8), 14: c16(16), 15: c24(24)
  -- 16: notFound, 17: byteOff, 18: ep, 19: eh, 20: hashEq, 21: eklen, 22: lenEq
  -- 23: ekptr, 24: eq, 25: nextIdx
  { numSlots := 26,
    frameBytes := 208, -- 26 * 8 = 208, 208 % 16 = 0!
    retSlot := 6,
    body := seqStmts [
      .setConst 10 0#64,
      .setConst 11 1#64,
      .setConst 12 5#64,
      .setConst 13 8#64,
      .setConst 14 16#64,
      .setConst 15 24#64,
      .setConst 5 0#64,
      .setConst 6 0xffffffffffffffff#64,
      .setConst 8 8#64,
      .call 4 0 fnv1aHashU8DefaultHash [0, 1],
      .binOp .band 7 4 3,
      .forLoop 8 9 (seqStmts [
        .binOp .eq 16 5 10,
        .ifNz 16 (seqStmts [
          .binOp .shl 17 7 12,
          .binOp .add 18 2 17,
          .load .u64 19 18 10,
          .binOp .eq 20 19 4,
          .ifNz 20 (seqStmts [
            .load .u64 21 18 14,
            .binOp .eq 22 21 1,
            .ifNz 22 (seqStmts [
              .load .u64 23 18 13,
              .call 24 1 bytesEqAvx512DefaultHash [0, 23, 1],
              .ifNz 24 (seqStmts [
                .load .u64 6 18 15,
                .copy 5 11
              ]) .nop
            ]) .nop
          ]) .nop,
          .binOp .add 25 7 11,
          .binOp .band 7 25 3
        ]) .nop
      ])
    ] }

def kvLookupFnvOff   : Nat := align16 (progByteLen kvLookupProg)
def kvLookupMemEqOff : Nat := align16 (kvLookupFnvOff + 47)

def kvLookupLinks : List LinkEntry :=
  [ { targetOff := kvLookupFnvOff,   contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash },
    { targetOff := kvLookupMemEqOff, contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash } ]

def kvLookupChunks : List (List UInt8) := emitProgChunks kvLookupProg kvLookupLinks

/-- **Demo 1 Theorem (ONE LINE — ZERO bespoke per-function Lean!)**:
Certifies `kvLookupProg` result, frame, ABI, and static stack bound (`224 B`) solely from
`fnv1aHashU8Contract` and `bytesEqAvx512Contract`! -/
theorem kvLookup_caller_refines :
    CallerRefinesAbstract kvLookupProg kvLookupLinks kvLookupChunks.flatten :=
  validateScalarCallProg_sound kvLookupProg kvLookupLinks kvLookupChunks rfl

theorem kvLookup_static_stack_bound :
    staticStackBound kvLookupProg kvLookupLinks = 224 := rfl

def kvLookupLinkedCallees : List LinkedCallee :=
  [ { targetOff := kvLookupFnvOff,
      contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash,
      calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,
      execFn := execFnv1aCallee,
      sound := fnv1a_hash_u8_callee_sound fnv1aHashU8DefaultHash },
    { targetOff := kvLookupMemEqOff,
      contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash,
      calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,
      execFn := execBytesEqCallee,
      sound := bytes_eq_avx512_callee_sound bytesEqAvx512DefaultHash } ]

/-- Compositional concrete linked-binary theorem for Demo 1 (ZERO unfolding of leaf proofs!). -/
theorem kvLookup_linked_binary_refines
    (linkedImage : List UInt8)
    (hlayout : LinkedImageLayout kvLookupChunks.flatten linkedImage kvLookupLinkedCallees)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 224 ≤ stackLimit)
    (hsafe : ProgSafe kvLookupProg kvLookupLinks
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let spec := evalScalarCallProg kvLookupProg kvLookupLinks init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary linkedImage kvLookupLinkedCallees steps (initCallLinkState init writable stackLimit) post ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 224 := by
  have hmap : kvLookupLinkedCallees.map LinkedCallee.toLinkEntry = kvLookupLinks := rfl
  have hwf : linkTableWellFormed (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) = true := by
    rw [hmap]; rfl
  have hfr : ∀ lc ∈ kvLookupLinkedCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [kvLookupLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact fnv1a_frame_preserving _
    · exact bytesEq_frame_preserving _
  have hcal : CallerRefinesAbstract kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry)
      kvLookupChunks.flatten := by
    rw [hmap]; exact kvLookup_caller_refines
  have hst : staticStackBound kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hmap, kvLookup_static_stack_bound]; exact hstack
  have hsf : ProgSafe kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := by
    rw [hmap]; exact hsafe
  have hres := compositional_call_link_sound kvLookupProg kvLookupLinkedCallees
    kvLookupChunks.flatten linkedImage hwf hlayout hcal hfr
    init writable stackLimit halign hst hsf
  dsimp only at hres
  rw [hmap, kvLookup_static_stack_bound] at hres
  exact hres

/-! ### Demo 2: Unseen `>= 2 KB` Ethernet / IPv4 / TCP Header Validator (`rfc1071_cksum_u8`) -/

/-- Helper: emit big-endian u16 load from `[baseSlot + offSlot]` into `dstSlot` using scratch `tmpSlot`. -/
private def loadU16Be (dst base off offPlus1 tmp1 tmp2 c8 : Nat) : ScalarCallStmt :=
  seqStmts [
    .load .u8 tmp1 base off,
    .binOp .shl tmp1 tmp1 c8,
    .load .u8 tmp2 base offPlus1,
    .binOp .bor dst tmp1 tmp2
  ]

/-- Real `>= 2 KB` Ethernet / IPv4 / TCP L2+L3+L4 packet header validator calling
separately certified `rfc1071_cksum_u8` TWICE (IPv4 header + TCP segment with pseudo-header):
  `int64_t net_hdr_validate(const uint8_t *pkt, uint64_t pkt_len, uint64_t expected_dport, uint64_t req_flags)`
  Returns `tcp_payload_len >= 0` on valid packet, or negative error code `-1 .. -13` on rejection:
  - `-1` : `pkt_len < 54` (truncated Ethernet+IPv4+TCP)
  - `-2` : `pkt_len > 65535` (oversized)
  - `-3` : all-zero destination MAC or multicast source MAC
  - `-4` : EtherType ≠ `0x0800` (non-IPv4)
  - `-5` : IPv4 version ≠ 4 or IHL < 5 or `14 + ihl_bytes + 20 > pkt_len`
  - `-6` : IPv4 `total_len < ihl_bytes + 20` or `14 + total_len > pkt_len`
  - `-7` : IPv4 fragmented (`(flags_frag & 0x3FFF) != 0`)
  - `-8` : IPv4 `ttl == 0` or `proto != 6` (TCP)
  - `-9` : IPv4 header checksum (`rfc1071_cksum_u8(pkt+14, ihl_bytes, 0)`) ≠ 0
  - `-10`: TCP `src_port == 0` or `dst_port == 0` or `expected_dport` mismatch
  - `-11`: TCP `data_offset < 20` or `data_offset > tcp_len` or reserved bits ≠ 0
  - `-12`: illegal TCP flag combination (Null, SYN+FIN, SYN+RST, FIN+RST, Xmas) or `req_flags` unmet
  - `-13`: TCP checksum (`rfc1071_cksum_u8(pkt+tcp_off, tcp_len, pseudo_sum)`) ≠ 0 -/
def netHdrValidate2kbProg : ScalarCallProg :=
  -- Slots 0..3: pkt_ptr, pkt_len, expected_dport, req_flags
  -- Slot 4: result, Slot 5: ok (1 while still valid)
  -- Constants slots 6..19:
  -- 6: c0, 7: c1, 8: c2, 9: c4, 10: c6, 11: c8, 12: c14, 13: c20, 14: c54, 15: c65535
  -- 16: c0800, 17: c0f, 18: c3fff, 19: c_tmp_const
  -- Working slots 20..47:
  { numSlots := 48,
    frameBytes := 384, -- 48 * 8 = 384, 384 % 16 = 0!
    retSlot := 4,
    body := seqStmts [
      -- Initialize constants & result
      .setConst 4 0#64,
      .setConst 5 1#64,
      .setConst 6 0#64,
      .setConst 7 1#64,
      .setConst 8 2#64,
      .setConst 9 4#64,
      .setConst 10 6#64,
      .setConst 11 8#64,
      .setConst 12 14#64,
      .setConst 13 20#64,
      .setConst 14 54#64,
      .setConst 15 65535#64,
      .setConst 16 0x0800#64,
      .setConst 17 0x0f#64,
      .setConst 18 0x3fff#64,
      -- Step 1: pkt_len >= 54
      .binOp .ult 20 1 14,
      .ifNz 20 (seqStmts [.setConst 4 0xffffffffffffffff#64, .copy 5 6]) .nop,
      -- Step 2: pkt_len <= 65535
      .ifNz 5 (seqStmts [
        .binOp .ult 20 15 1,
        .ifNz 20 (seqStmts [.setConst 4 0xfffffffffffffffe#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 3: Ethernet dst MAC != 00:00:00:00:00:00 and src MAC unicast ((b6 & 1) == 0)
      .ifNz 5 (seqStmts [
        .setConst 21 0#64, .load .u8 22 0 21,
        .setConst 21 1#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 2#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 3#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 4#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 5#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .binOp .eq 24 22 6,
        .load .u8 25 0 10, .binOp .band 25 25 7,
        .binOp .bor 24 24 25,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffffd#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 4: Ethernet EtherType == 0x0800
      .ifNz 5 (seqStmts [
        .setConst 21 12#64, .setConst 22 13#64,
        loadU16Be 23 0 21 22 24 25 11,
        .binOp .ne 24 23 16,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffffc#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 5: IPv4 version == 4, IHL >= 5, ihl_bytes = ihl << 2, 14 + ihl_bytes + 20 <= pkt_len
      .ifNz 5 (seqStmts [
        .load .u8 21 0 12,          -- byte[14]: ver/ihl
        .binOp .shr 22 21 9,        -- ver = b >> 4
        .binOp .ne 23 22 9,         -- ver != 4
        .binOp .band 24 21 17,      -- ihl = b & 0xF
        .setConst 19 5#64,
        .binOp .ult 25 24 19,       -- ihl < 5
        .binOp .bor 23 23 25,
        .binOp .shl 26 24 8,        -- slot 26 = ihl_bytes = ihl << 2
        .binOp .add 27 12 26,       -- slot 27 = tcp_off = 14 + ihl_bytes
        .binOp .add 28 27 13,       -- 14 + ihl_bytes + 20
        .binOp .ult 25 1 28,        -- pkt_len < 14 + ihl_bytes + 20
        .binOp .bor 23 23 25,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffffb#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 6: IPv4 total_len >= ihl_bytes + 20 and 14 + total_len <= pkt_len
      .ifNz 5 (seqStmts [
        .setConst 21 16#64, .setConst 22 17#64,
        loadU16Be 29 0 21 22 24 25 11, -- slot 29 = total_len
        .binOp .add 23 26 13,          -- ihl_bytes + 20
        .binOp .ult 24 29 23,          -- total_len < ihl_bytes + 20
        .binOp .add 25 12 29,          -- 14 + total_len
        .binOp .ult 23 1 25,           -- pkt_len < 14 + total_len
        .binOp .bor 24 24 23,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffffa#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 7: IPv4 non-fragmented ((flags_frag & 0x3FFF) == 0)
      .ifNz 5 (seqStmts [
        .setConst 21 20#64, .setConst 22 21#64,
        loadU16Be 23 0 21 22 24 25 11,
        .binOp .band 23 23 18,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff9#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 8: IPv4 TTL > 0 and Protocol == 6 (TCP)
      .ifNz 5 (seqStmts [
        .setConst 21 22#64, .load .u8 22 0 21, -- TTL
        .binOp .eq 23 22 6,
        .setConst 21 23#64, .load .u8 24 0 21, -- Proto
        .binOp .ne 25 24 10,
        .binOp .bor 23 23 25,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff8#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 9: CALL #1 — IPv4 Header Checksum via separately certified `rfc1071_cksum_u8`!
      .ifNz 5 (seqStmts [
        .binOp .add 30 0 12, -- slot 30 = pkt + 14
        .call 31 0 rfc1071CksumU8DefaultHash [30, 26, 6],
        .ifNz 31 (seqStmts [.setConst 4 0xfffffffffffffff7#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 10: TCP src_port != 0, dst_port != 0, optional expected_dport match
      .ifNz 5 (seqStmts [
        .binOp .sub 32 29 26,          -- slot 32 = tcp_len = total_len - ihl_bytes
        .binOp .add 21 27 7,           -- tcp_off + 1
        loadU16Be 33 0 27 21 24 25 11, -- slot 33 = src_port
        .binOp .add 21 27 8,           -- tcp_off + 2
        .setConst 19 3#64, .binOp .add 22 27 19, -- tcp_off + 3
        loadU16Be 34 0 21 22 24 25 11, -- slot 34 = dst_port
        .binOp .eq 23 33 6,
        .binOp .eq 24 34 6,
        .binOp .bor 23 23 24,
        .ifNz 2 (seqStmts [
          .binOp .ne 24 34 2,
          .binOp .bor 23 23 24
        ]) .nop,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff6#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 11: TCP data offset >= 20, <= tcp_len, reserved bits (byte12 & 0x0E) == 0
      .ifNz 5 (seqStmts [
        .setConst 19 12#64, .binOp .add 21 27 19,
        .load .u8 22 0 21,             -- tcp[12]
        .binOp .shr 23 22 9,           -- doff_words
        .binOp .shl 35 23 8,           -- slot 35 = tcp_doff = doff_words << 2
        .binOp .ult 24 35 13,          -- tcp_doff < 20
        .binOp .ult 25 32 35,          -- tcp_len < tcp_doff
        .binOp .bor 24 24 25,
        .setConst 19 0x0e#64,
        .binOp .band 25 22 19,         -- reserved bits != 0
        .binOp .bor 24 24 25,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffff5#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 12: TCP flags sanity (reject Null, SYN+FIN, SYN+RST, FIN+RST, Xmas, unmet req_flags)
      .ifNz 5 (seqStmts [
        .setConst 19 13#64, .binOp .add 21 27 19,
        .load .u8 36 0 21,             -- slot 36 = tcp_flags
        .binOp .eq 23 36 6,            -- Null scan (flags == 0)
        .setConst 19 3#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- SYN+FIN
        .setConst 19 6#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- SYN+RST
        .setConst 19 5#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- FIN+RST
        .setConst 19 0x29#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- Xmas
        .ifNz 3 (seqStmts [
          .binOp .band 24 36 3,
          .binOp .ne 25 24 3,
          .binOp .bor 23 23 25
        ]) .nop,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff4#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 13 & 14: IPv4/TCP pseudo-header sum + CALL #2 to `rfc1071_cksum_u8`!
      .ifNz 5 (seqStmts [
        .setConst 21 26#64, .setConst 22 27#64, loadU16Be 37 0 21 22 24 25 11, -- src_ip hi
        .setConst 21 28#64, .setConst 22 29#64, loadU16Be 38 0 21 22 24 25 11, -- src_ip lo
        .setConst 21 30#64, .setConst 22 31#64, loadU16Be 39 0 21 22 24 25 11, -- dst_ip hi
        .setConst 21 32#64, .setConst 22 33#64, loadU16Be 40 0 21 22 24 25 11, -- dst_ip lo
        .binOp .add 41 37 38,
        .binOp .add 41 41 39,
        .binOp .add 41 41 40,
        .binOp .add 41 41 10,          -- + proto (6)
        .binOp .add 41 41 32,          -- + tcp_len (slot 41 = pseudo_sum < 2^19 < 2^32!)
        .binOp .add 42 0 27,           -- slot 42 = pkt + tcp_off
        .call 43 0 rfc1071CksumU8DefaultHash [42, 32, 41],
        .ifNz 43 (seqStmts [.setConst 4 0xfffffffffffffff3#64, .copy 5 6]) (seqStmts [
          -- Valid packet: return tcp_payload_len = tcp_len - tcp_doff!
          .binOp .sub 4 32 35
        ])
      ]) .nop
    ] }

def netHdrCksumOff : Nat := align16 (progByteLen netHdrValidate2kbProg)

def netHdrValidate2kbLinks : List LinkEntry :=
  [ { targetOff := netHdrCksumOff, contract := rfc1071CksumU8Contract rfc1071CksumU8DefaultHash } ]

def netHdrValidate2kbChunks : List (List UInt8) :=
  emitProgChunks netHdrValidate2kbProg netHdrValidate2kbLinks

/-- Confirm Demo 2 is genuinely `>= 2 KB` (`>= 2048` bytes) of x86_64 machine code! -/
theorem netHdrValidate2kb_ge_2kb : 2048 ≤ progByteLen netHdrValidate2kbProg := by decide

/-- **Demo 2 Theorem (ONE LINE — ZERO bespoke per-function Lean!)**:
Certifies the entire `>= 2 KB` Ethernet/IPv4/TCP validator solely from `rfc1071CksumU8Contract`! -/
theorem netHdrValidate2kb_caller_refines :
    CallerRefinesAbstract netHdrValidate2kbProg netHdrValidate2kbLinks netHdrValidate2kbChunks.flatten :=
  validateScalarCallProg_sound netHdrValidate2kbProg netHdrValidate2kbLinks netHdrValidate2kbChunks rfl

theorem netHdrValidate2kb_static_stack_bound :
    staticStackBound netHdrValidate2kbProg netHdrValidate2kbLinks = 400 := rfl

def netHdrLinkedCallees : List LinkedCallee :=
  [ { targetOff := netHdrCksumOff,
      contract := rfc1071CksumU8Contract rfc1071CksumU8DefaultHash,
      calleeBytes := X86_64CksumSem.rfc1071CksumBytes,
      execFn := execCksumCallee,
      sound := rfc1071_cksum_u8_callee_sound rfc1071CksumU8DefaultHash } ]

theorem netHdrValidate2kb_linked_binary_refines
    (linkedImage : List UInt8)
    (hlayout : LinkedImageLayout netHdrValidate2kbChunks.flatten linkedImage netHdrLinkedCallees)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 400 ≤ stackLimit)
    (hsafe : ProgSafe netHdrValidate2kbProg netHdrValidate2kbLinks
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let spec := evalScalarCallProg netHdrValidate2kbProg netHdrValidate2kbLinks
      init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary linkedImage netHdrLinkedCallees steps (initCallLinkState init writable stackLimit) post ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 400 := by
  have hmap : netHdrLinkedCallees.map LinkedCallee.toLinkEntry = netHdrValidate2kbLinks := rfl
  have hwf : linkTableWellFormed (netHdrLinkedCallees.map LinkedCallee.toLinkEntry) = true := by
    rw [hmap]; rfl
  have hfr : ∀ lc ∈ netHdrLinkedCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [netHdrLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    subst hlc
    exact rfc1071_frame_preserving _
  have hcal : CallerRefinesAbstract netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry)
      netHdrValidate2kbChunks.flatten := by
    rw [hmap]; exact netHdrValidate2kb_caller_refines
  have hst : staticStackBound netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hmap, netHdrValidate2kb_static_stack_bound]; exact hstack
  have hsf : ProgSafe netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := by
    rw [hmap]; exact hsafe
  have hres := compositional_call_link_sound netHdrValidate2kbProg netHdrLinkedCallees
    netHdrValidate2kbChunks.flatten linkedImage hwf hlayout hcal hfr
    init writable stackLimit halign hst hsf
  dsimp only at hres
  rw [hmap, netHdrValidate2kb_static_stack_bound] at hres
  exact hres

/-! ### Demo 3: Linear Scaling Sweep (`~512 B`, `~2 KB`, `~4 KB`) -/

private def oneMixRound : ScalarCallStmt :=
  seqStmts [
    .binOp .add 4 4 5,
    .binOp .bxor 4 4 7,
    .binOp .mul 4 4 8,
    .binOp .shr 6 4 9,
    .binOp .bxor 4 4 6
  ]

private def repeatStmtFuel : Nat → Nat → ScalarCallStmt → ScalarCallStmt
  | 0, _, _ => .nop
  | _, 0, _ => .nop
  | _, 1, s => s
  | fuel + 1, n, s =>
    let half := n / 2
    .pair (repeatStmtFuel fuel half s) (repeatStmtFuel fuel (n - half) s)

private def repeatStmt (n : Nat) (s : ScalarCallStmt) : ScalarCallStmt :=
  repeatStmtFuel 16 n s

/-- Parameterized caller generator for the `512 B` / `2 KB` / `4 KB` linear scaling sweep:
calls `fnv1a_hash_u8` + `rfc1071_cksum_u8` and mixes results across `nRounds` balanced rounds. -/
def mkScaleCallerProg (nRounds : Nat) : ScalarCallProg :=
  { numSlots := 10,
    frameBytes := 80, -- 10 * 8 = 80, 80 % 16 = 0
    retSlot := 4,
    body := .pair (seqStmts [
      .setConst 6 0#64,
      .setConst 7 0x9e3779b97f4a7c15#64,
      .setConst 8 0xbf58476d1ce4e5b9#64,
      .setConst 9 13#64,
      .call 4 0 fnv1aHashU8DefaultHash [0, 1],
      .call 5 1 rfc1071CksumU8DefaultHash [0, 1, 6]
    ]) (repeatStmt nRounds oneMixRound) }

def mkScaleLinks (p : ScalarCallProg) : List LinkEntry :=
  let o0 := align16 (progByteLen p)
  let o1 := align16 (o0 + 47)
  [ { targetOff := o0, contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash },
    { targetOff := o1, contract := rfc1071CksumU8Contract rfc1071CksumU8DefaultHash } ]

def scale512bProg : ScalarCallProg := mkScaleCallerProg 3   -- 595 B
def scale2kbProg  : ScalarCallProg := mkScaleCallerProg 14  -- 2,091 B
def scale4kbProg  : ScalarCallProg := mkScaleCallerProg 29  -- 4,131 B

def scale512bLinks : List LinkEntry := mkScaleLinks scale512bProg
def scale2kbLinks  : List LinkEntry := mkScaleLinks scale2kbProg
def scale4kbLinks  : List LinkEntry := mkScaleLinks scale4kbProg

def scale512bChunks : List (List UInt8) := emitProgChunks scale512bProg scale512bLinks
def scale2kbChunks  : List (List UInt8) := emitProgChunks scale2kbProg scale2kbLinks
def scale4kbChunks  : List (List UInt8) := emitProgChunks scale4kbProg scale4kbLinks

theorem scale512b_size_ok : 512 ≤ progByteLen scale512bProg := by decide
theorem scale2kb_size_ok  : 2048 ≤ progByteLen scale2kbProg := by decide
theorem scale4kb_size_ok  : 4096 ≤ progByteLen scale4kbProg := by decide

theorem scale512b_caller_refines :
    CallerRefinesAbstract scale512bProg scale512bLinks scale512bChunks.flatten :=
  validateScalarCallProg_sound scale512bProg scale512bLinks scale512bChunks rfl

theorem scale2kb_caller_refines :
    CallerRefinesAbstract scale2kbProg scale2kbLinks scale2kbChunks.flatten :=
  validateScalarCallProg_sound scale2kbProg scale2kbLinks scale2kbChunks rfl

theorem scale4kb_caller_refines :
    CallerRefinesAbstract scale4kbProg scale4kbLinks scale4kbChunks.flatten :=
  validateScalarCallProg_sound scale4kbProg scale4kbLinks scale4kbChunks rfl

/-! ### Fail-Closed Negative Controls (ALL Machine-Proved!) -/

/-- Flip 1 bit in a chunk list at `(chunkIdx, byteIdx)`. -/
private def tamperChunkBit (chunks : List (List UInt8)) (cIdx bIdx : Nat) : List (List UInt8) :=
  chunks.mapIdx fun i ch =>
    if i == cIdx then ch.mapIdx fun j b => if j == bIdx then b ^^^ 1 else b
    else ch

/-- Negative Control 1: 1-bit tamper in `call rel32` displacement -> rejected fail-closed! -/
theorem neg_tampered_call_rel32 :
    validateScalarCallProg scale512bProg scale512bLinks (tamperChunkBit scale512bChunks 5 17) = false := rfl

/-- Negative Control 2: wrong callee BLAKE3 hash -> rejected fail-closed! -/
def wrongHashLinks : List LinkEntry :=
  [ { targetOff := kvLookupFnvOff,   contract := fnv1aHashU8Contract "0000000000000000000000000000000000000000000000000000000000000000" },
    { targetOff := kvLookupMemEqOff, contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash } ]

theorem neg_wrong_callee_hash :
    validateScalarCallProg kvLookupProg wrongHashLinks kvLookupChunks = false := rfl

/-- Negative Control 3: callee arity mismatch -> rejected fail-closed! -/
def wrongArityProg : ScalarCallProg :=
  { numSlots := 4, frameBytes := 32, retSlot := 0,
    body := .call 0 0 fnv1aHashU8DefaultHash [0, 1, 2] } -- fnv1a has arity 2, not 3!

theorem neg_arity_mismatch :
    validateScalarCallProg wrongArityProg kvLookupLinks (emitProgChunks wrongArityProg kvLookupLinks) = false := rfl

/-- Negative Control 4: misaligned stack frame (`frameBytes % 16 ≠ 0`) -> rejected fail-closed! -/
def misalignedFrameProg : ScalarCallProg :=
  { numSlots := 4, frameBytes := 40, retSlot := 0, body := .nop }

theorem neg_misaligned_frame :
    validateScalarCallProg misalignedFrameProg [] (emitProgChunks misalignedFrameProg []) = false := rfl

/-- Negative Control 5: stack overflow at `call rel32` is blocked fail-closed (no valid step)! -/
theorem neg_stack_overflow_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (disp : BitVec 32)
    (targetOff : Nat) (c : CalleeContract)
    (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
    (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
    (hlink : linkEnv (BitVec.ofNat 64 targetOff) = some c)
    (hoverflow : st.stackLimit < st.stackDepth + 8 + c.calleeStackBytes) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | callRel32 _ hdec' htarget' hlink' _ hlim _ =>
    rw [hdec] at hdec'
    injection hdec' with hpair
    injection hpair with hdisp _
    cases hdisp
    have ht_eq : targetOff = _ := Int.ofNat.inj (htarget.symm.trans htarget')
    subst ht_eq
    rw [hlink] at hlink'
    injection hlink' with hc
    subst hc
    omega
  | _ => simp_all

/-- Negative Control 6: out-of-bounds `load` is blocked fail-closed (no valid step)! -/
theorem neg_oob_load_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (w : LoadWidth) (ilen : Nat)
    (hdec : decodeCallLinkAt code st.pc = some (.loadMem w, ilen))
    (hoob : inAnyRangeSpanB (st.rdi + st.rcx) w.byteWidth st.readable = false) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | loadMem _ hdec' hauth =>
    rw [hdec] at hdec'
    injection hdec' with hpair
    injection hpair with hw _
    cases hw
    rw [hoob] at hauth
    exact Bool.noConfusion hauth
  | _ => simp_all

/-- Negative Control 7: unlinked `call rel32` target (`linkEnv target = none`) is blocked fail-closed! -/
theorem neg_unlinked_call_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (disp : BitVec 32)
    (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
    (hunlinked : ∀ t : Nat, (st.pc + 5 : Int) + disp.toInt = (t : Int) →
      linkEnv (BitVec.ofNat 64 t) = none) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | callRel32 _ hdec' htarget' hlink' _ _ _ =>
    rw [hdec] at hdec'
    injection hdec' with hpair
    injection hpair with hdisp _
    cases hdisp
    rw [hunlinked _ htarget'] at hlink'
    cases hlink'
  | _ => simp_all

/-- Negative Control 8: misaligned `rsp % 16 ≠ 0` at `call rel32` is blocked fail-closed! -/
theorem neg_misaligned_rsp_call_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (disp : BitVec 32)
    (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
    (hmis : st.rsp.toNat % 16 ≠ 0) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | callRel32 _ _ _ _ halign _ _ => exact hmis halign
  | _ => simp_all

end X86_64CallLinkSem
