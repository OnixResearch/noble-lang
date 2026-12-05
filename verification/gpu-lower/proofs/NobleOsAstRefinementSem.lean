/-
  NobleOsAstRefinementSem.lean
  ============================
  Round 2 Track 2 (Zero-Gap Spec-to-AST-to-Machine-Bytes Lean 4.35 Proof):
  Closes the final equality link between concrete, executable `StoreWorldProg` ASTs
  of Pure Noble OS security-critical kernels (`os_cap_arena`, `os_sip_exec`,
  `os_mesh_proto`), their high-level security invariants in `NobleOsInvariantsSem`,
  and their ACTUAL compiled x86-64 machine-code bytes emitted by
  `noble-lower compile-store-world` — composed directly with
  `X86_64StoreWorldSem.validateStoreWorldLinked_sound` and
  `X86_64StoreWorldSem.checkStoreWorldSafe_sound`!

  Three Concrete Pure Noble OS Kernels (4,358 bytes total genuine `noble-lower` x86-64 bytes):
    1. `capAttenuateProg`      (975 B, 37 slots, 312 B static stack)
       - `os_cap_arena` `ATTENUATE`: monotone non-escalation `(rights' &&& ~~~rights) = 0#64`
         from `NobleOsInvariantsSem.os_cap_attenuate_monotone` down to hardware `post.mem`.
    2. `sipHotswapMigrateProg` (2,694 B, 78 slots, 632 B static stack)
       - `os_sip_exec` `HOTSWAP` (`c_new ⊑ c_old`) + `TRANSITION_MIGRATE` (no-split-brain
         absorbing `TRANSFERRED (3)` state returning `-17`), including universal multi-step
         trace preservation and hardware `post.rax` / `post.mem` certification.
    3. `meshDelegateProg`      (689 B, 22 slots, 184 B static stack)
       - `os_mesh_proto` `DELEGATE_CAP`: exact refinement of `NobleOsInvariantsSem.meshDelegateCap`
         and `os_mesh_delegate_attenuated_and_bounded` down to hardware `post.rax` / `post.mem`.

  Verification Discipline:
    - ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `bv_decide`.
    - `#print axioms` on EVERY exported theorem is strictly a subset of
      `["propext", "Classical.choice", "Quot.sound"]`.
    - Passes strict `ulimit -s 8192` `nanoda_bin` (8 MiB stack) AND `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem
import NobleOsInvariantsSem

namespace NobleOsAstRefinementSem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOsInvariantsSem

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 0: Pure Kernel BitVec64, Disjointness & O(N) Symbolic-Step Helpers
    ============================================================================ -/

private theorem bv64_bool_and (a b : Bool) :
    ((if a then (1#64 : BitVec 64) else 0#64) &&& (if b then 1#64 else 0#64)) =
    (if a && b then 1#64 else 0#64) := by
  cases a <;> cases b <;> rfl

private theorem bv64_bool_or (a b : Bool) :
    ((if a then (1#64 : BitVec 64) else 0#64) ||| (if b then 1#64 else 0#64)) =
    (if a || b then 1#64 else 0#64) := by
  cases a <;> cases b <;> rfl

private theorem bv64_bool_bne_zero (a : Bool) :
    ((if a then (1#64 : BitVec 64) else 0#64) != 0#64) = a := by
  cases a <;> rfl

private theorem bv64_self_and_not_self (x : BitVec 64) : (x &&& ~~~x) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

private theorem bv64_and_mask_zero_right {a b m : BitVec 64} (hb : (b &&& m) = 0#64) :
    ((a &&& b) &&& m) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbi := congrArg (fun v : BitVec 64 => v.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbi ⊢
  cases hm : m.getLsbD i
  · simp
  · rw [hm] at hbi
    simp at hbi
    simp [hbi]

private theorem bv64_sub1_ult_iff (x y : BitVec 64) :
    BitVec.ult (x - 1#64) y = true ↔ (1 ≤ x.toNat ∧ x.toNat ≤ y.toNat) := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1]
  by_cases hx0 : x.toNat = 0
  · rw [hx0]; omega
  · omega

private theorem readU64_writeU64_add_disjoint (m : Mem) (base : BitVec 64) (off1 off2 : Nat)
    (v : BitVec 64) (h1 : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (hbound : off1 < 2048 ∧ off2 < 2048) :
    readU64 (writeU64 m (base + BitVec.ofNat 64 off1) v) (base + BitVec.ofNat 64 off2) =
    readU64 m (base + BitVec.ofNat 64 off2) := by
  have hcond := NobleMemSem.readU64_writeU64Cond_disjoint true m
    (base + BitVec.ofNat 64 off1) (base + BitVec.ofNat 64 off2) v
  apply hcond
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb := base.isLt
  omega

private theorem bv64_shl7_and_0x180_cases (x : BitVec 64) :
    let off := ((x <<< 7) &&& 0x180#64)
    off = 0#64 ∨ off = 128#64 ∨ off = 256#64 ∨ off = 384#64 := by
  dsimp only
  have hlt : (((x <<< 7) &&& 0x180#64).toNat) ≤ 384 := by
    rw [BitVec.toNat_and]
    have hle : (x <<< 7).toNat &&& (0x180#64 : BitVec 64).toNat ≤ (0x180#64 : BitVec 64).toNat :=
      Nat.and_le_right
    have h384 : (0x180#64 : BitVec 64).toNat = 384 := rfl
    omega
  have hlow : ∀ i : Nat, i < 7 → (((x <<< 7) &&& 0x180#64).getLsbD i) = false := by
    intro i hi
    simp only [BitVec.getLsbD_and]
    have hmask : (0x180#64 : BitVec 64).getLsbD i = false := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => omega
    rw [hmask, Bool.and_false]
  have hmod : (((x <<< 7) &&& 0x180#64).toNat) % 128 = 0 := by
    have hdiv : ∀ n : Nat, (∀ i < 7, n.testBit i = false) → n % 128 = 0 := by
      intro n hn
      have h0 := hn 0 (by omega)
      have h1 := hn 1 (by omega)
      have h2 := hn 2 (by omega)
      have h3 := hn 3 (by omega)
      have h4 := hn 4 (by omega)
      have h5 := hn 5 (by omega)
      have h6 := hn 6 (by omega)
      simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h0 h1 h2 h3 h4 h5 h6
      omega
    apply hdiv
    intro i hi
    exact hlow i hi
  have hval : ((x <<< 7) &&& 0x180#64).toNat = 0 ∨
              ((x <<< 7) &&& 0x180#64).toNat = 128 ∨
              ((x <<< 7) &&& 0x180#64).toNat = 256 ∨
              ((x <<< 7) &&& 0x180#64).toNat = 384 := by omega
  rcases hval with h | h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; exact BitVec.eq_of_toNat_eq h

private theorem bv64_sh5_mod : (5#64 : BitVec 64).toNat % 64 = 5 := rfl
private theorem bv64_sh7_mod : (7#64 : BitVec 64).toNat % 64 = 7 := rfl

/-! ### O(N) Opaque-Environment Linear Evaluator for `StoreWorldProg`
Flattens balanced `.pair` trees with an accumulator and introduces fresh opaque `SlotEnv`
variables at each step so Lean's call-by-name kernel never duplicates `updateSlot` closures. -/

private def flattenSWGo : StoreWorldStmt → List StoreWorldStmt → List StoreWorldStmt
  | .pair a b, acc => flattenSWGo a (flattenSWGo b acc)
  | s, acc => s :: acc

private def flattenSW (s : StoreWorldStmt) : List StoreWorldStmt :=
  flattenSWGo s []

private def evalSWList (lt : List LinkEntry) : List StoreWorldStmt → SlotEnv → World → SlotEnv × World
  | [], env, w => (env, w)
  | s :: ss, env, w =>
    let r := evalStoreWorldStmt lt s env w
    evalSWList lt ss r.1 r.2

private def evalSWRet (lt : List LinkEntry) (retSlot : Nat) (ss : List StoreWorldStmt)
    (env : SlotEnv) (w : World) : BitVec 64 × Mem :=
  let r := evalSWList lt ss env w
  (r.1 retSlot, r.2.mem)

private theorem evalSWList_flattenSWGo (lt : List LinkEntry) (s : StoreWorldStmt)
    (acc : List StoreWorldStmt) (env : SlotEnv) (w : World) :
    evalSWList lt (flattenSWGo s acc) env w =
    let r := evalStoreWorldStmt lt s env w
    evalSWList lt acc r.1 r.2 := by
  induction s generalizing acc env w with
  | pair a b iha ihb =>
    simp only [flattenSWGo, evalStoreWorldStmt]
    rw [iha, ihb]
  | _ => rfl

private theorem evalStoreWorldProg_eq_evalSWRet (prog : StoreWorldProg) (lt : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    evalStoreWorldProg prog lt a0 a1 a2 a3 mem =
    evalSWRet lt prog.retSlot (flattenSW prog.body) (initSlotEnv a0 a1 a2 a3) { mem := mem } := by
  unfold evalStoreWorldProg evalSWRet flattenSW
  rw [evalSWList_flattenSWGo]
  rfl

private theorem step_nop {lt retSlot ss env w rhs}
    (h : evalSWRet lt retSlot ss env w = rhs) :
    evalSWRet lt retSlot (.nop :: ss) env w = rhs := h

private theorem step_setConst {lt retSlot d imm ss env w rhs}
    (h : ∀ env' : SlotEnv, env' d = imm → (∀ k, k ≠ d → env' k = env k) →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.setConst d imm :: ss) env w = rhs :=
  h (updateSlot env d imm) (by simp [updateSlot]) (fun k hk => by simp [updateSlot, beq_false_of_ne hk])

private theorem step_copy {lt retSlot d src ss env w v rhs}
    (hsrc : env src = v)
    (h : ∀ env' : SlotEnv, env' d = v → (∀ k, k ≠ d → env' k = env k) →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.copy d src :: ss) env w = rhs :=
  h (updateSlot env d (env src)) (by simp [updateSlot, hsrc]) (fun k hk => by simp [updateSlot, beq_false_of_ne hk])

private theorem step_binOp {lt retSlot op d l r ss env w vl vr rhs}
    (hl : env l = vl) (hr : env r = vr)
    (h : ∀ env' : SlotEnv, env' d = evalScalarBinOp op vl vr → (∀ k, k ≠ d → env' k = env k) →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.binOp op d l r :: ss) env w = rhs :=
  h (updateSlot env d (evalScalarBinOp op (env l) (env r)))
    (by simp [updateSlot, hl, hr]) (fun k hk => by simp [updateSlot, beq_false_of_ne hk])

private theorem step_load_u64 {lt retSlot rc d b i ss env w vb vi rhs}
    (hb : env b = vb) (hi : env i = vi)
    (h : ∀ env' : SlotEnv, env' d = readU64 w.mem (vb + vi) → (∀ k, k ≠ d → env' k = env k) →
      evalSWRet lt retSlot ss env' w = rhs) :
    evalSWRet lt retSlot (.load rc .u64 d b i :: ss) env w = rhs :=
  h (updateSlot env d (readU64 w.mem (env b + env i)))
    (by simp [updateSlot, hb, hi]) (fun k hk => by simp [updateSlot, beq_false_of_ne hk])

private theorem step_store_u64 {lt retSlot rc b i v ss env w vb vi vv rhs}
    (hb : env b = vb) (hi : env i = vi) (hv : env v = vv)
    (h : evalSWRet lt retSlot ss env { mem := writeU64 w.mem (vb + vi) vv } = rhs) :
    evalSWRet lt retSlot (.store rc .u64 b i v :: ss) env w = rhs := by
  simpa [evalSWRet, evalSWList, evalStoreWorldStmt, writeStoreWidth, hb, hi, hv] using h

private theorem step_ifNz {lt retSlot c t e ss env w vc rhs}
    (hc : env c = vc)
    (ht : (vc != 0#64) = true → evalSWRet lt retSlot (flattenSWGo t ss) env w = rhs)
    (he : (vc != 0#64) = false → evalSWRet lt retSlot (flattenSWGo e ss) env w = rhs) :
    evalSWRet lt retSlot (.ifNz c t e :: ss) env w = rhs := by
  unfold evalSWRet
  simp only [evalSWList, evalStoreWorldStmt, hc]
  cases hb : (vc != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h' := he hb
    unfold evalSWRet at h'
    rwa [evalSWList_flattenSWGo] at h'
  · simp only [↓reduceIte]
    have h' := ht hb
    unfold evalSWRet at h'
    rwa [evalSWList_flattenSWGo] at h'

private theorem step_done {lt retSlot env w rv}
    (hr : env retSlot = rv) :
    evalSWRet lt retSlot [] env w = (rv, w.mem) := by
  simp [evalSWRet, evalSWList, hr]

private theorem keep_slot {env env' : SlotEnv} {d k : Nat} {v : BitVec 64}
    (hother : ∀ j, j ≠ d → env' j = env j) (hk : env k = v) (hne : k ≠ d := by decide) :
    env' k = v := by
  rw [hother k hne, hk]

/-! ============================================================================
    SECTION 1: `capAttenuateProg` (`os_cap_arena` `ATTENUATE`, 975 B x86-64)
    ============================================================================ -/

/-- Exact `StoreWorldProg` AST for `os_cap_arena` `ATTENUATE` (37 slots, 304 B frame,
312 B static stack), lowered directly from `os_cap_attenuate.nssa`. -/
def capAttenuateProg : StoreWorldProg where
  numSlots := 37
  frameBytes := 304
  retSlot := 35
  body :=
    (.pair
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 4 (0x0#64))
              (.setConst 5 (0x1#64)))
            (.pair
              (.setConst 6 (0x5#64))
              (.setConst 7 (0x8#64))))
          (.pair
            (.pair
              (.setConst 8 (0x10#64))
              (.setConst 9 (0x20#64)))
            (.pair
              (.setConst 10 (0x3e0#64))
              (.setConst 11 (0xffffffffffffffe0#64)))))
        (.pair
          (.pair
            (.pair
              (.setConst 12 (0xffffffffffffffe2#64))
              (.setConst 13 (0x40#64)))
            (.pair
              (.binOp .add 14 0 13)
              (.setConst 15 (0x50#64))))
          (.pair
            (.pair
              (.binOp .add 16 0 15)
              (.setConst 17 (0x58#64)))
            (.pair
              (.binOp .add 18 0 17)
              (.load .ram .u64 19 1 4)))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.load .ram .u64 20 1 7)
              (.load .ram .u64 21 1 8))
            (.pair
              (.binOp .ult 22 19 9)
              (.binOp .shl 23 19 6)))
          (.pair
            (.pair
              (.binOp .band 24 23 10)
              (.load .ram .u64 25 14 24))
            (.pair
              (.load .ram .u64 26 16 24)
              (.load .ram .u64 27 18 24))))
        (.pair
          (.pair
            (.pair
              (.binOp .eq 28 25 5)
              (.binOp .eq 29 27 20))
            (.pair
              (.binOp .band 30 22 28)
              (.binOp .band 31 30 29)))
          (.pair
            (.pair
              (.binOp .band 32 21 11)
              (.binOp .eq 33 32 4))
            (.pair
              (.binOp .band 34 31 33)
              (.pair
                (.setConst 35 (0xffffffffffffffe2#64))
                (.ifNz 34
                  (.pair
                    (.pair
                      (.binOp .band 36 26 21)
                      (.store .ram .u64 1 9 36))
                    (.pair
                      (.store .ram .u64 16 24 36)
                      (.copy 35 4)))
                  (.copy 35 12))))))))

/-- Exact 975-byte compiled x86-64 machine-code image emitted by
`noble-lower compile-store-world` for `capAttenuateProg`, chunked into `<= 64 B` blocks. -/
def capAttenuateChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x30, 0x01, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04],
  [0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc],
  [0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0],
  [0x0f, 0x84, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc],
  [0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x30, 0x01, 0x00, 0x00, 0x5b, 0xc3]
]

/-- Consumer-owned entry extent precondition for `capAttenuateProg`:
`%arena` (arg 0) writable 2048 B, `%io` (arg 1) writable 64 B. -/
def capAttenuateEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 2048), (1, 64)]
  hasWorldToken := true

/-- Masked slot byte offset `(slotIdx << 5) & 0x3E0` matching `os_cap_arena.nssa`. -/
@[simp] def capSlotOff (slotIdx : BitVec 64) : BitVec 64 :=
  (slotIdx <<< 5) &&& 0x3E0#64

/-- Slot `in_use` address `(arena + 64) + capSlotOff slotIdx`. -/
@[simp] def capSlotInUseAddr (arena slotIdx : BitVec 64) : BitVec 64 :=
  (arena + 64#64) + capSlotOff slotIdx

/-- Slot `rights` address `(arena + 80) + capSlotOff slotIdx`. -/
@[simp] def capSlotRightsAddr (arena slotIdx : BitVec 64) : BitVec 64 :=
  (arena + 80#64) + capSlotOff slotIdx

/-- Slot `epoch` address `(arena + 88) + capSlotOff slotIdx`. -/
@[simp] def capSlotEpochAddr (arena slotIdx : BitVec 64) : BitVec 64 :=
  (arena + 88#64) + capSlotOff slotIdx

/-- **Theorem 1.1 (`capAttenuateProg_validated`)**:
Reflective linked-binary validation of the actual 975-byte `noble-lower` x86-64 machine code
against `capAttenuateProg`, discharged purely by kernel `rfl`. -/
theorem capAttenuateProg_validated :
    validateStoreWorldLinked capAttenuateProg [] capAttenuateChunks capAttenuateChunks = true := rfl

/-- **Theorem 1.2 (`capAttenuateProg_safe`)**:
Reflective memory, region-class (`.ram`), and linear-`World` safety check of
`capAttenuateProg`, discharged purely by kernel `rfl`. -/
theorem capAttenuateProg_safe :
    checkStoreWorldSafe capAttenuateProg [] capAttenuateEntryPre = true := rfl

/-- **Theorem 1.3 (`capAttenuateProg_static_stack_bound`)**:
Exact static stack bound of `capAttenuateProg` (`8 B push rbx + 304 B frame = 312 B`). -/
theorem capAttenuateProg_static_stack_bound :
    swStaticStackBound capAttenuateProg [] = 312 := rfl

/-- **Theorem 1.4 (`capAttenuateProg_ast_exact`)**:
Exact closed-form evaluation of `evalStoreWorldProg capAttenuateProg [] arena io op arg mem`
for ALL inputs and arbitrary initial memory `mem`. -/
theorem capAttenuateProg_ast_exact (arena io op arg : BitVec 64) (mem : Mem) :
    let a0 := readU64 mem io
    let a1 := readU64 mem (io + 8#64)
    let a2 := readU64 mem (io + 16#64)
    let hUse := readU64 mem (capSlotInUseAddr arena a0)
    let hRig := readU64 mem (capSlotRightsAddr arena a0)
    let hEpo := readU64 mem (capSlotEpochAddr arena a0)
    let okCond :=
      BitVec.ult a0 32#64 && (hUse == 1#64) && (hEpo == a1) &&
      ((a2 &&& CAP_BAD_RIGHTS_MASK) == 0#64)
    evalStoreWorldProg capAttenuateProg [] arena io op arg mem =
      if okCond then
        let newRights := capAttenuateRights hRig a2
        (0#64, writeU64 (writeU64 mem (io + 32#64) newRights) (capSlotRightsAddr arena a0) newRights)
      else
        (0xffffffffffffffe2#64, mem) := by
  dsimp only [capSlotInUseAddr, capSlotRightsAddr, capSlotEpochAddr, capSlotOff,
              capAttenuateRights, CAP_BAD_RIGHTS_MASK]
  rw [evalStoreWorldProg_eq_evalSWRet]
  dsimp only [capAttenuateProg, flattenSW, flattenSWGo]
  have hInit0 : initSlotEnv arena io op arg 0 = arena := rfl
  have hInit1 : initSlotEnv arena io op arg 1 = io := rfl
  have hInit2 : initSlotEnv arena io op arg 2 = op := rfl
  have hInit3 : initSlotEnv arena io op arg 3 = arg := rfl
  refine step_setConst (fun e1 s1 o1 => ?_)
  refine step_setConst (fun e2 s2 o2 => ?_)
  refine step_setConst (fun e3 s3 o3 => ?_)
  refine step_setConst (fun e4 s4 o4 => ?_)
  refine step_setConst (fun e5 s5 o5 => ?_)
  refine step_setConst (fun e6 s6 o6 => ?_)
  refine step_setConst (fun e7 s7 o7 => ?_)
  refine step_setConst (fun e8 s8 o8 => ?_)
  refine step_setConst (fun e9 s9 o9 => ?_)
  refine step_setConst (fun e10 s10 o10 => ?_)
  have h_e10_0 := (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 (keep_slot o1 hInit0))))))))))
  refine step_binOp h_e10_0 s10 (fun e11 s11 o11 => ?_)
  refine step_setConst (fun e12 s12 o12 => ?_)
  have h_e12_0 := (keep_slot o12 (keep_slot o11 h_e10_0))
  refine step_binOp h_e12_0 s12 (fun e13 s13 o13 => ?_)
  refine step_setConst (fun e14 s14 o14 => ?_)
  have h_e14_0 := (keep_slot o14 (keep_slot o13 h_e12_0))
  refine step_binOp h_e14_0 s14 (fun e15 s15 o15 => ?_)
  have h_e15_1 := (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 (keep_slot o1 hInit1)))))))))))))))
  have h_e15_4 := (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 s1))))))))))))))
  refine step_load_u64 h_e15_1 h_e15_4 (fun e16 s16 o16 => ?_)
  have h_e16_7 := (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 s4))))))))))))
  refine step_load_u64 (keep_slot o16 h_e15_1) h_e16_7 (fun e17 s17 o17 => ?_)
  have h_e17_1 := (keep_slot o17 (keep_slot o16 h_e15_1))
  have h_e17_8 := (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 s5))))))))))))
  refine step_load_u64 h_e17_1 h_e17_8 (fun e18 s18 o18 => ?_)
  have h_e18_19 := (keep_slot o18 (keep_slot o17 s16))
  have h_e18_9 := (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 s6))))))))))))
  refine step_binOp h_e18_19 h_e18_9 (fun e19 s19 o19 => ?_)
  have h_e19_6 := (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 s3))))))))))))))))
  refine step_binOp (keep_slot o19 h_e18_19) h_e19_6 (fun e20 s20 o20 => ?_)
  have h_e20_10 := (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 s7)))))))))))))
  refine step_binOp s20 h_e20_10 (fun e21 s21 o21 => ?_)
  have h_e21_14 := (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 s11))))))))))
  refine step_load_u64 h_e21_14 s21 (fun e22 s22 o22 => ?_)
  have h_e22_16 := (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 s13)))))))))
  refine step_load_u64 h_e22_16 (keep_slot o22 s21) (fun e23 s23 o23 => ?_)
  have h_e23_18 := (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 s15))))))))
  have h_e23_24 := (keep_slot o23 (keep_slot o22 s21))
  refine step_load_u64 h_e23_18 h_e23_24 (fun e24 s24 o24 => ?_)
  have h_e24_25 := (keep_slot o24 (keep_slot o23 s22))
  have h_e24_5 := (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 s2))))))))))))))))))))))
  refine step_binOp h_e24_25 h_e24_5 (fun e25 s25 o25 => ?_)
  have h_e25_20 := (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 s17))))))))
  refine step_binOp (keep_slot o25 s24) h_e25_20 (fun e26 s26 o26 => ?_)
  have h_e26_22 := (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 s19)))))))
  refine step_binOp h_e26_22 (keep_slot o26 s25) (fun e27 s27 o27 => ?_)
  refine step_binOp s27 (keep_slot o27 s26) (fun e28 s28 o28 => ?_)
  have h_e28_21 := (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 s18))))))))))
  have h_e28_11 := (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 s8))))))))))))))))))))
  refine step_binOp h_e28_21 h_e28_11 (fun e29 s29 o29 => ?_)
  have h_e29_4 := (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 h_e15_4))))))))))))))
  refine step_binOp s29 h_e29_4 (fun e30 s30 o30 => ?_)
  have h_e30_31 := (keep_slot o30 (keep_slot o29 s28))
  refine step_binOp h_e30_31 s30 (fun e31 s31 o31 => ?_)
  refine step_setConst (fun e32 s32 o32 => ?_)
  refine step_ifNz (keep_slot o32 s31) (fun hc33 => ?_) (fun hc33 => ?_)
  · dsimp only [evalScalarBinOp, flattenSWGo] at hc33 ⊢
    try simp only [BitVec.add_zero] at hc33
    try simp only [bv64_sh5_mod] at hc33
    try simp only [bv64_sh7_mod] at hc33
    try simp only [bv64_bool_and] at hc33
    try simp only [bv64_bool_or] at hc33
    try simp only [bv64_bool_bne_zero] at hc33
    simp only [hc33, ↓reduceIte]
    have h_e32_26 := (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 s23)))))))))
    have h_e32_21 := (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 h_e28_21))))
    refine step_binOp h_e32_26 h_e32_21 (fun e34 s34 o34 => ?_)
    have h_e34_1 := (keep_slot o34 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 h_e17_1))))))))))))))))
    have h_e34_9 := (keep_slot o34 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 h_e18_9)))))))))))))))
    refine step_store_u64 h_e34_1 h_e34_9 s34 ?_
    have h_e34_16 := (keep_slot o34 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 h_e22_16)))))))))))
    have h_e34_24 := (keep_slot o34 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 h_e23_24))))))))))
    refine step_store_u64 h_e34_16 h_e34_24 s34 ?_
    have h_e34_4 := (keep_slot o34 (keep_slot o32 (keep_slot o31 (keep_slot o30 h_e29_4))))
    refine step_copy h_e34_4 (fun e35 s35 o35 => ?_)
    rw [step_done s35]
    try dsimp only [evalScalarBinOp]
    try simp only [BitVec.add_zero]
    try simp only [bv64_sh5_mod]
    try simp only [bv64_sh7_mod]
    try rfl
  · dsimp only [evalScalarBinOp, flattenSWGo] at hc33 ⊢
    try simp only [BitVec.add_zero] at hc33
    try simp only [bv64_sh5_mod] at hc33
    try simp only [bv64_sh7_mod] at hc33
    try simp only [bv64_bool_and] at hc33
    try simp only [bv64_bool_or] at hc33
    try simp only [bv64_bool_bne_zero] at hc33
    simp only [hc33, Bool.false_eq_true, ↓reduceIte]
    have h_e32_12 := (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 s9)))))))))))))))))))))))
    refine step_copy h_e32_12 (fun e36 s36 o36 => ?_)
    rw [step_done s36]
    try dsimp only [evalScalarBinOp]
    try simp only [BitVec.add_zero]
    try simp only [bv64_sh5_mod]
    try simp only [bv64_sh7_mod]
    try rfl

/-- **Theorem 1.5 (`capAttenuateProg_ast_no_escalation`)**:
For ALL initial memory `mem` and ALL inputs `(arena, io, op, arg)`, executing the actual
`capAttenuateProg` AST NEVER escalates capability rights:
  1. `(rights' &&& ~~~rights) = 0#64` (composed directly with `NobleOsInvariantsSem.os_cap_attenuate_monotone`)
  2. On success (`rc = 0#64`): `rights' = capAttenuateRights rights mask` and `(rights' &&& CAP_BAD_RIGHTS_MASK) = 0#64`
  3. On rejection (`rc ≠ 0#64`): fails closed with `rc = -30#64` (`0xffffffffffffffe2#64`) and `postMem = mem` (ZERO mutation!). -/
theorem capAttenuateProg_ast_no_escalation (arena io op arg : BitVec 64) (mem : Mem) :
    let a0 := readU64 mem io
    let mask := readU64 mem (io + 16#64)
    let rightsAddr := capSlotRightsAddr arena a0
    let oldRights := readU64 mem rightsAddr
    let res := evalStoreWorldProg capAttenuateProg [] arena io op arg mem
    let newRights := readU64 res.2 rightsAddr
    (newRights &&& ~~~oldRights) = 0#64 ∧
    (res.1 = 0#64 →
      newRights = capAttenuateRights oldRights mask ∧
      (newRights &&& CAP_BAD_RIGHTS_MASK) = 0#64) ∧
    (res.1 ≠ 0#64 → res.1 = (-30#64) ∧ res.2 = mem) := by
  dsimp only
  rw [capAttenuateProg_ast_exact arena io op arg mem]
  split
  · rename_i hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hnew : readU64 (writeU64 (writeU64 mem (io + 32#64)
        (capAttenuateRights (readU64 mem (capSlotRightsAddr arena (readU64 mem io))) (readU64 mem (io + 16#64))))
        (capSlotRightsAddr arena (readU64 mem io))
        (capAttenuateRights (readU64 mem (capSlotRightsAddr arena (readU64 mem io))) (readU64 mem (io + 16#64))))
        (capSlotRightsAddr arena (readU64 mem io)) =
        capAttenuateRights (readU64 mem (capSlotRightsAddr arena (readU64 mem io))) (readU64 mem (io + 16#64)) :=
      NobleMemSem.readU64_writeU64_same _ _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hnew]
      exact NobleOsInvariantsSem.os_cap_attenuate_monotone _ _
    · intro _
      rw [hnew]
      exact ⟨rfl, bv64_and_mask_zero_right hok.2⟩
    · intro hne
      exact absurd rfl hne
  · refine ⟨bv64_self_and_not_self _, ?_, ?_⟩
    · intro h0; cases h0
    · intro _; exact ⟨rfl, rfl⟩

/-- **Theorem 1.6 (`capAttenuate_x86_bytes_no_escalation`)**:
ZERO-GAP End-to-End Machine-Code Theorem for `os_cap_arena` `ATTENUATE`!
Composes `capAttenuateProg_validated`, `capAttenuateProg_safe`, `checkStoreWorldSafe_sound`,
`validateStoreWorldLinked_sound`, `capAttenuateProg_ast_no_escalation`, and
`NobleOsInvariantsSem.os_cap_attenuate_monotone`:
For EVERY hardware execution `ExecStoreWorldLinked` of the actual 975-byte `noble-lower`
x86-64 machine code under arbitrary `havoc` and arbitrary initial stack memory `stackMem0`:
  - Halts within `swStepBound` with full System V AMD64 ABI & `maxStackUsed ≤ 312`
  - Post-state hardware memory `post.mem` NEVER escalates capability rights:
    `(readU64 post.mem rightsAddr &&& ~~~oldRights) = 0#64`
  - Either succeeds (`post.rax = 0#64`, `newRights = capAttenuateRights oldRights mask`, valid 5-bit mask)
    OR fails closed (`post.rax = -30#64`, `post.mem = init.mem0`, zero mutation)! -/
theorem capAttenuate_x86_bytes_no_escalation
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 312 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat capAttenuateEntryPre init writable) :
    let a0 := readU64 init.mem0 init.rsi
    let mask := readU64 init.mem0 (init.rsi + 16#64)
    let rightsAddr := capSlotRightsAddr init.rdi a0
    let oldRights := readU64 init.mem0 rightsAddr
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked capAttenuateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound capAttenuateProg [] init ∧
      post.halted = true ∧
      (readU64 post.mem rightsAddr &&& ~~~oldRights) = 0#64 ∧
      (post.rax = 0#64 →
        readU64 post.mem rightsAddr = capAttenuateRights oldRights mask ∧
        (readU64 post.mem rightsAddr &&& CAP_BAD_RIGHTS_MASK) = 0#64) ∧
      (post.rax ≠ 0#64 → post.rax = (-30#64) ∧ post.mem = init.mem0) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 312 := by
  dsimp only
  intro havoc
  have hsafe := checkStoreWorldSafe_sound capAttenuateProg [] capAttenuateEntryPre
    capAttenuateProg_safe init writable hpre
  have hsound := validateStoreWorldLinked_sound capAttenuateProg []
    capAttenuateChunks capAttenuateChunks
    capAttenuateProg_validated (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound capAttenuateProg [] ≤ stackLimit
        rw [capAttenuateProg_static_stack_bound]; exact hstack)
    hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  dsimp only [List.map] at hsteps hrax hmemPt hstk
  have hmemEq : post.mem =
      (evalStoreWorldProg capAttenuateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hast := capAttenuateProg_ast_no_escalation init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  rcases hast with ⟨hnoEsc, hok, hrej⟩
  rw [← hmemEq] at hnoEsc hok hrej
  rw [← hrax] at hok hrej
  rw [capAttenuateProg_static_stack_bound] at hstk
  exact ⟨steps, post, hexec, hsteps, hhalt, hnoEsc, hok, hrej, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-! ============================================================================
    SECTION 2: `sipHotswapMigrateProg` (`os_sip_exec` `HOTSWAP` + `MIGRATE`, 2,694 B)
    ============================================================================ -/

/-- Exact `StoreWorldProg` AST for `os_sip_exec` `HOTSWAP` (`c_new ⊑ c_old`) +
`TRANSITION_MIGRATE` (no-split-brain absorbing `TRANSFERRED (3)` guard) —
78 slots, 624 B frame, 632 B static stack, lowered directly from `os_sip_hotswap_migrate.nssa`. -/
def sipHotswapMigrateProg : StoreWorldProg where
  numSlots := 78
  frameBytes := 624
  retSlot := 57
  body :=
    (.pair
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 4 (0x0#64))
              (.pair
                (.setConst 5 (0x1#64))
                (.setConst 6 (0x2#64))))
            (.pair
              (.pair
                (.setConst 7 (0x3#64))
                (.setConst 8 (0x4#64)))
              (.pair
                (.setConst 9 (0x8#64))
                (.setConst 10 (0x10#64)))))
          (.pair
            (.pair
              (.setConst 11 (0x18#64))
              (.pair
                (.setConst 12 (0x20#64))
                (.setConst 13 (0x28#64))))
            (.pair
              (.pair
                (.setConst 14 (0x30#64))
                (.setConst 15 (0x38#64)))
              (.pair
                (.setConst 16 (0x1f#64))
                (.setConst 17 (0x10#64))))))
        (.pair
          (.pair
            (.pair
              (.load .ram .u64 18 1 4)
              (.pair
                (.load .ram .u64 19 1 9)
                (.load .ram .u64 20 1 10)))
            (.pair
              (.pair
                (.load .ram .u64 21 1 11)
                (.load .ram .u64 22 1 12))
              (.pair
                (.load .ram .u64 23 1 13)
                (.load .ram .u64 24 1 14))))
          (.pair
            (.pair
              (.load .ram .u64 25 0 4)
              (.pair
                (.load .ram .u64 26 0 10)
                (.load .ram .u64 27 0 11)))
            (.pair
              (.pair
                (.setConst 28 (0x7#64))
                (.binOp .shl 29 18 28))
              (.pair
                (.setConst 30 (0x180#64))
                (.binOp .band 31 29 30))))))
      (.pair
        (.pair
          (.pair
            (.pair
              (.setConst 32 (0x40#64))
              (.pair
                (.binOp .add 33 31 32)
                (.binOp .add 34 33 9)))
            (.pair
              (.pair
                (.binOp .add 35 33 10)
                (.binOp .add 36 33 11))
              (.pair
                (.binOp .add 37 33 12)
                (.binOp .add 38 33 13))))
          (.pair
            (.pair
              (.binOp .add 39 33 14)
              (.pair
                (.binOp .add 40 33 15)
                (.load .ram .u64 41 0 33)))
            (.pair
              (.pair
                (.load .ram .u64 42 0 34)
                (.load .ram .u64 43 0 38))
              (.pair
                (.load .ram .u64 44 0 39)
                (.load .ram .u64 45 0 40)))))
        (.pair
          (.pair
            (.pair
              (.binOp .ult 46 18 8)
              (.pair
                (.binOp .eq 47 41 5)
                (.binOp .band 48 46 47)))
            (.pair
              (.pair
                (.binOp .eq 49 42 7)
                (.binOp .eq 50 42 5))
              (.pair
                (.binOp .ult 51 19 25)
                (.binOp .ult 52 19 17))))
          (.pair
            (.pair
              (.binOp .band 53 51 52)
              (.pair
                (.binOp .ule 54 22 16)
                (.binOp .sub 55 23 5)))
            (.pair
              (.pair
                (.binOp .sub 56 24 5)
                (.setConst 57 (0xffffffffffffffd4#64)))
              (.pair
                (.binOp .eq 58 2 7)
                (.ifNz 58
                  (.ifNz 48
                    (.ifNz 49
                      (.setConst 57 (0xffffffffffffffef#64))
                      (.ifNz 50
                        (.ifNz 53
                          (.pair
                            (.pair
                              (.pair
                                (.binOp .band 59 22 43)
                                (.binOp .eq 60 59 22))
                              (.pair
                                (.binOp .ult 61 55 44)
                                (.binOp .ult 62 56 45)))
                            (.pair
                              (.pair
                                (.binOp .band 63 54 60)
                                (.binOp .band 64 63 61))
                              (.pair
                                (.binOp .band 65 64 62)
                                (.ifNz 65
                                  (.pair
                                    (.pair
                                      (.pair
                                        (.store .ram .u64 0 35 19)
                                        (.store .ram .u64 0 36 20))
                                      (.pair
                                        (.store .ram .u64 0 37 21)
                                        (.store .ram .u64 0 38 22)))
                                    (.pair
                                      (.pair
                                        (.store .ram .u64 0 39 23)
                                        (.store .ram .u64 0 40 24))
                                      (.pair
                                        (.binOp .add 66 26 5)
                                        (.pair
                                          (.store .ram .u64 0 10 66)
                                          (.setConst 57 (0x0#64))))))
                                  (.setConst 57 (0xffffffffffffffed#64))))))
                          (.setConst 57 (0xfffffffffffffff6#64)))
                        (.setConst 57 (0xfffffffffffffff0#64))))
                    (.setConst 57 (0xfffffffffffffff1#64)))
                  (.pair
                    (.binOp .eq 67 2 8)
                    (.ifNz 67
                      (.ifNz 48
                        (.ifNz 49
                          (.setConst 57 (0xffffffffffffffef#64))
                          (.pair
                            (.pair
                              (.pair
                                (.binOp .eq 68 42 6)
                                (.binOp .eq 69 19 5))
                              (.pair
                                (.binOp .eq 70 19 6)
                                (.pair
                                  (.binOp .eq 71 19 7)
                                  (.binOp .band 72 50 70))))
                            (.pair
                              (.pair
                                (.binOp .band 73 68 71)
                                (.binOp .band 74 68 69))
                              (.pair
                                (.binOp .bor 75 72 73)
                                (.pair
                                  (.binOp .bor 76 75 74)
                                  (.ifNz 76
                                    (.pair
                                      (.store .ram .u64 0 34 19)
                                      (.pair
                                        (.ifNz 73
                                          (.pair
                                            (.binOp .add 77 27 5)
                                            (.store .ram .u64 0 11 77))
                                          .nop)
                                        (.setConst 57 (0x0#64))))
                                    (.setConst 57 (0xffffffffffffffec#64))))))))
                        (.setConst 57 (0xfffffffffffffff1#64)))
                      .nop)))))))))

/-- Exact 2,694-byte compiled x86-64 machine-code image emitted by
`noble-lower compile-store-world` for `sipHotswapMigrateProg`, chunked into `<= 64 B` blocks. -/
def sipHotswapMigrateChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x70, 0x02, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0xb8, 0x1f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x07, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x80, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00],
  [0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa0],
  [0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x90, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x88, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x17, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xef, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x3b, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0],
  [0x0f, 0x84, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe0],
  [0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48],
  [0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xe8, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0x00, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xf0, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xf6, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00],
  [0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc],
  [0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x10, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf6, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x3a, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x07, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xdf, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x88, 0x01, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x17, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xef, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0xb2, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x02, 0x00, 0x00, 0x48],
  [0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x02, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x50, 0x02, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x40, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x02, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x02, 0x00, 0x00, 0x48, 0x85],
  [0xc0, 0x0f, 0x84, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x48, 0x02, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x3c, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x02, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01],
  [0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xf1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4],
  [0x70, 0x02, 0x00, 0x00, 0x5b, 0xc3]
]

/-- Consumer-owned entry extent precondition for `sipHotswapMigrateProg`:
`%table` (arg 0) writable 2048 B, `%io` (arg 1) writable 64 B. -/
def sipHotswapMigrateEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 2048), (1, 64)]
  hasWorldToken := true

/-- Masked SIP slot base byte offset `((slotIdx << 7) & 0x180) + 64` in `[64, 448]`. -/
@[simp] def sipSlotBaseOff (slotIdx : BitVec 64) : BitVec 64 :=
  ((slotIdx <<< 7) &&& 0x180#64) + 64#64

/-- SIP slot field address `table + (sipSlotBaseOff slotIdx + fieldOff)`. -/
@[simp] def sipFieldAddr (table slotIdx fieldOff : BitVec 64) : BitVec 64 :=
  table + (sipSlotBaseOff slotIdx + fieldOff)

/-- Read the current `SipContract` (from `NobleOsInvariantsSem`) out of slot `slotIdx` in `table`. -/
def sipContractFromMem (mem : Mem) (table slotIdx : BitVec 64) : SipContract :=
  { caps       := readU64 mem (sipFieldAddr table slotIdx 40#64)
    maxStack   := readU64 mem (sipFieldAddr table slotIdx 48#64)
    stepBudget := readU64 mem (sipFieldAddr table slotIdx 56#64) }

/-- Read the proposed replacement `SipContract` out of `%io` words `io[4..6]`. -/
def sipNewContractFromIo (mem : Mem) (io : BitVec 64) : SipContract :=
  { caps       := readU64 mem (io + 32#64)
    maxStack   := readU64 mem (io + 40#64)
    stepBudget := readU64 mem (io + 48#64) }

/-- Concrete memory predicate asserting SIP slot `idx : Fin 4` is live (`in_use = 1`)
and in the irreversible `TRANSFERRED (3)` state with preserved POD World `(w0, wSteps)`. -/
def sipSlotTransferredInv (table : BitVec 64) (idx : Fin 4) (w0 wSteps : BitVec 64) (mem : Mem) : Prop :=
  let sOff : BitVec 64 := BitVec.ofNat 64 (64 + 128 * idx.val)
  readU64 mem (table + sOff) = 1#64 ∧
  readU64 mem (table + (sOff + 8#64)) = 3#64 ∧
  readU64 mem (table + (sOff + 64#64)) = w0 ∧
  readU64 mem (table + (sOff + 72#64)) = wSteps

/-- **Theorem 2.1 (`sipHotswapMigrateProg_validated`)**:
Reflective linked-binary validation of the actual 2,694-byte `noble-lower` x86-64 machine code
against `sipHotswapMigrateProg`, discharged purely by kernel `rfl`. -/
theorem sipHotswapMigrateProg_validated :
    validateStoreWorldLinked sipHotswapMigrateProg [] sipHotswapMigrateChunks sipHotswapMigrateChunks = true := rfl

/-- **Theorem 2.2 (`sipHotswapMigrateProg_safe`)**:
Reflective memory, region-class (`.ram`), and linear-`World` safety check of
`sipHotswapMigrateProg`, discharged purely by kernel `rfl`. -/
theorem sipHotswapMigrateProg_safe :
    checkStoreWorldSafe sipHotswapMigrateProg [] sipHotswapMigrateEntryPre = true := rfl

/-- **Theorem 2.3 (`sipHotswapMigrateProg_static_stack_bound`)**:
Exact static stack bound of `sipHotswapMigrateProg` (`8 B push rbx + 624 B frame = 632 B`). -/
theorem sipHotswapMigrateProg_static_stack_bound :
    swStaticStackBound sipHotswapMigrateProg [] = 632 := rfl

/-- Compact closed-form functional model of `sipHotswapMigrateProg` matching the 78-slot
AST byte-for-byte. -/
private def sipHotswapMigrateModel (table io op : BitVec 64) (mem : Mem) : BitVec 64 × Mem :=
  let r0 := readU64 mem io
  let r1 := readU64 mem (io + 8#64)
  let r2 := readU64 mem (io + 16#64)
  let r3 := readU64 mem (io + 24#64)
  let r4 := readU64 mem (io + 32#64)
  let r5 := readU64 mem (io + 40#64)
  let r6 := readU64 mem (io + 48#64)
  let verified := readU64 mem table
  let hotswaps := readU64 mem (table + 16#64)
  let migrations := readU64 mem (table + 24#64)
  let sb := sipSlotBaseOff r0
  let sInuse := readU64 mem (table + sb)
  let sState := readU64 mem (table + (sb + 8#64))
  let sCaps := readU64 mem (table + (sb + 40#64))
  let sStack := readU64 mem (table + (sb + 48#64))
  let sBudget := readU64 mem (table + (sb + 56#64))
  let live := BitVec.ult r0 4#64 && (sInuse == 1#64)
  let isXfer := sState == 3#64
  let isRun := sState == 1#64
  let ksOk := BitVec.ult r1 verified && BitVec.ult r1 16#64
  let capsOk := BitVec.ule r4 0x1F#64
  if op == 3#64 then
    if live then
      if isXfer then
        ((-17#64), mem)
      else if isRun then
        if ksOk then
          let hOk := capsOk && ((r4 &&& sCaps) == r4) &&
                     BitVec.ult (r5 - 1#64) sStack && BitVec.ult (r6 - 1#64) sBudget
          if hOk then
            let m1 := writeU64 mem (table + (sb + 16#64)) r1
            let m2 := writeU64 m1 (table + (sb + 24#64)) r2
            let m3 := writeU64 m2 (table + (sb + 32#64)) r3
            let m4 := writeU64 m3 (table + (sb + 40#64)) r4
            let m5 := writeU64 m4 (table + (sb + 48#64)) r5
            let m6 := writeU64 m5 (table + (sb + 56#64)) r6
            let m7 := writeU64 m6 (table + 16#64) (hotswaps + 1#64)
            (0#64, m7)
          else
            ((-19#64), mem)
        else
          ((-10#64), mem)
      else
        ((-16#64), mem)
    else
      ((-15#64), mem)
  else if op == 4#64 then
    if live then
      if isXfer then
        ((-17#64), mem)
      else
        let curFrz := sState == 2#64
        let mFreeze := isRun && (r1 == 2#64)
        let mTransfer := curFrz && (r1 == 3#64)
        let mAbort := curFrz && (r1 == 1#64)
        if mFreeze || mTransfer || mAbort then
          let m1 := writeU64 mem (table + (sb + 8#64)) r1
          let m2 := if mTransfer then writeU64 m1 (table + 24#64) (migrations + 1#64) else m1
          (0#64, m2)
        else
          ((-20#64), mem)
    else
      ((-15#64), mem)
  else
    ((-44#64), mem)

private theorem sipHotswapMigrate_eval_eq (table io op arg : BitVec 64) (mem : Mem) :
    evalStoreWorldProg sipHotswapMigrateProg [] table io op arg mem =
    sipHotswapMigrateModel table io op mem := by
  dsimp only [sipHotswapMigrateModel, sipSlotBaseOff]
  rw [evalStoreWorldProg_eq_evalSWRet]
  dsimp only [sipHotswapMigrateProg, flattenSW, flattenSWGo]
  have hInit0 : initSlotEnv table io op arg 0 = table := rfl
  have hInit1 : initSlotEnv table io op arg 1 = io := rfl
  have hInit2 : initSlotEnv table io op arg 2 = op := rfl
  have hInit3 : initSlotEnv table io op arg 3 = arg := rfl
  refine step_setConst (fun e1 s1 o1 => ?_)
  refine step_setConst (fun e2 s2 o2 => ?_)
  refine step_setConst (fun e3 s3 o3 => ?_)
  refine step_setConst (fun e4 s4 o4 => ?_)
  refine step_setConst (fun e5 s5 o5 => ?_)
  refine step_setConst (fun e6 s6 o6 => ?_)
  refine step_setConst (fun e7 s7 o7 => ?_)
  refine step_setConst (fun e8 s8 o8 => ?_)
  refine step_setConst (fun e9 s9 o9 => ?_)
  refine step_setConst (fun e10 s10 o10 => ?_)
  refine step_setConst (fun e11 s11 o11 => ?_)
  refine step_setConst (fun e12 s12 o12 => ?_)
  refine step_setConst (fun e13 s13 o13 => ?_)
  refine step_setConst (fun e14 s14 o14 => ?_)
  have h_e14_1 := (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 (keep_slot o1 hInit1))))))))))))))
  have h_e14_4 := (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 s1)))))))))))))
  refine step_load_u64 h_e14_1 h_e14_4 (fun e15 s15 o15 => ?_)
  have h_e15_9 := (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 s6)))))))))
  refine step_load_u64 (keep_slot o15 h_e14_1) h_e15_9 (fun e16 s16 o16 => ?_)
  have h_e16_1 := (keep_slot o16 (keep_slot o15 h_e14_1))
  have h_e16_10 := (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 s7)))))))))
  refine step_load_u64 h_e16_1 h_e16_10 (fun e17 s17 o17 => ?_)
  have h_e17_11 := (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 s8)))))))))
  refine step_load_u64 (keep_slot o17 h_e16_1) h_e17_11 (fun e18 s18 o18 => ?_)
  have h_e18_1 := (keep_slot o18 (keep_slot o17 h_e16_1))
  have h_e18_12 := (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 s9)))))))))
  refine step_load_u64 h_e18_1 h_e18_12 (fun e19 s19 o19 => ?_)
  have h_e19_13 := (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 s10)))))))))
  refine step_load_u64 (keep_slot o19 h_e18_1) h_e19_13 (fun e20 s20 o20 => ?_)
  have h_e20_1 := (keep_slot o20 (keep_slot o19 h_e18_1))
  have h_e20_14 := (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 s11)))))))))
  refine step_load_u64 h_e20_1 h_e20_14 (fun e21 s21 o21 => ?_)
  have h_e21_0 := (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 (keep_slot o1 hInit0)))))))))))))))))))))
  have h_e21_4 := (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 h_e14_4)))))))
  refine step_load_u64 h_e21_0 h_e21_4 (fun e22 s22 o22 => ?_)
  have h_e22_10 := (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 h_e16_10))))))
  refine step_load_u64 (keep_slot o22 h_e21_0) h_e22_10 (fun e23 s23 o23 => ?_)
  have h_e23_0 := (keep_slot o23 (keep_slot o22 h_e21_0))
  have h_e23_11 := (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 h_e17_11))))))
  refine step_load_u64 h_e23_0 h_e23_11 (fun e24 s24 o24 => ?_)
  refine step_setConst (fun e25 s25 o25 => ?_)
  have h_e25_18 := (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 s15))))))))))
  refine step_binOp h_e25_18 s25 (fun e26 s26 o26 => ?_)
  refine step_setConst (fun e27 s27 o27 => ?_)
  refine step_binOp (keep_slot o27 s26) s27 (fun e28 s28 o28 => ?_)
  refine step_setConst (fun e29 s29 o29 => ?_)
  refine step_binOp (keep_slot o29 s28) s29 (fun e30 s30 o30 => ?_)
  have h_e30_9 := (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 h_e15_9)))))))))))))))
  refine step_binOp s30 h_e30_9 (fun e31 s31 o31 => ?_)
  have h_e31_10 := (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 h_e22_10)))))))))
  refine step_binOp (keep_slot o31 s30) h_e31_10 (fun e32 s32 o32 => ?_)
  have h_e32_33 := (keep_slot o32 (keep_slot o31 s30))
  have h_e32_11 := (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 h_e23_11)))))))))
  refine step_binOp h_e32_33 h_e32_11 (fun e33 s33 o33 => ?_)
  have h_e33_12 := (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 h_e18_12)))))))))))))))
  refine step_binOp (keep_slot o33 h_e32_33) h_e33_12 (fun e34 s34 o34 => ?_)
  have h_e34_33 := (keep_slot o34 (keep_slot o33 h_e32_33))
  have h_e34_13 := (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 h_e19_13)))))))))))))))
  refine step_binOp h_e34_33 h_e34_13 (fun e35 s35 o35 => ?_)
  have h_e35_14 := (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 h_e20_14)))))))))))))))
  refine step_binOp (keep_slot o35 h_e34_33) h_e35_14 (fun e36 s36 o36 => ?_)
  have h_e36_33 := (keep_slot o36 (keep_slot o35 h_e34_33))
  have h_e36_15 := (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 s12))))))))))))))))))))))))
  refine step_binOp h_e36_33 h_e36_15 (fun e37 s37 o37 => ?_)
  have h_e37_0 := (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 h_e23_0))))))))))))))
  refine step_load_u64 h_e37_0 (keep_slot o37 h_e36_33) (fun e38 s38 o38 => ?_)
  have h_e38_34 := (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 s31)))))))
  refine step_load_u64 (keep_slot o38 h_e37_0) h_e38_34 (fun e39 s39 o39 => ?_)
  have h_e39_0 := (keep_slot o39 (keep_slot o38 h_e37_0))
  have h_e39_38 := (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 s35))))
  refine step_load_u64 h_e39_0 h_e39_38 (fun e40 s40 o40 => ?_)
  have h_e40_39 := (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 s36))))
  refine step_load_u64 (keep_slot o40 h_e39_0) h_e40_39 (fun e41 s41 o41 => ?_)
  have h_e41_0 := (keep_slot o41 (keep_slot o40 h_e39_0))
  have h_e41_40 := (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 s37))))
  refine step_load_u64 h_e41_0 h_e41_40 (fun e42 s42 o42 => ?_)
  have h_e42_18 := (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 h_e25_18)))))))))))))))))
  have h_e42_8 := (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 s5)))))))))))))))))))))))))))))))))))))
  refine step_binOp h_e42_18 h_e42_8 (fun e43 s43 o43 => ?_)
  have h_e43_41 := (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 s38)))))
  have h_e43_5 := (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 s2)))))))))))))))))))))))))))))))))))))))))
  refine step_binOp h_e43_41 h_e43_5 (fun e44 s44 o44 => ?_)
  refine step_binOp (keep_slot o44 s43) s44 (fun e45 s45 o45 => ?_)
  have h_e45_42 := (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 s39))))))
  have h_e45_7 := (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 s4)))))))))))))))))))))))))))))))))))))))))
  refine step_binOp h_e45_42 h_e45_7 (fun e46 s46 o46 => ?_)
  have h_e46_5 := (keep_slot o46 (keep_slot o45 (keep_slot o44 h_e43_5)))
  refine step_binOp (keep_slot o46 h_e45_42) h_e46_5 (fun e47 s47 o47 => ?_)
  have h_e47_19 := (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 s16)))))))))))))))))))))))))))))))
  have h_e47_25 := (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 s22)))))))))))))))))))))))))
  refine step_binOp h_e47_19 h_e47_25 (fun e48 s48 o48 => ?_)
  have h_e48_17 := (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 s14))))))))))))))))))))))))))))))))))
  refine step_binOp (keep_slot o48 h_e47_19) h_e48_17 (fun e49 s49 o49 => ?_)
  refine step_binOp (keep_slot o49 s48) s49 (fun e50 s50 o50 => ?_)
  have h_e50_22 := (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 s19)))))))))))))))))))))))))))))))
  have h_e50_16 := (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 s13)))))))))))))))))))))))))))))))))))))
  refine step_binOp h_e50_22 h_e50_16 (fun e51 s51 o51 => ?_)
  have h_e51_23 := (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 s20)))))))))))))))))))))))))))))))
  have h_e51_5 := (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 h_e46_5)))))
  refine step_binOp h_e51_23 h_e51_5 (fun e52 s52 o52 => ?_)
  have h_e52_24 := (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 s21)))))))))))))))))))))))))))))))
  refine step_binOp h_e52_24 (keep_slot o52 h_e51_5) (fun e53 s53 o53 => ?_)
  refine step_setConst (fun e54 s54 o54 => ?_)
  have h_e54_2 := (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 (keep_slot o1 hInit2))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have h_e54_7 := (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 h_e45_7)))))))))
  refine step_binOp h_e54_2 h_e54_7 (fun e55 s55 o55 => ?_)
  refine step_ifNz s55 (fun hc56 => ?_) (fun hc56 => ?_)
  · dsimp only [evalScalarBinOp, flattenSWGo] at hc56 ⊢
    try simp only [BitVec.add_zero] at hc56
    try simp only [bv64_sh5_mod] at hc56
    try simp only [bv64_sh7_mod] at hc56
    try simp only [bv64_bool_and] at hc56
    try simp only [bv64_bool_or] at hc56
    try simp only [bv64_bool_bne_zero] at hc56
    simp only [hc56, ↓reduceIte]
    have h_e55_48 := (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 s45))))))))))
    refine step_ifNz h_e55_48 (fun hc57 => ?_) (fun hc57 => ?_)
    · dsimp only [evalScalarBinOp, flattenSWGo] at hc57 ⊢
      try simp only [BitVec.add_zero] at hc57
      try simp only [bv64_sh5_mod] at hc57
      try simp only [bv64_sh7_mod] at hc57
      try simp only [bv64_bool_and] at hc57
      try simp only [bv64_bool_or] at hc57
      try simp only [bv64_bool_bne_zero] at hc57
      simp only [hc57, ↓reduceIte]
      have h_e55_49 := (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 s46)))))))))
      refine step_ifNz h_e55_49 (fun hc58 => ?_) (fun hc58 => ?_)
      · dsimp only [evalScalarBinOp, flattenSWGo] at hc58 ⊢
        try simp only [BitVec.add_zero] at hc58
        try simp only [bv64_sh5_mod] at hc58
        try simp only [bv64_sh7_mod] at hc58
        try simp only [bv64_bool_and] at hc58
        try simp only [bv64_bool_or] at hc58
        try simp only [bv64_bool_bne_zero] at hc58
        simp only [hc58, ↓reduceIte]
        refine step_setConst (fun e59 s59 o59 => ?_)
        rw [step_done s59]
        try dsimp only [evalScalarBinOp]
        try simp only [BitVec.add_zero]
        try simp only [bv64_sh5_mod]
        try simp only [bv64_sh7_mod]
        try rfl
      · dsimp only [evalScalarBinOp, flattenSWGo] at hc58 ⊢
        try simp only [BitVec.add_zero] at hc58
        try simp only [bv64_sh5_mod] at hc58
        try simp only [bv64_sh7_mod] at hc58
        try simp only [bv64_bool_and] at hc58
        try simp only [bv64_bool_or] at hc58
        try simp only [bv64_bool_bne_zero] at hc58
        simp only [hc58, Bool.false_eq_true, ↓reduceIte]
        have h_e55_50 := (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 s47))))))))
        refine step_ifNz h_e55_50 (fun hc60 => ?_) (fun hc60 => ?_)
        · dsimp only [evalScalarBinOp, flattenSWGo] at hc60 ⊢
          try simp only [BitVec.add_zero] at hc60
          try simp only [bv64_sh5_mod] at hc60
          try simp only [bv64_sh7_mod] at hc60
          try simp only [bv64_bool_and] at hc60
          try simp only [bv64_bool_or] at hc60
          try simp only [bv64_bool_bne_zero] at hc60
          simp only [hc60, ↓reduceIte]
          have h_e55_53 := (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 s50)))))
          refine step_ifNz h_e55_53 (fun hc61 => ?_) (fun hc61 => ?_)
          · dsimp only [evalScalarBinOp, flattenSWGo] at hc61 ⊢
            try simp only [BitVec.add_zero] at hc61
            try simp only [bv64_sh5_mod] at hc61
            try simp only [bv64_sh7_mod] at hc61
            try simp only [bv64_bool_and] at hc61
            try simp only [bv64_bool_or] at hc61
            try simp only [bv64_bool_bne_zero] at hc61
            simp only [hc61, ↓reduceIte]
            have h_e55_22 := (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 h_e50_22)))))
            have h_e55_43 := (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 s40)))))))))))))))
            refine step_binOp h_e55_22 h_e55_43 (fun e62 s62 o62 => ?_)
            refine step_binOp s62 (keep_slot o62 h_e55_22) (fun e63 s63 o63 => ?_)
            have h_e63_55 := (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 s52)))))
            have h_e63_44 := (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 s41))))))))))))))))
            refine step_binOp h_e63_55 h_e63_44 (fun e64 s64 o64 => ?_)
            have h_e64_56 := (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 s53)))))
            have h_e64_45 := (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 s42))))))))))))))))
            refine step_binOp h_e64_56 h_e64_45 (fun e65 s65 o65 => ?_)
            have h_e65_54 := (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 s51))))))))
            have h_e65_60 := (keep_slot o65 (keep_slot o64 s63))
            refine step_binOp h_e65_54 h_e65_60 (fun e66 s66 o66 => ?_)
            have h_e66_61 := (keep_slot o66 (keep_slot o65 s64))
            refine step_binOp s66 h_e66_61 (fun e67 s67 o67 => ?_)
            have h_e67_62 := (keep_slot o67 (keep_slot o66 s65))
            refine step_binOp s67 h_e67_62 (fun e68 s68 o68 => ?_)
            refine step_ifNz s68 (fun hc69 => ?_) (fun hc69 => ?_)
            · dsimp only [evalScalarBinOp, flattenSWGo] at hc69 ⊢
              try simp only [BitVec.add_zero] at hc69
              try simp only [bv64_sh5_mod] at hc69
              try simp only [bv64_sh7_mod] at hc69
              try simp only [bv64_bool_and] at hc69
              try simp only [bv64_bool_or] at hc69
              try simp only [bv64_bool_bne_zero] at hc69
              simp only [hc69, ↓reduceIte]
              have h_e68_0 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 h_e41_0)))))))))))))))))))))
              have h_e68_35 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 s32))))))))))))))))))))))))))))))
              have h_e68_19 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 h_e47_19)))))))))))))))
              refine step_store_u64 h_e68_0 h_e68_35 h_e68_19 ?_
              have h_e68_36 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 s33)))))))))))))))))))))))))))))
              have h_e68_20 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 s17)))))))))))))))))))))))))))))))))))))))))))))
              refine step_store_u64 h_e68_0 h_e68_36 h_e68_20 ?_
              have h_e68_37 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 s34))))))))))))))))))))))))))))
              have h_e68_21 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 s18))))))))))))))))))))))))))))))))))))))))))))
              refine step_store_u64 h_e68_0 h_e68_37 h_e68_21 ?_
              have h_e68_38 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 h_e39_38)))))))))))))))))))))))
              have h_e68_22 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 h_e55_22)))))))
              refine step_store_u64 h_e68_0 h_e68_38 h_e68_22 ?_
              have h_e68_39 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 h_e40_39))))))))))))))))))))))
              have h_e68_23 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 h_e51_23)))))))))))
              refine step_store_u64 h_e68_0 h_e68_39 h_e68_23 ?_
              have h_e68_40 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 h_e41_40)))))))))))))))))))))
              have h_e68_24 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 h_e52_24))))))))))
              refine step_store_u64 h_e68_0 h_e68_40 h_e68_24 ?_
              have h_e68_26 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 s23)))))))))))))))))))))))))))))))))))))))
              have h_e68_5 := (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 h_e51_5)))))))))))
              refine step_binOp h_e68_26 h_e68_5 (fun e70 s70 o70 => ?_)
              have h_e70_10 := (keep_slot o70 (keep_slot o68 (keep_slot o67 (keep_slot o66 (keep_slot o65 (keep_slot o64 (keep_slot o63 (keep_slot o62 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 h_e31_10))))))))))))))))))))))))))))))))
              refine step_store_u64 (keep_slot o70 h_e68_0) h_e70_10 s70 ?_
              refine step_setConst (fun e71 s71 o71 => ?_)
              rw [step_done s71]
              try dsimp only [evalScalarBinOp]
              try simp only [BitVec.add_zero]
              try simp only [bv64_sh5_mod]
              try simp only [bv64_sh7_mod]
              try rfl
            · dsimp only [evalScalarBinOp, flattenSWGo] at hc69 ⊢
              try simp only [BitVec.add_zero] at hc69
              try simp only [bv64_sh5_mod] at hc69
              try simp only [bv64_sh7_mod] at hc69
              try simp only [bv64_bool_and] at hc69
              try simp only [bv64_bool_or] at hc69
              try simp only [bv64_bool_bne_zero] at hc69
              simp only [hc69, Bool.false_eq_true, ↓reduceIte]
              refine step_setConst (fun e72 s72 o72 => ?_)
              rw [step_done s72]
              try dsimp only [evalScalarBinOp]
              try simp only [BitVec.add_zero]
              try simp only [bv64_sh5_mod]
              try simp only [bv64_sh7_mod]
              try rfl
          · dsimp only [evalScalarBinOp, flattenSWGo] at hc61 ⊢
            try simp only [BitVec.add_zero] at hc61
            try simp only [bv64_sh5_mod] at hc61
            try simp only [bv64_sh7_mod] at hc61
            try simp only [bv64_bool_and] at hc61
            try simp only [bv64_bool_or] at hc61
            try simp only [bv64_bool_bne_zero] at hc61
            simp only [hc61, Bool.false_eq_true, ↓reduceIte]
            refine step_setConst (fun e73 s73 o73 => ?_)
            rw [step_done s73]
            try dsimp only [evalScalarBinOp]
            try simp only [BitVec.add_zero]
            try simp only [bv64_sh5_mod]
            try simp only [bv64_sh7_mod]
            try rfl
        · dsimp only [evalScalarBinOp, flattenSWGo] at hc60 ⊢
          try simp only [BitVec.add_zero] at hc60
          try simp only [bv64_sh5_mod] at hc60
          try simp only [bv64_sh7_mod] at hc60
          try simp only [bv64_bool_and] at hc60
          try simp only [bv64_bool_or] at hc60
          try simp only [bv64_bool_bne_zero] at hc60
          simp only [hc60, Bool.false_eq_true, ↓reduceIte]
          refine step_setConst (fun e74 s74 o74 => ?_)
          rw [step_done s74]
          try dsimp only [evalScalarBinOp]
          try simp only [BitVec.add_zero]
          try simp only [bv64_sh5_mod]
          try simp only [bv64_sh7_mod]
          try rfl
    · dsimp only [evalScalarBinOp, flattenSWGo] at hc57 ⊢
      try simp only [BitVec.add_zero] at hc57
      try simp only [bv64_sh5_mod] at hc57
      try simp only [bv64_sh7_mod] at hc57
      try simp only [bv64_bool_and] at hc57
      try simp only [bv64_bool_or] at hc57
      try simp only [bv64_bool_bne_zero] at hc57
      simp only [hc57, Bool.false_eq_true, ↓reduceIte]
      refine step_setConst (fun e75 s75 o75 => ?_)
      rw [step_done s75]
      try dsimp only [evalScalarBinOp]
      try simp only [BitVec.add_zero]
      try simp only [bv64_sh5_mod]
      try simp only [bv64_sh7_mod]
      try rfl
  · dsimp only [evalScalarBinOp, flattenSWGo] at hc56 ⊢
    try simp only [BitVec.add_zero] at hc56
    try simp only [bv64_sh5_mod] at hc56
    try simp only [bv64_sh7_mod] at hc56
    try simp only [bv64_bool_and] at hc56
    try simp only [bv64_bool_or] at hc56
    try simp only [bv64_bool_bne_zero] at hc56
    simp only [hc56, Bool.false_eq_true, ↓reduceIte]
    have h_e55_8 := (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 h_e42_8)))))))))))))
    refine step_binOp (keep_slot o55 h_e54_2) h_e55_8 (fun e76 s76 o76 => ?_)
    refine step_ifNz s76 (fun hc77 => ?_) (fun hc77 => ?_)
    · dsimp only [evalScalarBinOp, flattenSWGo] at hc77 ⊢
      try simp only [BitVec.add_zero] at hc77
      try simp only [bv64_sh5_mod] at hc77
      try simp only [bv64_sh7_mod] at hc77
      try simp only [bv64_bool_and] at hc77
      try simp only [bv64_bool_or] at hc77
      try simp only [bv64_bool_bne_zero] at hc77
      simp only [hc77, ↓reduceIte]
      have h_e76_48 := (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 s45)))))))))))
      refine step_ifNz h_e76_48 (fun hc78 => ?_) (fun hc78 => ?_)
      · dsimp only [evalScalarBinOp, flattenSWGo] at hc78 ⊢
        try simp only [BitVec.add_zero] at hc78
        try simp only [bv64_sh5_mod] at hc78
        try simp only [bv64_sh7_mod] at hc78
        try simp only [bv64_bool_and] at hc78
        try simp only [bv64_bool_or] at hc78
        try simp only [bv64_bool_bne_zero] at hc78
        simp only [hc78, ↓reduceIte]
        have h_e76_49 := (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 s46))))))))))
        refine step_ifNz h_e76_49 (fun hc79 => ?_) (fun hc79 => ?_)
        · dsimp only [evalScalarBinOp, flattenSWGo] at hc79 ⊢
          try simp only [BitVec.add_zero] at hc79
          try simp only [bv64_sh5_mod] at hc79
          try simp only [bv64_sh7_mod] at hc79
          try simp only [bv64_bool_and] at hc79
          try simp only [bv64_bool_or] at hc79
          try simp only [bv64_bool_bne_zero] at hc79
          simp only [hc79, ↓reduceIte]
          refine step_setConst (fun e80 s80 o80 => ?_)
          rw [step_done s80]
          try dsimp only [evalScalarBinOp]
          try simp only [BitVec.add_zero]
          try simp only [bv64_sh5_mod]
          try simp only [bv64_sh7_mod]
          try rfl
        · dsimp only [evalScalarBinOp, flattenSWGo] at hc79 ⊢
          try simp only [BitVec.add_zero] at hc79
          try simp only [bv64_sh5_mod] at hc79
          try simp only [bv64_sh7_mod] at hc79
          try simp only [bv64_bool_and] at hc79
          try simp only [bv64_bool_or] at hc79
          try simp only [bv64_bool_bne_zero] at hc79
          simp only [hc79, Bool.false_eq_true, ↓reduceIte]
          have h_e76_42 := (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 h_e45_42)))))))))))
          have h_e76_6 := (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 (keep_slot o24 (keep_slot o23 (keep_slot o22 (keep_slot o21 (keep_slot o20 (keep_slot o19 (keep_slot o18 (keep_slot o17 (keep_slot o16 (keep_slot o15 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 s3)))))))))))))))))))))))))))))))))))))))))))))))))))))
          refine step_binOp h_e76_42 h_e76_6 (fun e81 s81 o81 => ?_)
          have h_e81_19 := (keep_slot o81 (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 h_e47_19))))))))))
          have h_e81_5 := (keep_slot o81 (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 h_e51_5))))))
          refine step_binOp h_e81_19 h_e81_5 (fun e82 s82 o82 => ?_)
          have h_e82_6 := (keep_slot o82 (keep_slot o81 h_e76_6))
          refine step_binOp (keep_slot o82 h_e81_19) h_e82_6 (fun e83 s83 o83 => ?_)
          have h_e83_19 := (keep_slot o83 (keep_slot o82 h_e81_19))
          have h_e83_7 := (keep_slot o83 (keep_slot o82 (keep_slot o81 (keep_slot o76 (keep_slot o55 h_e54_7)))))
          refine step_binOp h_e83_19 h_e83_7 (fun e84 s84 o84 => ?_)
          have h_e84_50 := (keep_slot o84 (keep_slot o83 (keep_slot o82 (keep_slot o81 (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 s47)))))))))))))
          refine step_binOp h_e84_50 (keep_slot o84 s83) (fun e85 s85 o85 => ?_)
          have h_e85_68 := (keep_slot o85 (keep_slot o84 (keep_slot o83 (keep_slot o82 s81))))
          refine step_binOp h_e85_68 (keep_slot o85 s84) (fun e86 s86 o86 => ?_)
          have h_e86_69 := (keep_slot o86 (keep_slot o85 (keep_slot o84 (keep_slot o83 s82))))
          refine step_binOp (keep_slot o86 h_e85_68) h_e86_69 (fun e87 s87 o87 => ?_)
          have h_e87_72 := (keep_slot o87 (keep_slot o86 s85))
          refine step_binOp h_e87_72 (keep_slot o87 s86) (fun e88 s88 o88 => ?_)
          refine step_binOp s88 (keep_slot o88 s87) (fun e89 s89 o89 => ?_)
          refine step_ifNz s89 (fun hc90 => ?_) (fun hc90 => ?_)
          · dsimp only [evalScalarBinOp, flattenSWGo] at hc90 ⊢
            try simp only [BitVec.add_zero] at hc90
            try simp only [bv64_sh5_mod] at hc90
            try simp only [bv64_sh7_mod] at hc90
            try simp only [bv64_bool_and] at hc90
            try simp only [bv64_bool_or] at hc90
            try simp only [bv64_bool_bne_zero] at hc90
            simp only [hc90, ↓reduceIte]
            have h_e89_0 := (keep_slot o89 (keep_slot o88 (keep_slot o87 (keep_slot o86 (keep_slot o85 (keep_slot o84 (keep_slot o83 (keep_slot o82 (keep_slot o81 (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 h_e41_0))))))))))))))))))))))))
            have h_e89_34 := (keep_slot o89 (keep_slot o88 (keep_slot o87 (keep_slot o86 (keep_slot o85 (keep_slot o84 (keep_slot o83 (keep_slot o82 (keep_slot o81 (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 h_e38_34)))))))))))))))))))))))))))
            have h_e89_19 := (keep_slot o89 (keep_slot o88 (keep_slot o87 (keep_slot o86 (keep_slot o85 (keep_slot o84 h_e83_19))))))
            refine step_store_u64 h_e89_0 h_e89_34 h_e89_19 ?_
            have h_e89_73 := (keep_slot o89 (keep_slot o88 (keep_slot o87 s86)))
            refine step_ifNz h_e89_73 (fun hc91 => ?_) (fun hc91 => ?_)
            · dsimp only [evalScalarBinOp, flattenSWGo] at hc91 ⊢
              try simp only [BitVec.add_zero] at hc91
              try simp only [bv64_sh5_mod] at hc91
              try simp only [bv64_sh7_mod] at hc91
              try simp only [bv64_bool_and] at hc91
              try simp only [bv64_bool_or] at hc91
              try simp only [bv64_bool_bne_zero] at hc91
              simp only [hc91, ↓reduceIte]
              have h_e89_27 := (keep_slot o89 (keep_slot o88 (keep_slot o87 (keep_slot o86 (keep_slot o85 (keep_slot o84 (keep_slot o83 (keep_slot o82 (keep_slot o81 (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 (keep_slot o32 (keep_slot o31 (keep_slot o30 (keep_slot o29 (keep_slot o28 (keep_slot o27 (keep_slot o26 (keep_slot o25 s24)))))))))))))))))))))))))))))))))))))))))
              have h_e89_5 := (keep_slot o89 (keep_slot o88 (keep_slot o87 (keep_slot o86 (keep_slot o85 (keep_slot o84 (keep_slot o83 (keep_slot o82 h_e81_5))))))))
              refine step_binOp h_e89_27 h_e89_5 (fun e92 s92 o92 => ?_)
              have h_e92_11 := (keep_slot o92 (keep_slot o89 (keep_slot o88 (keep_slot o87 (keep_slot o86 (keep_slot o85 (keep_slot o84 (keep_slot o83 (keep_slot o82 (keep_slot o81 (keep_slot o76 (keep_slot o55 (keep_slot o54 (keep_slot o53 (keep_slot o52 (keep_slot o51 (keep_slot o50 (keep_slot o49 (keep_slot o48 (keep_slot o47 (keep_slot o46 (keep_slot o45 (keep_slot o44 (keep_slot o43 (keep_slot o42 (keep_slot o41 (keep_slot o40 (keep_slot o39 (keep_slot o38 (keep_slot o37 (keep_slot o36 (keep_slot o35 (keep_slot o34 (keep_slot o33 h_e32_11))))))))))))))))))))))))))))))))))
              refine step_store_u64 (keep_slot o92 h_e89_0) h_e92_11 s92 ?_
              refine step_setConst (fun e93 s93 o93 => ?_)
              rw [step_done s93]
              try dsimp only [evalScalarBinOp]
              try simp only [BitVec.add_zero]
              try simp only [bv64_sh5_mod]
              try simp only [bv64_sh7_mod]
              try rfl
            · dsimp only [evalScalarBinOp, flattenSWGo] at hc91 ⊢
              try simp only [BitVec.add_zero] at hc91
              try simp only [bv64_sh5_mod] at hc91
              try simp only [bv64_sh7_mod] at hc91
              try simp only [bv64_bool_and] at hc91
              try simp only [bv64_bool_or] at hc91
              try simp only [bv64_bool_bne_zero] at hc91
              simp only [hc91, Bool.false_eq_true, ↓reduceIte]
              refine step_nop ?_
              refine step_setConst (fun e94 s94 o94 => ?_)
              rw [step_done s94]
              try dsimp only [evalScalarBinOp]
              try simp only [BitVec.add_zero]
              try simp only [bv64_sh5_mod]
              try simp only [bv64_sh7_mod]
              try rfl
          · dsimp only [evalScalarBinOp, flattenSWGo] at hc90 ⊢
            try simp only [BitVec.add_zero] at hc90
            try simp only [bv64_sh5_mod] at hc90
            try simp only [bv64_sh7_mod] at hc90
            try simp only [bv64_bool_and] at hc90
            try simp only [bv64_bool_or] at hc90
            try simp only [bv64_bool_bne_zero] at hc90
            simp only [hc90, Bool.false_eq_true, ↓reduceIte]
            refine step_setConst (fun e95 s95 o95 => ?_)
            rw [step_done s95]
            try dsimp only [evalScalarBinOp]
            try simp only [BitVec.add_zero]
            try simp only [bv64_sh5_mod]
            try simp only [bv64_sh7_mod]
            try rfl
      · dsimp only [evalScalarBinOp, flattenSWGo] at hc78 ⊢
        try simp only [BitVec.add_zero] at hc78
        try simp only [bv64_sh5_mod] at hc78
        try simp only [bv64_sh7_mod] at hc78
        try simp only [bv64_bool_and] at hc78
        try simp only [bv64_bool_or] at hc78
        try simp only [bv64_bool_bne_zero] at hc78
        simp only [hc78, Bool.false_eq_true, ↓reduceIte]
        refine step_setConst (fun e96 s96 o96 => ?_)
        rw [step_done s96]
        try dsimp only [evalScalarBinOp]
        try simp only [BitVec.add_zero]
        try simp only [bv64_sh5_mod]
        try simp only [bv64_sh7_mod]
        try rfl
    · dsimp only [evalScalarBinOp, flattenSWGo] at hc77 ⊢
      try simp only [BitVec.add_zero] at hc77
      try simp only [bv64_sh5_mod] at hc77
      try simp only [bv64_sh7_mod] at hc77
      try simp only [bv64_bool_and] at hc77
      try simp only [bv64_bool_or] at hc77
      try simp only [bv64_bool_bne_zero] at hc77
      simp only [hc77, Bool.false_eq_true, ↓reduceIte]
      refine step_nop ?_
      have h_e76_57 := (keep_slot o76 (keep_slot o55 s54))
      rw [step_done h_e76_57]
      try dsimp only [evalScalarBinOp]
      try simp only [BitVec.add_zero]
      try simp only [bv64_sh5_mod]
      try simp only [bv64_sh7_mod]
      try rfl

/-- **Theorem 2.4 (`sipHotswapMigrate_ast_no_escalation`)**:
Executing the actual `sipHotswapMigrateProg` AST with `op = 3#64` (`HOTSWAP`) on any live
`RUNNING` SIP with verified `new_ksid`:
  1. ANY capability, stack, or step-budget escalation (`¬ sipSubsumes cNew cOld`)
     fails closed with `rc = -19#64` (`ERR_HOTSWAP_ESCALATION`) and leaves `mem` UNCHANGED!
  2. Whenever `HOTSWAP` succeeds (`rc = 0#64`), directional subsumption `sipSubsumes cNew cOld`
     (`c_new ⊑ c_old`) holds! -/
theorem sipHotswapMigrate_ast_no_escalation (table io arg : BitVec 64) (mem : Mem)
    (hslot : (readU64 mem io).toNat < 4)
    (huse : readU64 mem (table + sipSlotBaseOff (readU64 mem io)) = 1#64)
    (hrun : readU64 mem (sipFieldAddr table (readU64 mem io) 8#64) = 1#64)
    (hks1 : (readU64 mem (io + 8#64)).toNat < (readU64 mem table).toNat)
    (hks2 : (readU64 mem (io + 8#64)).toNat < 16) :
    let r0 := readU64 mem io
    let cOld := sipContractFromMem mem table r0
    let cNew := sipNewContractFromIo mem io
    let res := evalStoreWorldProg sipHotswapMigrateProg [] table io 3#64 arg mem
    (¬ sipSubsumes cNew cOld → res.1 = (-19#64) ∧ res.2 = mem) ∧
    (res.1 = 0#64 → sipSubsumes cNew cOld) := by
  dsimp only
  rw [sipHotswapMigrate_eval_eq]
  have hslotB : BitVec.ult (readU64 mem io) 4#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hslot
  have hks1B : BitVec.ult (readU64 mem (io + 8#64)) (readU64 mem table) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hks1
  have hks2B : BitVec.ult (readU64 mem (io + 8#64)) 16#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hks2
  have hnot3 : ((1#64 : BitVec 64) == 3#64) = false := rfl
  dsimp only [sipHotswapMigrateModel, sipContractFromMem, sipNewContractFromIo, sipFieldAddr] at hrun ⊢
  simp only [huse, hrun, hslotB, hks1B, hks2B, hnot3, beq_self_eq_true, Bool.and_self,
             Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨_hcaps, hcapSub⟩, hstOk⟩, hbgOk⟩
    have hst := (bv64_sub1_ult_iff _ _).mp hstOk
    have hbg := (bv64_sub1_ult_iff _ _).mp hbgOk
    have hsub : sipSubsumes
        { caps := readU64 mem (io + 32#64),
          maxStack := readU64 mem (io + 40#64),
          stepBudget := readU64 mem (io + 48#64) }
        { caps := readU64 mem (table + (sipSlotBaseOff (readU64 mem io) + 40#64)),
          maxStack := readU64 mem (table + (sipSlotBaseOff (readU64 mem io) + 48#64)),
          stepBudget := readU64 mem (table + (sipSlotBaseOff (readU64 mem io) + 56#64)) } :=
      ⟨hcapSub, hst.2, hbg.2⟩
    exact ⟨fun hnot => absurd hsub hnot, fun _ => hsub⟩
  · constructor
    · intro _; exact ⟨rfl, rfl⟩
    · intro h0; cases h0

/-- **Theorem 2.5 (`sipHotswapMigrate_ast_no_split_brain`)**:
Once a live SIP slot enters `TRANSFERRED (3#64)`:
  1. For EVERY `op : BitVec 64`, `evalStoreWorldProg sipHotswapMigrateProg` leaves `mem`
     COMPLETELY UNCHANGED (hence `run_state' = 3#64`, `world_state0' = world_state0`,
     and `world_steps' = world_steps` are ALL unchanged!).
  2. For EVERY `HOTSWAP (3#64)` or `TRANSITION_MIGRATE (4#64)` call on that slot, it fails
     closed with `rc = -17#64` (`ERR_SIP_TRANSFERRED`)! -/
theorem sipHotswapMigrate_ast_no_split_brain (table io op arg : BitVec 64) (mem : Mem)
    (hslot : (readU64 mem io).toNat < 4)
    (huse : readU64 mem (table + sipSlotBaseOff (readU64 mem io)) = 1#64)
    (hxfer : readU64 mem (sipFieldAddr table (readU64 mem io) 8#64) = 3#64) :
    let r0 := readU64 mem io
    let res := evalStoreWorldProg sipHotswapMigrateProg [] table io op arg mem
    res.2 = mem ∧
    readU64 res.2 (sipFieldAddr table r0 8#64) = 3#64 ∧
    readU64 res.2 (sipFieldAddr table r0 64#64) = readU64 mem (sipFieldAddr table r0 64#64) ∧
    readU64 res.2 (sipFieldAddr table r0 72#64) = readU64 mem (sipFieldAddr table r0 72#64) ∧
    ((op = 3#64 ∨ op = 4#64) → res.1 = (-17#64)) := by
  dsimp only
  rw [sipHotswapMigrate_eval_eq]
  have hslotB : BitVec.ult (readU64 mem io) 4#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; exact hslot
  by_cases hop3 : op = 3#64
  · subst hop3
    have hres : sipHotswapMigrateModel table io 3#64 mem = ((-17#64), mem) := by
      dsimp only [sipHotswapMigrateModel, sipFieldAddr] at hxfer ⊢
      simp only [huse, hxfer, hslotB, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [hres]
    exact ⟨rfl, hxfer, rfl, rfl, fun _ => rfl⟩
  · by_cases hop4 : op = 4#64
    · subst hop4
      have hres : sipHotswapMigrateModel table io 4#64 mem = ((-17#64), mem) := by
        have h43 : ((4#64 : BitVec 64) == 3#64) = false := rfl
        dsimp only [sipHotswapMigrateModel, sipFieldAddr] at hxfer ⊢
        simp only [huse, hxfer, hslotB, h43, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      rw [hres]
      exact ⟨rfl, hxfer, rfl, rfl, fun _ => rfl⟩
    · have hres : sipHotswapMigrateModel table io op mem = ((-44#64), mem) := by
        have h3f : (op == 3#64) = false := beq_false_of_ne hop3
        have h4f : (op == 4#64) = false := beq_false_of_ne hop4
        dsimp only [sipHotswapMigrateModel]
        simp only [h3f, h4f, Bool.false_eq_true, ↓reduceIte]
      rw [hres]
      refine ⟨rfl, hxfer, rfl, rfl, ?_⟩
      intro hor
      rcases hor with h | h
      · exact absurd h hop3
      · exact absurd h hop4

/-- Helper: a single `sipHotswapMigrateProg` call on ANY slot `r0` with ANY `op`
preserves `sipSlotTransferredInv table idx w0 wSteps`. -/
private theorem sipHotswapMigrate_preserves_transferred_slot
    (table io op arg : BitVec 64) (idx : Fin 4) (w0 wSteps : BitVec 64) (mem : Mem)
    (hinv : sipSlotTransferredInv table idx w0 wSteps mem) :
    sipSlotTransferredInv table idx w0 wSteps
      (evalStoreWorldProg sipHotswapMigrateProg [] table io op arg mem).2 := by
  rw [sipHotswapMigrate_eval_eq]
  have hslotCases := bv64_shl7_and_0x180_cases (readU64 mem io)
  dsimp only at hslotCases
  have hidxLt := idx.isLt
  have hs0 : BitVec.ofNat 64 (64 + 128 * idx.val) + 8#64 = BitVec.ofNat 64 (64 + 128 * idx.val + 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hs64 : BitVec.ofNat 64 (64 + 128 * idx.val) + 64#64 = BitVec.ofNat 64 (64 + 128 * idx.val + 64) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hs72 : BitVec.ofNat 64 (64 + 128 * idx.val) + 72#64 = BitVec.ofNat 64 (64 + 128 * idx.val + 72) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold sipSlotTransferredInv at hinv ⊢
  dsimp only at hinv ⊢
  rw [hs0, hs64, hs72] at hinv ⊢
  have hpresWrite : ∀ (m : Mem) (wOff : Nat) (v : BitVec 64),
      wOff < 2048 →
      (wOff + 8 ≤ 64 + 128 * idx.val ∨ 64 + 128 * idx.val + 8 ≤ wOff) →
      (wOff + 8 ≤ 64 + 128 * idx.val + 8 ∨ 64 + 128 * idx.val + 16 ≤ wOff) →
      (wOff + 8 ≤ 64 + 128 * idx.val + 64 ∨ 64 + 128 * idx.val + 72 ≤ wOff) →
      (wOff + 8 ≤ 64 + 128 * idx.val + 72 ∨ 64 + 128 * idx.val + 80 ≤ wOff) →
      (readU64 m (table + BitVec.ofNat 64 (64 + 128 * idx.val)) = 1#64 ∧
       readU64 m (table + BitVec.ofNat 64 (64 + 128 * idx.val + 8)) = 3#64 ∧
       readU64 m (table + BitVec.ofNat 64 (64 + 128 * idx.val + 64)) = w0 ∧
       readU64 m (table + BitVec.ofNat 64 (64 + 128 * idx.val + 72)) = wSteps) →
      (readU64 (writeU64 m (table + BitVec.ofNat 64 wOff) v) (table + BitVec.ofNat 64 (64 + 128 * idx.val)) = 1#64 ∧
       readU64 (writeU64 m (table + BitVec.ofNat 64 wOff) v) (table + BitVec.ofNat 64 (64 + 128 * idx.val + 8)) = 3#64 ∧
       readU64 (writeU64 m (table + BitVec.ofNat 64 wOff) v) (table + BitVec.ofNat 64 (64 + 128 * idx.val + 64)) = w0 ∧
       readU64 (writeU64 m (table + BitVec.ofNat 64 wOff) v) (table + BitVec.ofNat 64 (64 + 128 * idx.val + 72)) = wSteps) := by
    intro m wOff v hwb d0 d1 d2 d3 hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [readU64_writeU64_add_disjoint m table wOff (64 + 128 * idx.val) v d0 ⟨hwb, by omega⟩]; exact hm.1
    · rw [readU64_writeU64_add_disjoint m table wOff (64 + 128 * idx.val + 8) v d1 ⟨hwb, by omega⟩]; exact hm.2.1
    · rw [readU64_writeU64_add_disjoint m table wOff (64 + 128 * idx.val + 64) v d2 ⟨hwb, by omega⟩]; exact hm.2.2.1
    · rw [readU64_writeU64_add_disjoint m table wOff (64 + 128 * idx.val + 72) v d3 ⟨hwb, by omega⟩]; exact hm.2.2.2
  have hslotBaseCases : ∃ k : Nat, k < 4 ∧ sipSlotBaseOff (readU64 mem io) = BitVec.ofNat 64 (64 + 128 * k) := by
    rcases hslotCases with h | h | h | h
    · exact ⟨0, by omega, by rw [sipSlotBaseOff, h]; rfl⟩
    · exact ⟨1, by omega, by rw [sipSlotBaseOff, h]; rfl⟩
    · exact ⟨2, by omega, by rw [sipSlotBaseOff, h]; rfl⟩
    · exact ⟨3, by omega, by rw [sipSlotBaseOff, h]; rfl⟩
  rcases hslotBaseCases with ⟨k, hkLt, hsbEq⟩
  have hsbAdd : ∀ (f : Nat), f ≤ 64 →
      sipSlotBaseOff (readU64 mem io) + BitVec.ofNat 64 f = BitVec.ofNat 64 (64 + 128 * k + f) := by
    intro f _
    rw [hsbEq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  dsimp only [sipHotswapMigrateModel]
  split
  · -- op == 3 (HOTSWAP): only ever writes offsets 16 and (64+128k)+{16,24,32,40,48,56}
    split
    · split
      · exact hinv
      · split
        · split
          · split
            · have ha16 := hsbAdd 16 (by omega)
              have ha24 := hsbAdd 24 (by omega)
              have ha32 := hsbAdd 32 (by omega)
              have ha40 := hsbAdd 40 (by omega)
              have ha48 := hsbAdd 48 (by omega)
              have ha56 := hsbAdd 56 (by omega)
              dsimp only
              change _ ∧ _ ∧ _ ∧ _
              have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
              have h24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
              have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
              have h40 : (40#64 : BitVec 64) = BitVec.ofNat 64 40 := rfl
              have h48 : (48#64 : BitVec 64) = BitVec.ofNat 64 48 := rfl
              have h56 : (56#64 : BitVec 64) = BitVec.ofNat 64 56 := rfl
              rw [h16, h24, h32, h40, h48, h56, ha16, ha24, ha32, ha40, ha48, ha56]
              exact hpresWrite _ 16 _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (hpresWrite _ (64 + 128 * k + 56) _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (hpresWrite _ (64 + 128 * k + 48) _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (hpresWrite _ (64 + 128 * k + 40) _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (hpresWrite _ (64 + 128 * k + 32) _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (hpresWrite _ (64 + 128 * k + 24) _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (hpresWrite _ (64 + 128 * k + 16) _ (by omega) (by omega) (by omega) (by omega) (by omega) hinv))))))
            · exact hinv
          · exact hinv
        · exact hinv
    · exact hinv
  · -- op != 3: check op == 4 (MIGRATE)
    split
    · split
      · split
        · exact hinv
        · rename_i hnotXfer
          have hkNe : k ≠ idx.val := by
            intro hkeq
            have ha8 := hsbAdd 8 (by omega)
            have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
            rw [h8, ha8, hkeq, hinv.2.1] at hnotXfer
            exact hnotXfer rfl
          split
          · dsimp only
            have ha8 := hsbAdd 8 (by omega)
            have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
            have h24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
            rw [h8, h24, ha8]
            split
            · exact hpresWrite _ 24 _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (hpresWrite _ (64 + 128 * k + 8) _ (by omega) (by omega) (by omega) (by omega) (by omega) hinv)
            · exact hpresWrite _ (64 + 128 * k + 8) _ (by omega) (by omega) (by omega) (by omega) (by omega) hinv
          · exact hinv
      · exact hinv
    · exact hinv

/-- **Theorem 2.6 (`sipHotswapMigrate_ast_trace_no_split_brain`)**:
Universal multi-step trace theorem (composed directly with `NobleOsInvariantsSem.evalStoreWorldTrace`!):
Once SIP slot `idx : Fin 4` enters `TRANSFERRED (3#64)` in `mem0`, for ANY finite sequence of
`sipHotswapMigrateProg` calls targeting ANY slots with ANY opcodes, slot `idx` stays live
(`in_use = 1#64`), stays `TRANSFERRED (3#64)`, and preserves `(world_state0, world_steps)`! -/
theorem sipHotswapMigrate_ast_trace_no_split_brain
    (table : BitVec 64) (idx : Fin 4) (w0 wSteps : BitVec 64)
    (mem0 : Mem) (hinv0 : sipSlotTransferredInv table idx w0 wSteps mem0)
    (calls : List (BitVec 64 × BitVec 64 × BitVec 64)) :
    let fullCalls := calls.map (fun c => (table, c.1, c.2.1, c.2.2))
    sipSlotTransferredInv table idx w0 wSteps
      (evalStoreWorldTrace sipHotswapMigrateProg [] mem0 fullCalls) := by
  dsimp only
  induction calls generalizing mem0 with
  | nil => exact hinv0
  | cons c rest ih =>
    exact ih _ (sipHotswapMigrate_preserves_transferred_slot table c.1 c.2.1 c.2.2 idx w0 wSteps mem0 hinv0)

/-- **Theorem 2.7 (`sipHotswapMigrate_x86_bytes_no_split_brain`)**:
ZERO-GAP End-to-End Machine-Code Theorem for `os_sip_exec` `HOTSWAP` + `TRANSITION_MIGRATE`!
Composes `sipHotswapMigrateProg_validated`, `sipHotswapMigrateProg_safe`, `checkStoreWorldSafe_sound`,
`validateStoreWorldLinked_sound`, `sipHotswapMigrate_ast_no_escalation`, and
`sipHotswapMigrate_ast_no_split_brain`:
For EVERY hardware execution `ExecStoreWorldLinked` of the actual 2,694-byte `noble-lower`
x86-64 machine code under arbitrary `havoc` and arbitrary initial stack memory `stackMem0`:
  - Halts within `swStepBound` with full System V AMD64 ABI & `maxStackUsed ≤ 632`
  - Any `HOTSWAP` cap/stack/budget escalation fails closed (`post.rax = -19#64`, `post.mem = init.mem0`)
  - Any successful `HOTSWAP` strictly enforces `sipSubsumes cNew cOld` (`c_new ⊑ c_old`)
  - `TRANSFERRED (3#64)` is an irreversible absorbing state: `post.mem = init.mem0`,
    `run_state' = 3#64`, `(world0, world_steps)` unchanged, and `post.rax = -17#64` for
    `HOTSWAP` / `MIGRATE`! -/
theorem sipHotswapMigrate_x86_bytes_no_split_brain
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 632 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat sipHotswapMigrateEntryPre init writable) :
    let r0 := readU64 init.mem0 init.rsi
    let cOld := sipContractFromMem init.mem0 init.rdi r0
    let cNew := sipNewContractFromIo init.mem0 init.rsi
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked sipHotswapMigrateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound sipHotswapMigrateProg [] init ∧
      post.halted = true ∧
      -- 1. HOTSWAP directional subsumption & fail-closed escalation (-19)
      (init.rdx = 3#64 →
        r0.toNat < 4 →
        readU64 init.mem0 (init.rdi + sipSlotBaseOff r0) = 1#64 →
        readU64 init.mem0 (sipFieldAddr init.rdi r0 8#64) = 1#64 →
        (readU64 init.mem0 (init.rsi + 8#64)).toNat < (readU64 init.mem0 init.rdi).toNat →
        (readU64 init.mem0 (init.rsi + 8#64)).toNat < 16 →
        (¬ sipSubsumes cNew cOld → post.rax = (-19#64) ∧ post.mem = init.mem0) ∧
        (post.rax = 0#64 → sipSubsumes cNew cOld)) ∧
      -- 2. TRANSFERRED (3) irreversible absorbing no-split-brain state (-17)
      (r0.toNat < 4 →
        readU64 init.mem0 (init.rdi + sipSlotBaseOff r0) = 1#64 →
        readU64 init.mem0 (sipFieldAddr init.rdi r0 8#64) = 3#64 →
        post.mem = init.mem0 ∧
        readU64 post.mem (sipFieldAddr init.rdi r0 8#64) = 3#64 ∧
        readU64 post.mem (sipFieldAddr init.rdi r0 64#64) =
          readU64 init.mem0 (sipFieldAddr init.rdi r0 64#64) ∧
        readU64 post.mem (sipFieldAddr init.rdi r0 72#64) =
          readU64 init.mem0 (sipFieldAddr init.rdi r0 72#64) ∧
        ((init.rdx = 3#64 ∨ init.rdx = 4#64) → post.rax = (-17#64))) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 632 := by
  dsimp only
  intro havoc
  have hsafe := checkStoreWorldSafe_sound sipHotswapMigrateProg [] sipHotswapMigrateEntryPre
    sipHotswapMigrateProg_safe init writable hpre
  have hsound := validateStoreWorldLinked_sound sipHotswapMigrateProg []
    sipHotswapMigrateChunks sipHotswapMigrateChunks
    sipHotswapMigrateProg_validated (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound sipHotswapMigrateProg [] ≤ stackLimit
        rw [sipHotswapMigrateProg_static_stack_bound]; exact hstack)
    hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  dsimp only [List.map] at hsteps hrax hmemPt hstk
  have hmemEq : post.mem =
      (evalStoreWorldProg sipHotswapMigrateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  rw [sipHotswapMigrateProg_static_stack_bound] at hstk
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · intro hop3 hslot huse hrun hks1 hks2
    have hast := sipHotswapMigrate_ast_no_escalation init.rdi init.rsi init.rcx init.mem0
      hslot huse hrun hks1 hks2
    dsimp only at hast
    rw [hrax, hmemEq, hop3]
    exact hast
  · intro hslot huse hxfer
    have hast := sipHotswapMigrate_ast_no_split_brain init.rdi init.rsi init.rdx init.rcx init.mem0
      hslot huse hxfer
    dsimp only at hast
    rw [hrax, hmemEq]
    exact hast

/-! ============================================================================
    SECTION 3: `meshDelegateProg` (`os_mesh_proto` `DELEGATE_CAP`, 689 B x86-64)
    ============================================================================ -/

/-- Exact `StoreWorldProg` AST for `os_mesh_proto` `DELEGATE_CAP` (22 slots, 176 B frame,
184 B static stack), lowered directly from `os_mesh_delegate.nssa`. -/
def meshDelegateProg : StoreWorldProg where
  numSlots := 22
  frameBytes := 176
  retSlot := 17
  body :=
    (.pair
      (.pair
        (.pair
          (.setConst 4 (0x0#64))
          (.pair
            (.setConst 5 (0x1#64))
            (.setConst 6 (0x8#64))))
        (.pair
          (.pair
            (.setConst 7 (0x10#64))
            (.setConst 8 (0x20#64)))
          (.pair
            (.setConst 9 (0x28#64))
            (.setConst 10 (0x1f#64)))))
      (.pair
        (.pair
          (.pair
            (.load .ram .u64 11 1 4)
            (.load .ram .u64 12 1 6))
          (.pair
            (.load .ram .u64 13 1 7)
            (.binOp .ule 14 11 10)))
        (.pair
          (.pair
            (.binOp .ule 15 12 10)
            (.binOp .band 16 14 15))
          (.pair
            (.setConst 17 (0xffffffffffffffde#64))
            (.ifNz 16
              (.pair
                (.binOp .band 18 11 7)
                (.ifNz 18
                  (.pair
                    (.binOp .ult 19 13 6)
                    (.ifNz 19
                      (.pair
                        (.pair
                          (.binOp .band 20 11 12)
                          (.binOp .add 21 13 5))
                        (.pair
                          (.store .ram .u64 1 8 20)
                          (.pair
                            (.store .ram .u64 1 9 21)
                            (.setConst 17 (0x0#64)))))
                      (.setConst 17 (0xffffffffffffffe0#64))))
                  (.setConst 17 (0xffffffffffffffe2#64))))
              (.setConst 17 (0xffffffffffffffde#64)))))))

/-- Exact 689-byte compiled x86-64 machine-code image emitted by
`noble-lower compile-store-world` for `meshDelegateProg`, chunked into `<= 64 B` blocks. -/
def meshDelegateChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x1f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xde, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x12, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24],
  [0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xcf, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x85, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84],
  [0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xe2, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
  [0xff, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0xe9, 0x12, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xde, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xb0, 0x00, 0x00, 0x00, 0x5b, 0xc3]
]

/-- Consumer-owned entry extent precondition for `meshDelegateProg`:
`%pkt` (arg 0) writable 256 B, `%io` (arg 1) writable 64 B. -/
def meshDelegateEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 256), (1, 64)]
  hasWorldToken := true

/-- **Theorem 3.1 (`meshDelegateProg_validated`)**:
Reflective linked-binary validation of the actual 689-byte `noble-lower` x86-64 machine code
against `meshDelegateProg`, discharged purely by kernel `rfl`. -/
theorem meshDelegateProg_validated :
    validateStoreWorldLinked meshDelegateProg [] meshDelegateChunks meshDelegateChunks = true := rfl

/-- **Theorem 3.2 (`meshDelegateProg_safe`)**:
Reflective memory, region-class (`.ram`), and linear-`World` safety check of
`meshDelegateProg`, discharged purely by kernel `rfl`. -/
theorem meshDelegateProg_safe :
    checkStoreWorldSafe meshDelegateProg [] meshDelegateEntryPre = true := rfl

/-- **Theorem 3.3 (`meshDelegateProg_static_stack_bound`)**:
Exact static stack bound of `meshDelegateProg` (`8 B push rbx + 176 B frame = 184 B`). -/
theorem meshDelegateProg_static_stack_bound :
    swStaticStackBound meshDelegateProg [] = 184 := rfl

private def meshDelegateModel (io : BitVec 64) (mem : Mem) : BitVec 64 × Mem :=
  let parent := readU64 mem io
  let req := readU64 mem (io + 8#64)
  let hops := readU64 mem (io + 16#64)
  if BitVec.ule parent 0x1F#64 && BitVec.ule req 0x1F#64 then
    if (parent &&& 0x10#64) != 0#64 then
      if BitVec.ult hops 8#64 then
        let m1 := writeU64 mem (io + 32#64) (parent &&& req)
        let m2 := writeU64 m1 (io + 40#64) (hops + 1#64)
        (0#64, m2)
      else
        ((-32#64), mem)
    else
      ((-30#64), mem)
  else
    ((-34#64), mem)

private theorem meshDelegateProg_eval_eq (pkt io op arg : BitVec 64) (mem : Mem) :
    evalStoreWorldProg meshDelegateProg [] pkt io op arg mem =
    meshDelegateModel io mem := by
  dsimp only [meshDelegateModel]
  rw [evalStoreWorldProg_eq_evalSWRet]
  dsimp only [meshDelegateProg, flattenSW, flattenSWGo]
  have hInit0 : initSlotEnv pkt io op arg 0 = pkt := rfl
  have hInit1 : initSlotEnv pkt io op arg 1 = io := rfl
  have hInit2 : initSlotEnv pkt io op arg 2 = op := rfl
  have hInit3 : initSlotEnv pkt io op arg 3 = arg := rfl
  refine step_setConst (fun e1 s1 o1 => ?_)
  refine step_setConst (fun e2 s2 o2 => ?_)
  refine step_setConst (fun e3 s3 o3 => ?_)
  refine step_setConst (fun e4 s4 o4 => ?_)
  refine step_setConst (fun e5 s5 o5 => ?_)
  refine step_setConst (fun e6 s6 o6 => ?_)
  refine step_setConst (fun e7 s7 o7 => ?_)
  have h_e7_1 := (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 (keep_slot o1 hInit1)))))))
  have h_e7_4 := (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 (keep_slot o2 s1))))))
  refine step_load_u64 h_e7_1 h_e7_4 (fun e8 s8 o8 => ?_)
  have h_e8_6 := (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 s3)))))
  refine step_load_u64 (keep_slot o8 h_e7_1) h_e8_6 (fun e9 s9 o9 => ?_)
  have h_e9_1 := (keep_slot o9 (keep_slot o8 h_e7_1))
  have h_e9_7 := (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 s4)))))
  refine step_load_u64 h_e9_1 h_e9_7 (fun e10 s10 o10 => ?_)
  have h_e10_11 := (keep_slot o10 (keep_slot o9 s8))
  have h_e10_10 := (keep_slot o10 (keep_slot o9 (keep_slot o8 s7)))
  refine step_binOp h_e10_11 h_e10_10 (fun e11 s11 o11 => ?_)
  have h_e11_12 := (keep_slot o11 (keep_slot o10 s9))
  refine step_binOp h_e11_12 (keep_slot o11 h_e10_10) (fun e12 s12 o12 => ?_)
  refine step_binOp (keep_slot o12 s11) s12 (fun e13 s13 o13 => ?_)
  refine step_setConst (fun e14 s14 o14 => ?_)
  refine step_ifNz (keep_slot o14 s13) (fun hc15 => ?_) (fun hc15 => ?_)
  · dsimp only [evalScalarBinOp, flattenSWGo] at hc15 ⊢
    try simp only [BitVec.add_zero] at hc15
    try simp only [bv64_sh5_mod] at hc15
    try simp only [bv64_sh7_mod] at hc15
    try simp only [bv64_bool_and] at hc15
    try simp only [bv64_bool_or] at hc15
    try simp only [bv64_bool_bne_zero] at hc15
    simp only [hc15, ↓reduceIte]
    have h_e14_11 := (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 h_e10_11))))
    have h_e14_7 := (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 h_e9_7)))))
    refine step_binOp h_e14_11 h_e14_7 (fun e16 s16 o16 => ?_)
    refine step_ifNz s16 (fun hc17 => ?_) (fun hc17 => ?_)
    · dsimp only [evalScalarBinOp, flattenSWGo] at hc17 ⊢
      try simp only [BitVec.add_zero] at hc17
      try simp only [bv64_sh5_mod] at hc17
      try simp only [bv64_sh7_mod] at hc17
      try simp only [bv64_bool_and] at hc17
      try simp only [bv64_bool_or] at hc17
      try simp only [bv64_bool_bne_zero] at hc17
      simp only [hc17, ↓reduceIte]
      have h_e16_13 := (keep_slot o16 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 s10)))))
      have h_e16_6 := (keep_slot o16 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 h_e8_6)))))))
      refine step_binOp h_e16_13 h_e16_6 (fun e18 s18 o18 => ?_)
      refine step_ifNz s18 (fun hc19 => ?_) (fun hc19 => ?_)
      · dsimp only [evalScalarBinOp, flattenSWGo] at hc19 ⊢
        try simp only [BitVec.add_zero] at hc19
        try simp only [bv64_sh5_mod] at hc19
        try simp only [bv64_sh7_mod] at hc19
        try simp only [bv64_bool_and] at hc19
        try simp only [bv64_bool_or] at hc19
        try simp only [bv64_bool_bne_zero] at hc19
        simp only [hc19, ↓reduceIte]
        have h_e18_11 := (keep_slot o18 (keep_slot o16 h_e14_11))
        have h_e18_12 := (keep_slot o18 (keep_slot o16 (keep_slot o14 (keep_slot o13 (keep_slot o12 h_e11_12)))))
        refine step_binOp h_e18_11 h_e18_12 (fun e20 s20 o20 => ?_)
        have h_e20_13 := (keep_slot o20 (keep_slot o18 h_e16_13))
        have h_e20_5 := (keep_slot o20 (keep_slot o18 (keep_slot o16 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 (keep_slot o5 (keep_slot o4 (keep_slot o3 s2)))))))))))))))
        refine step_binOp h_e20_13 h_e20_5 (fun e21 s21 o21 => ?_)
        have h_e21_1 := (keep_slot o21 (keep_slot o20 (keep_slot o18 (keep_slot o16 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 h_e9_1)))))))))
        have h_e21_8 := (keep_slot o21 (keep_slot o20 (keep_slot o18 (keep_slot o16 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 (keep_slot o6 s5)))))))))))))
        refine step_store_u64 h_e21_1 h_e21_8 (keep_slot o21 s20) ?_
        have h_e21_9 := (keep_slot o21 (keep_slot o20 (keep_slot o18 (keep_slot o16 (keep_slot o14 (keep_slot o13 (keep_slot o12 (keep_slot o11 (keep_slot o10 (keep_slot o9 (keep_slot o8 (keep_slot o7 s6))))))))))))
        refine step_store_u64 h_e21_1 h_e21_9 s21 ?_
        refine step_setConst (fun e22 s22 o22 => ?_)
        rw [step_done s22]
        try dsimp only [evalScalarBinOp]
        try simp only [BitVec.add_zero]
        try simp only [bv64_sh5_mod]
        try simp only [bv64_sh7_mod]
        try rfl
      · dsimp only [evalScalarBinOp, flattenSWGo] at hc19 ⊢
        try simp only [BitVec.add_zero] at hc19
        try simp only [bv64_sh5_mod] at hc19
        try simp only [bv64_sh7_mod] at hc19
        try simp only [bv64_bool_and] at hc19
        try simp only [bv64_bool_or] at hc19
        try simp only [bv64_bool_bne_zero] at hc19
        simp only [hc19, Bool.false_eq_true, ↓reduceIte]
        refine step_setConst (fun e23 s23 o23 => ?_)
        rw [step_done s23]
        try dsimp only [evalScalarBinOp]
        try simp only [BitVec.add_zero]
        try simp only [bv64_sh5_mod]
        try simp only [bv64_sh7_mod]
        try rfl
    · dsimp only [evalScalarBinOp, flattenSWGo] at hc17 ⊢
      try simp only [BitVec.add_zero] at hc17
      try simp only [bv64_sh5_mod] at hc17
      try simp only [bv64_sh7_mod] at hc17
      try simp only [bv64_bool_and] at hc17
      try simp only [bv64_bool_or] at hc17
      try simp only [bv64_bool_bne_zero] at hc17
      simp only [hc17, Bool.false_eq_true, ↓reduceIte]
      refine step_setConst (fun e24 s24 o24 => ?_)
      rw [step_done s24]
      try dsimp only [evalScalarBinOp]
      try simp only [BitVec.add_zero]
      try simp only [bv64_sh5_mod]
      try simp only [bv64_sh7_mod]
      try rfl
  · dsimp only [evalScalarBinOp, flattenSWGo] at hc15 ⊢
    try simp only [BitVec.add_zero] at hc15
    try simp only [bv64_sh5_mod] at hc15
    try simp only [bv64_sh7_mod] at hc15
    try simp only [bv64_bool_and] at hc15
    try simp only [bv64_bool_or] at hc15
    try simp only [bv64_bool_bne_zero] at hc15
    simp only [hc15, Bool.false_eq_true, ↓reduceIte]
    refine step_setConst (fun e25 s25 o25 => ?_)
    rw [step_done s25]
    try dsimp only [evalScalarBinOp]
    try simp only [BitVec.add_zero]
    try simp only [bv64_sh5_mod]
    try simp only [bv64_sh7_mod]
    try rfl

/-- **Theorem 3.4 (`meshDelegateProg_refines_spec`)**:
Exact functional refinement between the concrete `meshDelegateProg` AST and the high-level
`NobleOsInvariantsSem.meshDelegateCap` specification for ALL inputs and memory states! -/
theorem meshDelegateProg_refines_spec (pkt io op arg : BitVec 64) (mem : Mem) :
    let parentCaps := readU64 mem io
    let reqCaps := readU64 mem (io + 8#64)
    let curHops := readU64 mem (io + 16#64)
    let res := evalStoreWorldProg meshDelegateProg [] pkt io op arg mem
    let spec := NobleOsInvariantsSem.meshDelegateCap parentCaps reqCaps curHops
    (spec.1 = OS_OK →
      res.1 = 0#64 ∧
      readU64 res.2 (io + 32#64) = spec.2.1 ∧
      readU64 res.2 (io + 40#64) = spec.2.2) ∧
    (spec.1 = ERR_MESH_CAP_DENIED → res.1 = (-30#64) ∧ res.2 = mem) ∧
    (spec.1 = ERR_DELEGATION_HOPS → res.1 = (-32#64) ∧ res.2 = mem) ∧
    (spec.1 = ERR_MESH_BAD_CAPS → res.1 = (-34#64) ∧ res.2 = mem) := by
  dsimp only
  rw [meshDelegateProg_eval_eq]
  dsimp only [meshDelegateModel, NobleOsInvariantsSem.meshDelegateCap,
              MESH_CAP_ALL, MESH_CAP_DELEGATE, MESH_MAX_HOPS]
  have huleP : BitVec.ule (readU64 mem io) 0x1f#64 = decide ((readU64 mem io).toNat ≤ 0x1F) := rfl
  have huleR : BitVec.ule (readU64 mem (io + 8#64)) 0x1f#64 = decide ((readU64 mem (io + 8#64)).toNat ≤ 0x1F) := rfl
  have hultH : BitVec.ult (readU64 mem (io + 16#64)) 8#64 = decide ((readU64 mem (io + 16#64)).toNat < 8) := rfl
  rw [huleP, huleR, hultH]
  cases hcaps : decide ((readU64 mem io).toNat ≤ 0x1F) && decide ((readU64 mem (io + 8#64)).toNat ≤ 0x1F)
  · simp [OS_OK, ERR_MESH_CAP_DENIED, ERR_DELEGATION_HOPS, ERR_MESH_BAD_CAPS]
  · simp only [↓reduceIte]
    cases hdel : ((readU64 mem io &&& 0x10#64) != 0#64)
    · simp [OS_OK, ERR_MESH_CAP_DENIED, ERR_DELEGATION_HOPS, ERR_MESH_BAD_CAPS]
    · simp only [↓reduceIte]
      by_cases hhops : (readU64 mem (io + 16#64)).toNat < 8
      · simp only [hhops, decide_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _
          refine ⟨trivial, ?_, NobleMemSem.readU64_writeU64_same _ _ _⟩
          have hdisj := readU64_writeU64_add_disjoint
            (writeU64 mem (io + 32#64) (readU64 mem io &&& readU64 mem (io + 8#64)))
            io 40 32 (readU64 mem (io + 16#64) + 1#64) (Or.inr (by omega)) ⟨by omega, by omega⟩
          change readU64 (writeU64 (writeU64 mem (io + 32#64) (readU64 mem io &&& readU64 mem (io + 8#64)))
            (io + BitVec.ofNat 64 40) (readU64 mem (io + 16#64) + 1#64)) (io + BitVec.ofNat 64 32) = _
          rw [hdisj]
          exact NobleMemSem.readU64_writeU64_same _ _ _
        · intro h; simp [OS_OK, ERR_MESH_CAP_DENIED] at h
        · intro h; simp [OS_OK, ERR_DELEGATION_HOPS] at h
        · intro h; simp [OS_OK, ERR_MESH_BAD_CAPS] at h
      · simp only [hhops, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp [OS_OK, ERR_MESH_CAP_DENIED, ERR_DELEGATION_HOPS, ERR_MESH_BAD_CAPS]

/-- **Theorem 3.5 (`meshDelegateProg_ast_attenuated_and_hop_bounded`)**:
Composes `meshDelegateProg_refines_spec` directly with
`NobleOsInvariantsSem.os_mesh_delegate_attenuated_and_bounded`!
For ALL inputs and memory states, executing `meshDelegateProg` either fails closed with
`(-30 / -32 / -34)` and ZERO memory mutation, OR succeeds with `rc = 0#64`,
`child_caps ⊆ parent_caps`, `child_caps ⊆ req`, `child_caps ≤ 0x1F`, and
`next_hops = cur_hops + 1 ≤ 8`! -/
theorem meshDelegateProg_ast_attenuated_and_hop_bounded (pkt io op arg : BitVec 64) (mem : Mem) :
    let parentCaps := readU64 mem io
    let reqCaps := readU64 mem (io + 8#64)
    let curHops := readU64 mem (io + 16#64)
    let res := evalStoreWorldProg meshDelegateProg [] pkt io op arg mem
    let childCaps := readU64 res.2 (io + 32#64)
    let nextHops := readU64 res.2 (io + 40#64)
    ((res.1 = (-30#64) ∨ res.1 = (-32#64) ∨ res.1 = (-34#64)) ∧ res.2 = mem) ∨
    (res.1 = 0#64 ∧
      (childCaps &&& parentCaps) = childCaps ∧
      (childCaps &&& ~~~parentCaps) = 0#64 ∧
      (childCaps &&& reqCaps) = childCaps ∧
      (childCaps &&& ~~~reqCaps) = 0#64 ∧
      childCaps.toNat ≤ MESH_CAP_ALL ∧
      nextHops = curHops + 1#64 ∧
      nextHops.toNat = curHops.toNat + 1 ∧
      nextHops.toNat ≤ MESH_MAX_HOPS ∧
      (parentCaps &&& MESH_CAP_DELEGATE) ≠ 0#64) := by
  dsimp only
  have href := meshDelegateProg_refines_spec pkt io op arg mem
  have hspec := NobleOsInvariantsSem.os_mesh_delegate_attenuated_and_bounded
    (readU64 mem io) (readU64 mem (io + 8#64)) (readU64 mem (io + 16#64))
  dsimp only at href hspec
  rcases href with ⟨hok, h30, h32, h34⟩
  rcases hspec with ⟨hspecOk, _, _⟩
  unfold NobleOsInvariantsSem.meshDelegateCap at hok h30 h32 h34 hspecOk
  by_cases hcaps : decide ((readU64 mem io).toNat ≤ MESH_CAP_ALL) &&
                   decide ((readU64 mem (io + 8#64)).toNat ≤ MESH_CAP_ALL)
  · simp only [hcaps, ↓reduceIte] at hok h30 h32 h34 hspecOk
    by_cases hdel : ((readU64 mem io &&& MESH_CAP_DELEGATE) != 0#64)
    · simp only [hdel, ↓reduceIte] at hok h30 h32 h34 hspecOk
      by_cases hhops : (readU64 mem (io + 16#64)).toNat < MESH_MAX_HOPS
      · simp only [hhops, ↓reduceIte] at hok hspecOk
        right
        rcases hok trivial with ⟨hrc, hch, hnh⟩
        rw [hch, hnh]
        rcases hspecOk trivial with ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩
        exact ⟨hrc, h1, h2, h3, h4, h5, rfl, h7, h8, h9⟩
      · simp only [hhops, ↓reduceIte] at h32
        left
        rcases h32 trivial with ⟨hrc, hmem⟩
        exact ⟨Or.inr (Or.inl hrc), hmem⟩
    · simp only [hdel] at h30
      left
      rcases h30 rfl with ⟨hrc, hmem⟩
      exact ⟨Or.inl hrc, hmem⟩
  · simp only [hcaps] at h34
    left
    rcases h34 rfl with ⟨hrc, hmem⟩
    exact ⟨Or.inr (Or.inr hrc), hmem⟩

/-- **Theorem 3.6 (`meshDelegate_x86_bytes_attenuated_and_hop_bounded`)**:
ZERO-GAP End-to-End Machine-Code Theorem for `os_mesh_proto` `DELEGATE_CAP`!
Composes `meshDelegateProg_validated`, `meshDelegateProg_safe`, `checkStoreWorldSafe_sound`,
`validateStoreWorldLinked_sound`, `meshDelegateProg_refines_spec`,
`meshDelegateProg_ast_attenuated_and_hop_bounded`, and
`NobleOsInvariantsSem.os_mesh_delegate_attenuated_and_hop_bounded`:
For EVERY hardware execution `ExecStoreWorldLinked` of the actual 689-byte `noble-lower`
x86-64 machine code under arbitrary `havoc` and arbitrary initial stack memory `stackMem0`:
  - Halts within `swStepBound` with full System V AMD64 ABI & `maxStackUsed ≤ 184`
  - Either rejects fail-closed (`-30 / -32 / -34`) with ZERO mutation (`post.mem = init.mem0`)
    — specifically `-30#64` if missing `CAP_DELEGATE (0x10)` and `-32#64` if `cur_hops ≥ 8`
  - OR succeeds (`post.rax = 0#64`) with `child_caps ⊆ parent_caps`, `child_caps ⊆ req`,
    `child_caps ≤ 0x1F`, and `next_hops = cur_hops + 1 ≤ 8`! -/
theorem meshDelegate_x86_bytes_attenuated_and_hop_bounded
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 184 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat meshDelegateEntryPre init writable) :
    let parentCaps := readU64 init.mem0 init.rsi
    let reqCaps := readU64 init.mem0 (init.rsi + 8#64)
    let curHops := readU64 init.mem0 (init.rsi + 16#64)
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked meshDelegateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound meshDelegateProg [] init ∧
      post.halted = true ∧
      (((post.rax = (-30#64) ∨ post.rax = (-32#64) ∨ post.rax = (-34#64)) ∧ post.mem = init.mem0) ∨
       (post.rax = 0#64 ∧
        let childCaps := readU64 post.mem (init.rsi + 32#64)
        let nextHops := readU64 post.mem (init.rsi + 40#64)
        (childCaps &&& parentCaps) = childCaps ∧
        (childCaps &&& ~~~parentCaps) = 0#64 ∧
        (childCaps &&& reqCaps) = childCaps ∧
        (childCaps &&& ~~~reqCaps) = 0#64 ∧
        childCaps.toNat ≤ MESH_CAP_ALL ∧
        nextHops = curHops + 1#64 ∧
        nextHops.toNat = curHops.toNat + 1 ∧
        nextHops.toNat ≤ MESH_MAX_HOPS ∧
        (parentCaps &&& MESH_CAP_DELEGATE) ≠ 0#64)) ∧
      (parentCaps.toNat ≤ MESH_CAP_ALL →
        reqCaps.toNat ≤ MESH_CAP_ALL →
        (parentCaps &&& MESH_CAP_DELEGATE) = 0#64 →
        post.rax = (-30#64) ∧ post.mem = init.mem0) ∧
      (parentCaps.toNat ≤ MESH_CAP_ALL →
        reqCaps.toNat ≤ MESH_CAP_ALL →
        (parentCaps &&& MESH_CAP_DELEGATE) ≠ 0#64 →
        MESH_MAX_HOPS ≤ curHops.toNat →
        post.rax = (-32#64) ∧ post.mem = init.mem0) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 184 := by
  dsimp only
  intro havoc
  have hsafe := checkStoreWorldSafe_sound meshDelegateProg [] meshDelegateEntryPre
    meshDelegateProg_safe init writable hpre
  have hsound := validateStoreWorldLinked_sound meshDelegateProg []
    meshDelegateChunks meshDelegateChunks
    meshDelegateProg_validated (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound meshDelegateProg [] ≤ stackLimit
        rw [meshDelegateProg_static_stack_bound]; exact hstack)
    hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  dsimp only [List.map] at hsteps hrax hmemPt hstk
  have hmemEq : post.mem =
      (evalStoreWorldProg meshDelegateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hmain := meshDelegateProg_ast_attenuated_and_hop_bounded
    init.rdi init.rsi init.rdx init.rcx init.mem0
  have href := meshDelegateProg_refines_spec init.rdi init.rsi init.rdx init.rcx init.mem0
  have hspec := NobleOsInvariantsSem.os_mesh_delegate_attenuated_and_bounded
    (readU64 init.mem0 init.rsi) (readU64 init.mem0 (init.rsi + 8#64))
    (readU64 init.mem0 (init.rsi + 16#64))
  dsimp only at hmain href hspec
  rw [← hmemEq, ← hrax] at hmain href
  rw [meshDelegateProg_static_stack_bound] at hstk
  refine ⟨steps, post, hexec, hsteps, hhalt, hmain, ?_, ?_, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · intro hp hr hnodel
    exact href.2.1 (hspec.2.1 hp hr hnodel)
  · intro hp hr hhasdel hge
    exact href.2.2.1 (hspec.2.2 hp hr hhasdel hge)

end NobleOsAstRefinementSem

/-! ============================================================================
    AXIOM AUDIT FOR EVERY EXPORTED THEOREM (19 EXPORTED THEOREMS)
    Must be strictly a subset of `["propext", "Classical.choice", "Quot.sound"]`.
    ============================================================================ -/
#print axioms NobleOsAstRefinementSem.capAttenuateProg_validated
#print axioms NobleOsAstRefinementSem.capAttenuateProg_safe
#print axioms NobleOsAstRefinementSem.capAttenuateProg_static_stack_bound
#print axioms NobleOsAstRefinementSem.capAttenuateProg_ast_exact
#print axioms NobleOsAstRefinementSem.capAttenuateProg_ast_no_escalation
#print axioms NobleOsAstRefinementSem.capAttenuate_x86_bytes_no_escalation
#print axioms NobleOsAstRefinementSem.sipHotswapMigrateProg_validated
#print axioms NobleOsAstRefinementSem.sipHotswapMigrateProg_safe
#print axioms NobleOsAstRefinementSem.sipHotswapMigrateProg_static_stack_bound
#print axioms NobleOsAstRefinementSem.sipHotswapMigrate_ast_no_escalation
#print axioms NobleOsAstRefinementSem.sipHotswapMigrate_ast_no_split_brain
#print axioms NobleOsAstRefinementSem.sipHotswapMigrate_ast_trace_no_split_brain
#print axioms NobleOsAstRefinementSem.sipHotswapMigrate_x86_bytes_no_split_brain
#print axioms NobleOsAstRefinementSem.meshDelegateProg_validated
#print axioms NobleOsAstRefinementSem.meshDelegateProg_safe
#print axioms NobleOsAstRefinementSem.meshDelegateProg_static_stack_bound
#print axioms NobleOsAstRefinementSem.meshDelegateProg_refines_spec
#print axioms NobleOsAstRefinementSem.meshDelegateProg_ast_attenuated_and_hop_bounded
#print axioms NobleOsAstRefinementSem.meshDelegate_x86_bytes_attenuated_and_hop_bounded
