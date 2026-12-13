import NobleNativeSrc
import NobleLitFindSource

/-!
Every access literal_find's source program makes stays inside its call's
regions: the 72-byte context at `rdi` and the haystack at `rsi`, whose length
the caller passes in `rcx`. The proof tracks only addresses: the slots that
form them, the needle length `1 ≤ N ≤ 64` the program checks before its
loops, and a scan position `P` that never passes the haystack's end. It uses
the kernel-independent tools in `NobleNativeSrc`; the rest is this kernel's
loop invariants.
-/
set_option autoImplicit false
namespace NobleSearch.LiteralFind
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Refine
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-- The literal_find call: the context at `rdi` and the haystack at `rsi`, read-only and
initialized by the caller. -/
def call (regs : RegFile) (stackMem0 : Mem) (ctx hay : Array UInt8) : Call :=
  ⟨regs, stackMem0, [⟨regs .rdi, ctx.size, false⟩, ⟨regs .rsi, hay.size, false⟩],
    ctx.map some ++ hay.map some⟩

section
variable {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}

private theorem parts (hv : valid layout (call regs stk ctx hay) = true) :
    (regs .rdi).toNat + ctx.size ≤ 2^64 ∧ (regs .rsi).toNat + hay.size ≤ 2^64 ∧
    ((regs .rdi).toNat + ctx.size ≤ (regs .rsi).toNat ∨
      (regs .rsi).toNat + hay.size ≤ (regs .rdi).toNat) := by
  simp only [valid, call, total, disjoint, apart, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  omega

/-- A context access of `n ≥ 1` bytes at offset `k`, `k + n ≤ 72`. -/
theorem fits_ctx (hv : valid layout (call regs stk ctx hay) = true) {k n : Nat} (hn : 1 ≤ n)
    (hk : k + n ≤ ctx.size) (init : Nat → Bool) :
    loadFits (call regs stk ctx hay) init (regs .rdi + w k) n = true := by
  obtain ⟨h1, -, -⟩ := parts hv
  have hj : (regs .rdi + w k).toNat = (regs .rdi).toNat + k := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rdi).toNat + k) &&
      decide ((regs .rdi).toNat + k + n ≤ (regs .rdi).toNat + ctx.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [loadFits, call, locate, hj, c1, ↓reduceIte, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  intro i hi
  right
  have h : k + i < ctx.size := by omega
  simp [Array.getElem?_append, h]

/-- A haystack access of `n ≥ 1` bytes at offset `k`, `k + n` within the haystack. -/
theorem fits_hay (hv : valid layout (call regs stk ctx hay) = true) {k n : Nat} (hn : 1 ≤ n)
    (hk : k + n ≤ hay.size) (init : Nat → Bool) :
    loadFits (call regs stk ctx hay) init (regs .rsi + w k) n = true := by
  obtain ⟨-, h2, h3⟩ := parts hv
  have hj : (regs .rsi + w k).toNat = (regs .rsi).toNat + k := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rsi).toNat + k) &&
      decide ((regs .rsi).toNat + k + n ≤ (regs .rdi).toNat + ctx.size)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (decide ((regs .rsi).toNat ≤ (regs .rsi).toNat + k) &&
      decide ((regs .rsi).toNat + k + n ≤ (regs .rsi).toNat + hay.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [loadFits, call, locate, hj, c1, c2, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  intro i hi
  right
  have h4 : ¬ (ctx.size + k + i < ctx.size) := by omega
  have h5 : ctx.size + k + i - ctx.size = k + i := by omega
  have h6 : k + i < hay.size := by omega
  simp [Array.getElem?_append, h4, h5, Array.getElem?_eq_getElem h6]

/-- Slots fixed before the loops: arguments, constants and the needle length `N`. -/
structure Fix (regs : RegFile) (N : Nat) (env : SEnv) : Prop where
  s0 : env 0 = regs .rdi
  s1 : env 1 = regs .rsi
  s3 : env 3 = regs .rcx
  s4 : env 4 = 0#64
  s5 : env 5 = 1#64
  s7 : env 7 = 7#64
  s8 : env 8 = 8#64
  s16 : env 16 = w N
  s27 : env 27 = w (N - 1)
  s31 : env 31 = w (N - 2)

theorem Fix.upd {N : Nat} {env : SEnv} (h : Fix regs N env) {k : Nat}
    (hk : [0, 1, 3, 4, 5, 7, 8, 16, 27, 31].contains k = false) (v : W) :
    Fix regs N (X86_64CallLinkSem.updateSlot env k v) := by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at hk
  obtain ⟨h0, h1, h3, h4, h5, h7, h8, h16, h27, h31⟩ := hk
  obtain ⟨e0, e1, e3, e4, e5, e7, e8, e16, e27, e31⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [upd_apply, beq_iff_eq, Ne.symm h0, Ne.symm h1, Ne.symm h3, Ne.symm h4, Ne.symm h5,
      Ne.symm h7, Ne.symm h8, Ne.symm h16, Ne.symm h27, Ne.symm h31, ↓reduceIte] <;> assumption

/-- Close `Fix` of an updated environment from `Fix` of the original. -/
macro "fix_upd" h:term : tactic =>
  `(tactic| (repeat (first | exact $h | refine Fix.upd ?_ rfl _)))

/-! ### Loop 4: the tail compare -/

theorem loop4_step (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    {N P k : Nat} (hN : N ≤ 64) (hk : k < N) (hP : P + N ≤ hay.size) {env : SEnv} {mw : World}
    {g : Gh} (hf : Fix regs N env) (h82 : env 82 = BitVec.ofNat 64 k) (h34 : env 34 = w P)
    (hok : g.ok = true) :
    let r := stepG (evalG (call regs stk ctx hay) loop4) 82 (BitVec.ofNat 64 k) env mw g
    (r.2.2.1 = .cont ∧ Fix regs N r.1 ∧ r.1 82 = BitVec.ofNat 64 (k+1) ∧ r.1 34 = w P ∧
      r.2.2.2.ok = true) ∨
    (r.2.2.1 = .brk ∧ Fix regs N r.1 ∧ r.1 34 = w P ∧ r.2.2.2.ok = true) := by
  intro r
  have hr : r = stepG (fun e m g0 => evalListG (call regs stk ctx hay) [loop4] e m g0) 82
      (BitVec.ofNat 64 k) env mw g := by
    simp only [r, evalListG_single]
  rw [hr]
  unfold loop4
  run_src
  have h1 : loadFits (call regs stk ctx hay) g.init (regs .rsi + (w P + BitVec.ofNat 64 k)) 1 = true := by
    rw [show w P + BitVec.ofNat 64 k = w (P + k) by simp [w, BitVec.ofNat_add]]
    exact fits_hay hv (by decide) (by omega) _
  have h0 : loadFits (call regs stk ctx hay) g.init (regs .rdi + (BitVec.ofNat 64 k + 8#64)) 1 = true := by
    rw [show BitVec.ofNat 64 k + 8#64 = w (k + 8) by simp [w, BitVec.ofNat_add]]
    exact fits_ctx hv (by decide) (by omega) _
  by_cases hz : env 81 = 0#64
  · right
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, hz, one_ne]
    exact ⟨trivial, hf.upd (k := 83) rfl _, h34, hok⟩
  · left
    have hz' : (env 81 == 0#64) = false := by simp [hz]
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, hz', hf.s0, hf.s1, hf.s8, h34, h82, zero_ne]
    refine ⟨trivial, ?_, ?_, trivial, ?_⟩
    · exact ((((((((hf.upd (k := 83) rfl _).upd (k := 84) rfl _).upd (k := 85) rfl _).upd (k := 86) rfl
        _).upd (k := 87) rfl _).upd (k := 88) rfl _).upd (k := 81) rfl _).upd (k := 82) rfl _)
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.load, hok, h1, h0, LoadWidth.byteWidth]
      rfl

theorem loop4_run (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    {N P : Nat} (hN : N ≤ 64) (hP : P + N ≤ hay.size) {env : SEnv} {mw : World} {g : Gh}
    (hf : Fix regs N env) (h34 : env 34 = w P) (hok : g.ok = true) :
    Fix regs N (loopRes (call regs stk ctx hay) 16 82 loop4 env mw g).1 ∧
      (loopRes (call regs stk ctx hay) 16 82 loop4 env mw g).1 34 = w P ∧
      (loopRes (call regs stk ctx hay) 16 82 loop4 env mw g).2.2.ok = true :=
  loop_brk (fun k e _ g0 => Fix regs N e ∧ e 82 = BitVec.ofNat 64 k ∧ e 34 = w P ∧ g0.ok = true)
    (fun e _ g0 => Fix regs N e ∧ e 34 = w P ∧ g0.ok = true)
    (by rw [hf.s16]; exact w_toNat _ (by omega))
    (fun _ _ _ _ hk ⟨f, h82, h34, ok⟩ => loop4_step hv hctx hN hk hP f h82 h34 ok)
    (fun _ _ _ ⟨f, _, h34, ok⟩ => ⟨f, h34, ok⟩)
    ⟨hf.upd (k := 82) rfl _, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34], hok⟩

/-! ### Loop 2: the candidate compare at `Q` -/

theorem loop2_step (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    {N P Q j : Nat} (hN : N ≤ 64) (hj : j < N - 2) (hQ : Q + N ≤ hay.size + 1) {env : SEnv}
    {mw : World} {g : Gh} (hf : Fix regs N env) (h67 : env 67 = BitVec.ofNat 64 j)
    (h65 : env 65 = w Q) (h34 : env 34 = w P) (hok : g.ok = true) :
    let r := stepG (evalG (call regs stk ctx hay) loop2) 67 (BitVec.ofNat 64 j) env mw g
    (r.2.2.1 = .cont ∧ Fix regs N r.1 ∧ r.1 67 = BitVec.ofNat 64 (j+1) ∧ r.1 65 = w Q ∧
      r.1 34 = w P ∧ r.2.2.2.ok = true) ∨
    (r.2.2.1 = .brk ∧ Fix regs N r.1 ∧ r.1 65 = w Q ∧ r.1 34 = w P ∧ r.2.2.2.ok = true) := by
  intro r
  have hr : r = stepG (fun e m g0 => evalListG (call regs stk ctx hay) [loop2] e m g0) 67
      (BitVec.ofNat 64 j) env mw g := by
    simp only [r, evalListG_single]
  rw [hr]
  unfold loop2
  run_src
  have h1 : loadFits (call regs stk ctx hay) g.init
      (regs .rsi + (w Q + (BitVec.ofNat 64 j + 1#64))) 1 = true := by
    rw [show w Q + (BitVec.ofNat 64 j + 1#64) = w (Q + (j + 1)) by simp [w, BitVec.ofNat_add]]
    exact fits_hay hv (by decide) (by omega) _
  have h0 : loadFits (call regs stk ctx hay) g.init
      (regs .rdi + (BitVec.ofNat 64 j + 1#64 + 8#64)) 1 = true := by
    rw [show BitVec.ofNat 64 j + 1#64 + 8#64 = w (j + 1 + 8) by simp [w, BitVec.ofNat_add]]
    exact fits_ctx hv (by decide) (by omega) _
  by_cases hz : env 66 = 0#64
  · right
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, hz, one_ne]
    exact ⟨trivial, hf.upd (k := 68) rfl _, h65, h34, hok⟩
  · left
    have hz' : (env 66 == 0#64) = false := by simp [hz]
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, hz', hf.s0, hf.s1, hf.s5, hf.s8, h34, h65, h67, zero_ne]
    refine ⟨trivial, ?_, ?_, trivial, trivial, ?_⟩
    · exact ((((((((hf.upd (k := 68) rfl _).upd (k := 69) rfl _).upd (k := 70) rfl _).upd (k := 71) rfl
        _).upd (k := 72) rfl _).upd (k := 73) rfl _).upd (k := 74) rfl _).upd (k := 66) rfl _).upd
        (k := 67) rfl _
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.load, hok, h1, h0, LoadWidth.byteWidth]
      rfl

theorem loop2_run (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    {N P Q : Nat} (hN : N ≤ 64) (hQ : Q + N ≤ hay.size + 1) {env : SEnv} {mw : World} {g : Gh}
    (hf : Fix regs N env) (h65 : env 65 = w Q) (h34 : env 34 = w P) (hok : g.ok = true) :
    Fix regs N (loopRes (call regs stk ctx hay) 31 67 loop2 env mw g).1 ∧
      (loopRes (call regs stk ctx hay) 31 67 loop2 env mw g).1 65 = w Q ∧
      (loopRes (call regs stk ctx hay) 31 67 loop2 env mw g).1 34 = w P ∧
      (loopRes (call regs stk ctx hay) 31 67 loop2 env mw g).2.2.ok = true :=
  loop_brk (fun k e _ g0 => Fix regs N e ∧ e 67 = BitVec.ofNat 64 k ∧ e 65 = w Q ∧ e 34 = w P ∧
      g0.ok = true)
    (fun e _ g0 => Fix regs N e ∧ e 65 = w Q ∧ e 34 = w P ∧ g0.ok = true)
    (by rw [hf.s31]; exact w_toNat _ (by omega))
    (fun _ _ _ _ hk ⟨f, h67, h65, h34, ok⟩ => loop2_step hv hctx hN hk hQ f h67 h65 h34 ok)
    (fun _ _ _ ⟨f, _, h65, h34, ok⟩ => ⟨f, h65, h34, ok⟩)
    ⟨hf.upd (k := 67) rfl _, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h65],
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34], hok⟩

/-! ### Loop 1: the eight candidate positions of a word -/

theorem loop1_body (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    {N P k : Nat} (hN : N ≤ 64) (hk : k < 8) (hP : P + N + 7 ≤ hay.size) {env : SEnv}
    {mw : World} {g : Gh} (hf : Fix regs N env) (h58 : env 58 = BitVec.ofNat 64 k)
    (h34 : env 34 = w P) (hok : g.ok = true) :
    Ends (fun e g0 => Fix regs N e ∧ e 34 = w P ∧ g0.ok = true)
      (evalG (call regs stk ctx hay) loop1 env mw g) := by
  rw [← evalListG_single]
  unfold loop1 branch3
  run_src
  apply ends_ite
  · intro _
    exact ⟨by fix_upd hf, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34],
      hok⟩
  · intro _
    apply ends_ite
    · intro _
      refine el_loop_out (fun e _ g0 => Fix regs N e ∧ e 65 = w (P + k) ∧ e 34 = w P ∧ g0.ok = true)
        (loop2_run hv hctx hN (P := P) (Q := P + k) (by omega) (by fix_upd hf) ?_ ?_ hok) _ ?_
      · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34, h58, w,
          BitVec.ofNat_add, evalScalarBinOp]
      · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34]
      · intro e m g0 ⟨f, _, h34', ok⟩
        run_src
        apply ends_ite
        · intro _
          exact ⟨by fix_upd f, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            h34'], ok⟩
        · intro _
          exact ⟨by fix_upd f, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            h34'], ok⟩
    · intro _
      exact ⟨by fix_upd hf, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        h34], hok⟩

theorem loop1_run (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    {N P : Nat} (hN : N ≤ 64) (hP : P + N + 7 ≤ hay.size) {env : SEnv} {mw : World} {g : Gh}
    (hf : Fix regs N env) (h34 : env 34 = w P) (hok : g.ok = true) :
    Fix regs N (loopRes (call regs stk ctx hay) 8 58 loop1 env mw g).1 ∧
      (loopRes (call regs stk ctx hay) 8 58 loop1 env mw g).1 34 = w P ∧
      (loopRes (call regs stk ctx hay) 8 58 loop1 env mw g).2.2.ok = true :=
  loop_brk (fun k e _ g0 => Fix regs N e ∧ e 58 = BitVec.ofNat 64 k ∧ e 34 = w P ∧ g0.ok = true)
    (fun e _ g0 => Fix regs N e ∧ e 34 = w P ∧ g0.ok = true) (N := 8)
    (by rw [hf.s8]; rfl)
    (fun k e m g0 hk ⟨f, h58, h34, ok⟩ => by
      rcases step_of_body (ev := evalG (call regs stk ctx hay) loop1) (it := 58) (i := BitVec.ofNat 64 k)
          (env := e) (mw := m) (g := g0) (fun e g0 => Fix regs N e ∧ e 34 = w P ∧ g0.ok = true)
          (fun e g0 v ⟨f, h, o⟩ => ⟨f.upd rfl v, by
            simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h], o⟩)
          (loop1_body hv hctx hN hk hP f h58 h34 ok) with ⟨hc, ⟨f', h', o'⟩, hi⟩ | ⟨hb, q⟩
      · exact Or.inl ⟨hc, f', by rw [hi, BitVec.ofNat_add], h', o'⟩
      · exact Or.inr ⟨hb, q⟩)
    (fun _ _ _ ⟨f, _, h34, ok⟩ => ⟨f, h34, ok⟩)
    ⟨hf.upd (k := 58) rfl _, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34], hok⟩

/-! ### Loop 0: eight haystack positions per word -/

theorem loop0_body (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536) {N : Nat} (hN : N ≤ 64) (hN1 : 1 ≤ N)
    {P : Nat} (hP : P ≤ hay.size) {env : SEnv} {mw : World} {g : Gh} (hf : Fix regs N env)
    (h34 : env 34 = w P) (hok : g.ok = true) :
    Ends (fun e g0 => Fix regs N e ∧ (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
      (evalG (call regs stk ctx hay) loop0 env mw g) := by
  rw [← evalListG_single]
  unfold loop0 branch2
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, evalScalarBinOp,
    hf.s1, hf.s3, hf.s4, hf.s7, hf.s8, hf.s16, hf.s27, h34, hrcx, flag_or, flag_ne]
  apply ends_ite
  · intro _
    exact ⟨by fix_upd hf, ⟨P, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34],
      hP⟩, hok⟩
  · intro hnb
    have hlt : P + N + 7 ≤ hay.size := by
      have h1 : BitVec.ult (w hay.size) (w P + w N + 7#64) = false := by
        simp only [Bool.or_eq_false_iff] at hnb
        exact hnb.1
      rw [show w P + w N + 7#64 = w (P + N + 7) by simp [w, BitVec.ofNat_add], ult_w (by omega)
        (by omega)] at h1
      simpa using h1
    have hf1 : loadFits (call regs stk ctx hay) g.init (regs .rsi + w P) 8 = true :=
      fits_hay hv (by decide) (by omega) _
    have hf2 : loadFits (call regs stk ctx hay) g.init (regs .rsi + (w P + w (N - 1))) 8 = true := by
      rw [show w P + w (N - 1) = w (P + (N - 1)) by simp [w, BitVec.ofNat_add]]
      exact fits_hay hv (by decide) (by omega) _
    have hok2 : ((g.load (call regs stk ctx hay) .ram (regs .rsi + w P) 8).load (call regs stk ctx hay) .ram
        (regs .rsi + (w P + w (N - 1))) 8).ok = true := by
      simp only [Gh.load, hok, hf1, hf2]
      rfl
    have h8 : w P + 8#64 = w (P + 8) := by simp [w, BitVec.ofNat_add]
    apply ends_ite
    · intro _
      refine el_loop_out (fun e _ g0 => Fix regs N e ∧ e 34 = w P ∧ g0.ok = true)
        (loop1_run hv hctx hN hlt (by fix_upd hf) ?_ hok2) _ ?_
      · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34]
      · intro e m g0 ⟨f, h34', ok⟩
        run_src
        exact ⟨by fix_upd f, ⟨P + 8, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte,
          evalScalarBinOp, h34', f.s8, h8], by omega⟩, ok⟩
    · intro _
      exact ⟨by fix_upd hf, ⟨P + 8, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte, h8], by omega⟩,
        hok2⟩

theorem loop0_run (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536) {N : Nat} (hN : N ≤ 64) (hN1 : 1 ≤ N)
    {env : SEnv} {mw : World} {g : Gh} (hf : Fix regs N env)
    (hp : ∃ P, env 34 = w P ∧ P ≤ hay.size) (hok : g.ok = true) :
    Fix regs N (loopRes (call regs stk ctx hay) 32 35 loop0 env mw g).1 ∧
      (∃ P, (loopRes (call regs stk ctx hay) 32 35 loop0 env mw g).1 34 = w P ∧ P ≤ hay.size) ∧
      (loopRes (call regs stk ctx hay) 32 35 loop0 env mw g).2.2.ok = true :=
  loop_brk (fun k e _ g0 => Fix regs N e ∧ e 35 = BitVec.ofNat 64 k ∧
      (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
    (fun e _ g0 => Fix regs N e ∧ (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
    (N := (env 32).toNat) rfl
    (fun k e m g0 _ ⟨f, _, ⟨P, h34, hP⟩, ok⟩ => by
      rcases step_of_body (ev := evalG (call regs stk ctx hay) loop0) (it := 35) (i := BitVec.ofNat 64 k)
          (env := e) (mw := m) (g := g0)
          (fun e g0 => Fix regs N e ∧ (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
          (fun e g0 v ⟨f, ⟨P, h, hP⟩, o⟩ => ⟨f.upd rfl v, ⟨P, by
            simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h], hP⟩, o⟩)
          (loop0_body hv hctx hrcx hL hN hN1 hP f h34 ok) with ⟨hc, q, hi⟩ | ⟨hb, q⟩
      · exact Or.inl ⟨hc, q.1, by rw [hi, BitVec.ofNat_add], q.2⟩
      · exact Or.inr ⟨hb, q⟩)
    (fun _ _ _ ⟨f, _, hp, ok⟩ => ⟨f, hp, ok⟩)
    ⟨hf.upd (k := 35) rfl _, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      by obtain ⟨P, h, hP⟩ := hp
         exact ⟨P, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h], hP⟩, hok⟩

/-! ### Loop 3: the tail, one position at a time -/

theorem loop3_body (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536) {N : Nat} (hN : N ≤ 64) (hN1 : 1 ≤ N)
    {P : Nat} (hP : P ≤ hay.size) {env : SEnv} {mw : World} {g : Gh} (hf : Fix regs N env)
    (h34 : env 34 = w P) (hok : g.ok = true) :
    Ends (fun e g0 => Fix regs N e ∧ (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
      (evalG (call regs stk ctx hay) loop3 env mw g) := by
  rw [← evalListG_single]
  unfold loop3
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, evalScalarBinOp,
    hf.s3, hf.s4, hf.s16, h34, hrcx, flag_or, flag_ne]
  apply ends_ite
  · intro _
    exact ⟨by fix_upd hf, ⟨P, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34],
      hP⟩, hok⟩
  · intro hnb
    have hlt : P + N ≤ hay.size := by
      have h1 : BitVec.ult (w hay.size) (w P + w N) = false := by
        simp only [Bool.or_eq_false_iff] at hnb
        exact hnb.1
      rw [show w P + w N = w (P + N) by simp [w, BitVec.ofNat_add], ult_w (by omega) (by omega)] at h1
      simpa using h1
    refine el_loop_out (fun e _ g0 => Fix regs N e ∧ e 34 = w P ∧ g0.ok = true)
      (loop4_run hv hctx hN hlt (by fix_upd hf) ?_ hok) _ ?_
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34]
    · intro e m g0 ⟨f, h34', ok⟩
      run_src
      apply ends_ite
      · intro _
        exact ⟨by fix_upd f, ⟨P, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          h34'], hP⟩, ok⟩
      · intro _
        exact ⟨by fix_upd f, ⟨P + 1, by simp only [upd_apply, beq_self_eq_true, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, evalScalarBinOp, h34', f.s5, w, BitVec.ofNat_add], by omega⟩, ok⟩

theorem loop3_run (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536) {N : Nat} (hN : N ≤ 64) (hN1 : 1 ≤ N)
    {env : SEnv} {mw : World} {g : Gh} (hf : Fix regs N env)
    (hp : ∃ P, env 34 = w P ∧ P ≤ hay.size) (hok : g.ok = true) :
    (loopRes (call regs stk ctx hay) 9 76 loop3 env mw g).2.2.ok = true :=
  (loop_brk (fun k e _ g0 => Fix regs N e ∧ e 76 = BitVec.ofNat 64 k ∧
      (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
    (fun e _ g0 => Fix regs N e ∧ (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
    (N := (env 9).toNat) rfl
    (fun k e m g0 _ ⟨f, _, ⟨P, h34, hP⟩, ok⟩ => by
      rcases step_of_body (ev := evalG (call regs stk ctx hay) loop3) (it := 76) (i := BitVec.ofNat 64 k)
          (env := e) (mw := m) (g := g0)
          (fun e g0 => Fix regs N e ∧ (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
          (fun e g0 v ⟨f, ⟨P, h, hP⟩, o⟩ => ⟨f.upd rfl v, ⟨P, by
            simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h], hP⟩, o⟩)
          (loop3_body hv hctx hrcx hL hN hN1 hP f h34 ok) with ⟨hc, q, hi⟩ | ⟨hb, q⟩
      · exact Or.inl ⟨hc, q.1, by rw [hi, BitVec.ofNat_add], q.2⟩
      · exact Or.inr ⟨hb, q⟩)
    (fun _ _ _ ⟨f, _, hp, ok⟩ => ⟨f, hp, ok⟩)
    ⟨hf.upd (k := 76) rfl _, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      by obtain ⟨P, h, hP⟩ := hp
         exact ⟨P, by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h], hP⟩,
      hok⟩).2.2

/-! ### The program -/

theorem safe (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    (evalG (call regs stk ctx hay) source.body
      (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
      ⟨memOf (call regs stk ctx hay)⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true := by
  have hrcx' : regs .rcx = w hay.size := by
    apply BitVec.eq_of_toNat_eq
    rw [hrcx, w_toNat _ (by have := (regs .rcx).isLt; omega)]
  show Ends (fun _ g0 => g0.ok = true) _
  rw [← evalListG_single]
  unfold source branch0 branch1
  dsimp only
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, evalScalarBinOp,
    X86_64CallLinkSem.initSlotEnv, hrcx', flag_and, flag_ne]
  have hz : (0#64 : W) = w 0 := rfl
  have h8 : (8#64 : W) = w 8 := rfl
  have hf0 : loadFits (call regs stk ctx hay) (fun _ => false) (regs .rdi + 0#64) 8 = true := by
    rw [hz]; exact fits_ctx hv (by decide) (by omega) _
  generalize readLoadWidth (memOf (call regs stk ctx hay)) (regs .rdi + 0#64) LoadWidth.u64 = nl
  apply ends_ite
  · intro _
    apply ends_ite
    · intro hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
      have hlen : hay.size < 2^64 := by have := (regs .rcx).isLt; omega
      simp only [BitVec.ule, w_toNat _ hlen, decide_eq_true_eq] at hc1 hc2 hc3
      have hL : hay.size ≤ 65536 := by simpa using hc1
      have hN1 : 1 ≤ nl.toNat := by simpa using hc2
      have hN : nl.toNat ≤ 64 := by simpa using hc3
      have hnl : nl = w nl.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [w_toNat _ nl.isLt]
      have hf8 : loadFits (call regs stk ctx hay) (fun _ => false) (regs .rdi + 8#64) 1 = true := by
        rw [h8]; exact fits_ctx hv (by decide) (by omega) _
      have hf7 : loadFits (call regs stk ctx hay) (fun _ => false) (regs .rdi + (nl + 7#64)) 1 = true := by
        rw [show nl + 7#64 = w (nl.toNat + 7) by rw [hnl]; simp [w, BitVec.ofNat_add]]
        exact fits_ctx hv (by decide) (by omega) _
      refine el_loop_out (fun e _ g0 => Fix regs nl.toNat e ∧ (∃ P, e 34 = w P ∧ P ≤ hay.size) ∧ g0.ok = true)
        (loop0_run hv hctx hrcx' hL hN hN1 ?_ ?_ ?_) _ ?_
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
            X86_64CallLinkSem.initSlotEnv]
        · exact hrcx'.symm
        · exact hnl
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, w_toNat _ (show nl.toNat - 1 < 2^64 by omega),
            show (1#64 : W).toNat = 1 from rfl]
          omega
        · by_cases h2 : 2 ≤ nl.toNat
          · have hu : (2#64 : W).ule nl = true := by
              simp only [BitVec.ule, show (2#64 : W).toNat = 2 from rfl, decide_eq_true_eq]; exact h2
            rw [hu]
            simp only [↓reduceIte, BitVec.mul_one]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, w_toNat _ (show nl.toNat - 2 < 2^64 by omega),
              show (2#64 : W).toNat = 2 from rfl]
            omega
          · have hu : (2#64 : W).ule nl = false := by
              simp only [BitVec.ule, show (2#64 : W).toNat = 2 from rfl, decide_eq_false_iff_not]; exact h2
            rw [hu, show nl.toNat - 2 = 0 by omega]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.mul_zero]
      · exact ⟨0, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte], by omega⟩
      · simp only [Gh.load, LoadWidth.byteWidth, hf0, hf8, hf7]
        rfl
      · intro e m g0 ⟨f, hp, ok⟩
        refine el_loop_out (fun _ _ g0 => g0.ok = true) (loop3_run hv hctx hrcx' hL hN hN1 f hp ok) _ ?_
        intro e m g0 ok
        run_src
        exact ok
    · intro _
      show (Gh.load (call regs stk ctx hay) ⟨fun _ => false, true⟩ .ram (regs .rdi + 0#64) 8).ok = true
      simp only [Gh.load, hf0]
      rfl
  · intro _
    rfl

end

end NobleSearch.LiteralFind
