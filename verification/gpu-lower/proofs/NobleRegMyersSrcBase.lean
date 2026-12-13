import NobleNativeRefineWalk
import NobleMyersModel
import NobleRegMyersSource

/-!
Tools for the source-level proof of `kernels/search/levenshtein.nssa`
(`NobleRegMyersSource.source`): statement lists run one statement at a time,
a loop rule, and scratch as the source sees it (`view`), on which the
buffer-level Myers lemmas of `NobleMyersModel` apply.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Refine
open NobleByteLev.Myers
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)
open NobleMemSem (readU64 writeU64)

/-! ### Statement lists, one statement at a time -/

section
variable {a : Call} {sp : Nat} {rest : List SWBreakStmt} {env : SEnv} {w : World} {g : Gh}

theorem el_nop : evalListG a sp (.nop :: rest) env w g = evalListG a sp rest env w g := rfl

theorem el_set (d : Nat) (v : W) :
    evalListG a sp (.setConst d v :: rest) env w g =
      evalListG a sp rest (X86_64CallLinkSem.updateSlot env d v) w g := rfl

theorem el_copy (d s : Nat) :
    evalListG a sp (.copy d s :: rest) env w g =
      evalListG a sp rest (X86_64CallLinkSem.updateSlot env d (env s)) w g := rfl

theorem el_bin (op : X86_64CallLinkSem.ScalarBinOp) (d x y : Nat) :
    evalListG a sp (.binOp op d x y :: rest) env w g =
      evalListG a sp rest (X86_64CallLinkSem.updateSlot env d (evalScalarBinOp op (env x) (env y))) w g :=
  rfl

theorem el_load (rc : MemRegionClass) (lw : LoadWidth) (d b i : Nat) :
    evalListG a sp (.load rc lw d b i :: rest) env w g =
      evalListG a sp rest (X86_64CallLinkSem.updateSlot env d (readLoadWidth w.mem (env b + env i) lw)) w
        (g.load a sp rc (env b + env i) lw.byteWidth) := rfl

theorem el_store (rc : MemRegionClass) (sw : StoreWidth) (b i v : Nat) :
    evalListG a sp (.store rc sw b i v :: rest) env w g =
      evalListG a sp rest env {mem := writeStoreWidth w.mem (env b + env i) sw (env v)}
        (g.store a sp rc (env b + env i) sw.byteWidth) := rfl

theorem el_if (c : Nat) (t e : SWBreakStmt) :
    evalListG a sp (.ifNz c t e :: rest) env w g =
      if env c != 0#64 then evalListG a sp (t :: rest) env w g else evalListG a sp (e :: rest) env w g := by
  by_cases h : (env c != 0#64) = true
  · simp only [h, ↓reduceIte]
    exact evalListG_congr rest (by simp only [evalG, h, ↓reduceIte])
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact evalListG_congr rest (by simp only [evalG, h, Bool.false_eq_true, ↓reduceIte])

theorem el_brk (c : Nat) :
    evalListG a sp (.breakIf c :: rest) env w g =
      if env c != 0#64 then (env, w, .brk, g) else evalListG a sp rest env w g := by
  by_cases h : (env c != 0#64) = true
  · simp only [h, ↓reduceIte]
    exact evalListG_cons_brk (by simp only [evalG, h, ↓reduceIte])
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact evalListG_cons_cont (by simp only [evalG, h, Bool.false_eq_true, ↓reduceIte])

/-- The result of a loop from its first iteration. -/
abbrev loopRes (a : Call) (sp : Nat) (cnt it : Nat) (body : SWBreakStmt) (env : SEnv) (w : World) (g : Gh) :
    SEnv × World × Gh :=
  iterG (stepG (evalG a sp body) it) 0 (env cnt).toNat (X86_64CallLinkSem.updateSlot env it 0#64) w g

theorem el_loop (cnt it : Nat) (body : SWBreakStmt) :
    evalListG a sp (.forLoop cnt it body :: rest) env w g =
      evalListG a sp rest (loopRes a sp cnt it body env w g).1 (loopRes a sp cnt it body env w g).2.1
        (loopRes a sp cnt it body env w g).2.2 := rfl

theorem el_nil : evalListG a sp [] env w g = (env, w, .cont, g) := rfl

end

/-- A statement as the list of its `pair` leaves. -/
def flatS : SWBreakStmt → List SWBreakStmt
  | .pair x y => flatS x ++ flatS y
  | .nop => [.nop]
  | .setConst d v => [.setConst d v]
  | .copy d s => [.copy d s]
  | .binOp op d x y => [.binOp op d x y]
  | .load rc lw d b i => [.load rc lw d b i]
  | .loadBE rc lw d b i => [.loadBE rc lw d b i]
  | .store rc sw b i v => [.store rc sw b i v]
  | .storeBE rc sw b i v => [.storeBE rc sw b i v]
  | .call d c h args => [.call d c h args]
  | .callSW d c h args => [.callSW d c h args]
  | .ifNz c t e => [.ifNz c t e]
  | .forLoop c i b => [.forLoop c i b]
  | .breakIf c => [.breakIf c]

theorem evalListG_append_congr {a : Call} {sp : Nat} {r1 r2 : List SWBreakStmt}
    (h : ∀ env w g, evalListG a sp r1 env w g = evalListG a sp r2 env w g) :
    ∀ (l : List SWBreakStmt) env w g, evalListG a sp (l ++ r1) env w g = evalListG a sp (l ++ r2) env w g
  | [], env, w, g => h env w g
  | s :: l, env, w, g => by
    simp only [List.cons_append, evalListG]
    split
    · rfl
    · exact evalListG_append_congr h l _ _ _

theorem evalListG_flat {a : Call} {sp : Nat} : ∀ (s : SWBreakStmt) (rest : List SWBreakStmt) env w g,
    evalListG a sp (s :: rest) env w g = evalListG a sp (flatS s ++ rest) env w g
  | .pair x y, rest, env, w, g => by
    rw [evalListG_pair, evalListG_flat x (y :: rest), flatS, List.append_assoc]
    exact evalListG_append_congr (fun e w' g' => evalListG_flat y rest e w' g') _ _ _ _
  | .nop, _, _, _, _ | .setConst _ _, _, _, _, _ | .copy _ _, _, _, _, _ | .binOp _ _ _ _, _, _, _, _
  | .load _ _ _ _ _, _, _, _, _ | .loadBE _ _ _ _ _, _, _, _, _ | .store _ _ _ _ _, _, _, _, _
  | .storeBE _ _ _ _ _, _, _, _, _ | .call _ _ _ _, _, _, _, _ | .callSW _ _ _ _, _, _, _, _
  | .ifNz _ _ _, _, _, _, _ | .forLoop _ _ _, _, _, _, _ | .breakIf _, _, _, _, _ => rfl

/-- A `pair` at the head of a statement list becomes its leaves in order. Flattening the
whole tree in one rewrite keeps the proof shallow: `nanoda_bin` overflows its stack on proofs
that unfold nested pairs one level per rewrite between definitional steps. -/
theorem el_pair {a : Call} {sp : Nat} (x y : SWBreakStmt) (rest : List SWBreakStmt) {env : SEnv} {w : World}
    {g : Gh} :
    evalListG a sp (.pair x y :: rest) env w g = evalListG a sp (flatS x ++ flatS y ++ rest) env w g := by
  rw [evalListG_flat, flatS]

/-! ### Loops -/

/-- A loop whose body never breaks: an invariant over the iteration count. -/
theorem iter_inv {step : BitVec 64 → SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {N : Nat}
    (Inv : Nat → SEnv → World → Gh → Prop)
    (hstep : ∀ k env w g, k < N → Inv k env w g →
      (step (BitVec.ofNat 64 k) env w g).2.2.1 = .cont ∧
        Inv (k+1) (step (BitVec.ofNat 64 k) env w g).1 (step (BitVec.ofNat 64 k) env w g).2.1
          (step (BitVec.ofNat 64 k) env w g).2.2.2) :
    ∀ (r k : Nat) (env : SEnv) (w : World) (g : Gh), N - k = r → k ≤ N → Inv k env w g →
      Inv N (iterG step k r env w g).1 (iterG step k r env w g).2.1 (iterG step k r env w g).2.2
  | 0, k, env, w, g, hr, hk, h => by
    have : k = N := by omega
    subst this
    exact h
  | r+1, k, env, w, g, hr, hk, h => by
    obtain ⟨hc, h1⟩ := hstep k env w g (by omega) h
    simp only [iterG]
    rcases hs : step (BitVec.ofNat 64 k) env w g with ⟨e1, w1, c1, g1⟩
    rw [hs] at hc h1
    simp only at hc
    subst hc
    exact iter_inv Inv hstep r (k+1) e1 w1 g1 (by omega) (by omega) h1

/-- A loop whose body may break: an invariant, and what holds after a break. -/
theorem iter_brk {step : BitVec 64 → SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {N : Nat}
    (Inv : Nat → SEnv → World → Gh → Prop) (Out : SEnv → World → Gh → Prop)
    (hstep : ∀ k env w g, k < N → Inv k env w g →
      ((step (BitVec.ofNat 64 k) env w g).2.2.1 = .cont ∧
        Inv (k+1) (step (BitVec.ofNat 64 k) env w g).1 (step (BitVec.ofNat 64 k) env w g).2.1
          (step (BitVec.ofNat 64 k) env w g).2.2.2) ∨
      ((step (BitVec.ofNat 64 k) env w g).2.2.1 = .brk ∧
        Out (step (BitVec.ofNat 64 k) env w g).1 (step (BitVec.ofNat 64 k) env w g).2.1
          (step (BitVec.ofNat 64 k) env w g).2.2.2))
    (hdone : ∀ env w g, Inv N env w g → Out env w g) :
    ∀ (r k : Nat) (env : SEnv) (w : World) (g : Gh), N - k = r → k ≤ N → Inv k env w g →
      Out (iterG step k r env w g).1 (iterG step k r env w g).2.1 (iterG step k r env w g).2.2
  | 0, k, env, w, g, hr, hk, h => by
    have : k = N := by omega
    subst this
    exact hdone env w g h
  | r+1, k, env, w, g, hr, hk, h => by
    simp only [iterG]
    rcases hs : step (BitVec.ofNat 64 k) env w g with ⟨e1, w1, c1, g1⟩
    have hst := hstep k env w g (by omega) h
    rw [hs] at hst
    simp only at hst
    cases c1 with
    | brk =>
      rcases hst with ⟨hc, _⟩ | ⟨_, ho⟩
      · cases hc
      · exact ho
    | cont =>
      rcases hst with ⟨_, h1⟩ | ⟨hc, _⟩
      · exact iter_brk Inv Out hstep hdone r (k+1) e1 w1 g1 (by omega) (by omega) h1
      · cases hc

/-! ### Scratch as the source sees it -/

/-- The source's scratch bytes that have been written, `none` elsewhere. -/
def view (a : Call) (n : Nat) (mem : SMem) (init : Nat → Bool) : Buf :=
  Array.ofFn (n := n) fun i => if init i.1 then some (mem (a.base + w i.1)) else none

theorem view_size (a : Call) (n : Nat) (mem : SMem) (init : Nat → Bool) :
    (view a n mem init).size = n := Array.size_ofFn

theorem view_get (a : Call) (n : Nat) (mem : SMem) (init : Nat → Bool) (i : Nat) :
    (view a n mem init)[i]? =
      if i < n then some (if init i then some (mem (a.base + w i)) else none) else none := by
  unfold view
  rw [Array.getElem?_ofFn]
  split <;> rfl

theorem loadBytes_bytes : ∀ (n : Nat) (buf : Buf) (i : Nat) (v : W), loadBytes buf i n = some v →
    ∀ k, k < n → ∃ b, buf[i+k]? = some (some b)
  | 0, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n+1, buf, i, v, h, k, hk => by
    simp only [loadBytes] at h
    cases hb : buf[i+n]?.join with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      cases hp : loadBytes buf i n with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
        · exact loadBytes_bytes n buf i p hp k lt
        · cases hg : buf[i+k]? with
          | none => rw [hg] at hb; cases hb
          | some o =>
            rw [hg] at hb
            cases o with
            | none => cases hb
            | some c => exact ⟨c, rfl⟩

/-- An eight-byte source read of written scratch. -/
theorem view_load {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {init : Nat → Bool}
    {off : Nat} {v : W} (h : loadBytes (view a (L.space a.m) mem init) off 8 = some v) :
    readU64 mem (a.base + w off) = v ∧ loadFits a (L.space a.m) init (a.base + w off) 8 = true := by
  have hc := valid_ctx hv
  have hb := loadBytes_bytes 8 _ off v h
  have hin : ∀ k, k < 8 → off + k < L.space a.m ∧ init (off+k) = true := by
    intro k hk
    obtain ⟨b, hb'⟩ := hb k hk
    rw [view_get] at hb'
    split at hb'
    · rename_i hlt
      refine ⟨hlt, ?_⟩
      cases hi : init (off+k) with
      | false => rw [hi] at hb'; cases hb'
      | true => rfl
    · cases hb'
  have hoff : off + 8 ≤ L.space a.m := by have := (hin 7 (by decide)).1; omega
  have hget : ∀ k, k < 8 → (view a (L.space a.m) mem init)[off+k]? =
      some (some (mem (a.base + w off + w k))) := by
    intro k hk
    obtain ⟨hlt, hi⟩ := hin k hk
    rw [view_get]
    simp only [hlt, ↓reduceIte, hi]
    rw [add_w_add]
  have e := loadBytes_eight (f := fun k => mem (a.base + w off + w k)) hget
  rw [h] at e
  cases e
  refine ⟨?_, ?_⟩
  · rw [readU64_bytes]
  · have ha : (a.base + w off).toNat = a.ctx.toNat + 16 + off := base_addr hv (by omega)
    simp only [loadFits, ha, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true, List.mem_range]
    right
    refine ⟨⟨by omega, by omega⟩, fun k hk => ?_⟩
    rw [show a.ctx.toNat + 16 + off - (a.ctx.toNat + 16) + k = off + k by omega]
    exact (hin k hk).2

/-- An eight-byte source write of scratch, marking its bytes written. -/
theorem view_store {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {init : Nat → Bool}
    {off : Nat} (hoff : off + 8 ≤ L.space a.m) (v : W) :
    view a (L.space a.m) (writeStoreWidth mem (a.base + w off) .u64 v)
        (fun i => init i || ((a.base + w off).toNat - (a.ctx.toNat + 16) ≤ i &&
          i < (a.base + w off).toNat - (a.ctx.toNat + 16) + 8)) =
      writeBytes off v 8 (view a (L.space a.m) mem init) ∧
    storeFits a (L.space a.m) (a.base + w off) 8 = true := by
  have hc := valid_ctx hv
  have ha : (a.base + w off).toNat = a.ctx.toNat + 16 + off := base_addr hv (by omega)
  have hs : (a.base + w off).toNat - (a.ctx.toNat + 16) = off := by omega
  refine ⟨?_, ?_⟩
  · apply Array.ext_getElem?
    intro i
    rw [hs, view_get]
    by_cases hin : off ≤ i ∧ i < off + 8
    · have hk : i - off < 8 := by omega
      have he : i = off + (i - off) := by omega
      rw [he, writeBytes_get_written _ v 8 _ _ hk (by rw [view_size]; exact hoff), ← he]
      have hlt : i < L.space a.m := by omega
      simp only [hlt, ↓reduceIte, hin.1, hin.2, decide_true, Bool.and_self, Bool.or_true]
      have hai : a.base + w i = a.base + w off + w (i - off) := by
        rw [add_w_add, ← he]
      rw [hai, store_at (sw' := .u64) rfl mem _ v _ hk]
    · have hold : (writeBytes off v 8 (view a (L.space a.m) mem init))[i]? =
          (view a (L.space a.m) mem init)[i]? := by
        rcases Nat.lt_or_ge i off with h | h
        · exact writeBytes_get_of_lt _ v 8 _ i h
        · exact writeBytes_get_of_le _ v 8 _ i (by omega)
      rw [hold, view_get]
      have hf : (off ≤ i && i < off + 8) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hf, Bool.or_false]
      split
      · rename_i hlt
        rw [store_other (sw' := .u64) rfl mem _ v _ (ne_add_w (by omega)
          (by rw [base_addr hv hlt]; omega))]
      · rfl
  · simp only [storeFits, ha, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-! ### Slots fixed after the prefix -/

theorem upd_apply (env : SEnv) (k : Nat) (v : W) (j : Nat) :
    X86_64CallLinkSem.updateSlot env k v j = if j == k then v else env j := rfl

/-- The values the prefix leaves in the argument and constant slots, and the
pointers set before the pattern cases. -/
def fixed (a : Call) : Nat → W
  | 0 => a.ctx | 1 => a.io | 2 => w a.m | 3 => w a.n
  | 4 => 0#64 | 5 => 1#64 | 6 => 2#64 | 7 => 3#64 | 8 => 4#64 | 9 => 6#64 | 10 => 8#64
  | 11 => 11#64 | 12 => 16#64 | 13 => 24#64 | 14 => 63#64 | 15 => 48#64 | 16 => 64#64
  | 17 => 1073741823#64 | 18 => 0xffffffffffffffff#64
  | 26 => a.xptr | 27 => a.yptr | 28 => a.base
  | _ => 0#64

def consts : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def ptrs : List Nat := consts ++ [26, 27, 28]

/-- The slots in `ks` hold their fixed values. -/
def Fixed (a : Call) (ks : List Nat) (env : SEnv) : Prop := ∀ k ∈ ks, env k = fixed a k

theorem Fixed.upd {a : Call} {ks : List Nat} {env : SEnv} (h : Fixed a ks env) {k : Nat}
    (hk : ks.contains k = false) (v : W) : Fixed a ks (X86_64CallLinkSem.updateSlot env k v) := by
  intro j hj
  have hne : (j == k) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he; subst he
    simp at hk
    exact hk hj
  rw [upd_apply, hne]
  exact h j hj

theorem Fixed.get {a : Call} {ks : List Nat} {env : SEnv} (h : Fixed a ks env) {k : Nat}
    (hk : ks.contains k = true) : env k = fixed a k := h k (List.contains_iff_mem.mp hk)

/-! ### Header and input reads -/

theorem ld_hdr0 {L : Layout} {a : Call} {mem : SMem} (hm : CallMem a mem) (g : Gh) :
    readLoadWidth mem (a.ctx + 0#64) .u64 = w a.xo ∧
      (g.load a (L.space a.m) .ram (a.ctx + 0#64) (LoadWidth.byteWidth .u64)).ok = g.ok := by
  refine ⟨by rw [BitVec.add_zero]; exact hm.1, ?_⟩
  simp [Gh.load, loadFits]

theorem ld_hdr8 {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} (hm : CallMem a mem)
    (g : Gh) :
    readLoadWidth mem (a.ctx + 8#64) .u64 = w a.yo ∧
      (g.load a (L.space a.m) .ram (a.ctx + 8#64) (LoadWidth.byteWidth .u64)).ok = g.ok := by
  have hc := valid_ctx hv
  have h8 : (a.ctx + 8#64).toNat = a.ctx.toNat + 8 := toNat_add_w (k := 8) (by omega)
  refine ⟨hm.2.1, ?_⟩
  simp [Gh.load, loadFits, h8]

/-- A pattern or text byte. -/
theorem ld_byte {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} (hm : CallMem a mem)
    (g : Gh) {i : Nat} (hi : i < a.input.size) :
    readLoadWidth mem (a.io + w i) .u8 = byteW a.input[i] ∧
      (g.load a (L.space a.m) .ram (a.io + w i) (LoadWidth.byteWidth .u8)).ok = g.ok := by
  have hio := valid_io hv
  have hj : (a.io + w i).toNat = a.io.toNat + i := toNat_add_w (by omega)
  refine ⟨?_, ?_⟩
  · simp only [readLoadWidth, NobleMemSem.readU8Bv, hm.2.2 i hi, byteW, BitVec.zeroExtend]
  · have hf : loadFits a (L.space a.m) g.init (a.io + w i) 1 = true := by
      unfold loadFits
      simp only [hj]
      simp
      exact Or.inl (by omega)
    simp [Gh.load, hf]

theorem xptr_byte {L : Layout} {a : Call} (hv : valid L a = true) {i : Nat} {c : UInt8}
    (hc : a.x[i]? = some c) : a.xptr + w i = a.io + w (a.xo + i) ∧ a.xo + i < a.input.size ∧
      a.input[a.xo + i]? = some c := by
  obtain ⟨hi, hin⟩ := x_get hc
  have hm := valid_xmem hv
  exact ⟨by rw [Call.xptr, add_w_add], by omega, hin⟩

theorem yptr_byte {L : Layout} {a : Call} (hv : valid L a = true) {i : Nat} {c : UInt8}
    (hc : a.y[i]? = some c) : a.yptr + w i = a.io + w (a.yo + i) ∧ a.yo + i < a.input.size ∧
      a.input[a.yo + i]? = some c := by
  obtain ⟨hi, hin⟩ := y_get hc
  have hm := valid_ymem hv
  exact ⟨by rw [Call.yptr, add_w_add], by omega, hin⟩

/-! ### Scratch loads and stores as source steps -/

/-- A source load of an eight-byte scratch word that has been written. -/
theorem ld_step {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {g : Gh} {off : Nat}
    {v : W} (h : loadBytes (view a (L.space a.m) mem g.init) off 8 = some v) :
    readLoadWidth mem (a.base + w off) .u64 = v ∧
      (g.load a (L.space a.m) .ram (a.base + w off) (LoadWidth.byteWidth .u64)).ok = g.ok := by
  obtain ⟨h1, h2⟩ := view_load hv h
  refine ⟨h1, ?_⟩
  simp [Gh.load, h2]

/-- A source store of an eight-byte scratch word. -/
theorem st_step {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {g : Gh} {off : Nat}
    (hoff : off + 8 ≤ L.space a.m) (v : W) (hm : CallMem a mem) :
    view a (L.space a.m) (writeStoreWidth mem (a.base + w off) .u64 v)
        (g.store a (L.space a.m) .ram (a.base + w off) (StoreWidth.byteWidth .u64)).init =
      writeBytes off v 8 (view a (L.space a.m) mem g.init) ∧
    (g.store a (L.space a.m) .ram (a.base + w off) (StoreWidth.byteWidth .u64)).ok = g.ok ∧
    CallMem a (writeStoreWidth mem (a.base + w off) .u64 v) := by
  have hc := valid_ctx hv
  obtain ⟨h1, h2⟩ := view_store (init := g.init) hv (mem := mem) hoff v
  refine ⟨h1, by simp [Gh.store, h2], CallMem.frame hv hm fun q hq => ?_⟩
  have ha : (a.base + w off).toNat = a.ctx.toNat + 16 + off := base_addr hv (by omega)
  exact store_other (sw' := .u64) rfl mem _ v q (ne_add_w (by omega) (by rw [ha]; omega))

/-! ### Loops from their first iteration -/

theorem loop_inv {a : Call} {sp : Nat} {cnt it : Nat} {body : SWBreakStmt} {env : SEnv} {mw : World}
    {g : Gh} (Inv : Nat → SEnv → World → Gh → Prop) {N : Nat} (hN : (env cnt).toNat = N)
    (hstep : ∀ k e m g0, k < N → Inv k e m g0 →
      (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
        Inv (k+1) (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.2)
    (h0 : Inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) mw g) :
    Inv N (loopRes a sp cnt it body env mw g).1 (loopRes a sp cnt it body env mw g).2.1
      (loopRes a sp cnt it body env mw g).2.2 := by
  have := iter_inv (step := stepG (evalG a sp body) it) (N := N) Inv hstep (N - 0) 0 _ mw g rfl
    (Nat.zero_le _) h0
  unfold loopRes
  rw [hN]
  exact this

theorem loop_brk {a : Call} {sp : Nat} {cnt it : Nat} {body : SWBreakStmt} {env : SEnv} {mw : World}
    {g : Gh} (Inv : Nat → SEnv → World → Gh → Prop) (Out : SEnv → World → Gh → Prop) {N : Nat}
    (hN : (env cnt).toNat = N)
    (hstep : ∀ k e m g0, k < N → Inv k e m g0 →
      ((stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
        Inv (k+1) (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.2) ∨
      ((stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .brk ∧
        Out (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.2))
    (hdone : ∀ e m g0, Inv N e m g0 → Out e m g0)
    (h0 : Inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) mw g) :
    Out (loopRes a sp cnt it body env mw g).1 (loopRes a sp cnt it body env mw g).2.1
      (loopRes a sp cnt it body env mw g).2.2 := by
  have := iter_brk (step := stepG (evalG a sp body) it) (N := N) Inv Out hstep hdone (N - 0) 0 _ mw g
    rfl (Nat.zero_le _) h0
  unfold loopRes
  rw [hN]
  exact this

/-- One loop step after a body that runs to its end. -/
theorem stepG_cont {ev : SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {it : Nat} {i : W}
    {env : SEnv} {mw : World} {g : Gh} {e1 : SEnv} {w1 : World} {g1 : Gh}
    (h : ev env mw g = (e1, w1, .cont, g1)) :
    stepG ev it i env mw g = (X86_64CallLinkSem.updateSlot e1 it (i + 1#64), w1, .cont, g1) := by
  simp only [stepG, h]

/-- Slots a body never writes keep their values. -/
theorem keeps {a : Call} {sp : Nat} {body : SWBreakStmt} (ks : List Nat)
    (h : ks.all (fun k => NobleBoundedBreakSem.swBreakSlotNotWritten k body) = true) (env : SEnv)
    (mw : World) (g : Gh) : ∀ k ∈ ks, (evalG a sp body env mw g).1 k = env k := by
  intro k hk
  exact body_keeps (List.all_eq_true.mp h k hk) env mw g

/-- Slots a body never writes keep their values through a loop step. -/
theorem keeps_upd {a : Call} {sp : Nat} {body : SWBreakStmt} (ks : List Nat)
    (h : ks.all (fun k => NobleBoundedBreakSem.swBreakSlotNotWritten k body) = true) {it : Nat}
    (hit : it ∉ ks) (v : W) (env : SEnv) (mw : World) (g : Gh) :
    ∀ k ∈ ks, X86_64CallLinkSem.updateSlot (evalG a sp body env mw g).1 it v k = env k := by
  intro k hk
  have hne : (k == it) = false := beq_eq_false_iff_ne.mpr fun e => hit (e ▸ hk)
  rw [upd_apply, hne]
  exact keeps ks h env mw g k hk

theorem stepG_cont_eq {ev : SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {it : Nat} {i : W}
    {env : SEnv} {mw : World} {g : Gh} (h : (ev env mw g).2.2.1 = .cont) :
    stepG ev it i env mw g = (X86_64CallLinkSem.updateSlot (ev env mw g).1 it (i + 1#64), (ev env mw g).2.1,
      .cont, (ev env mw g).2.2.2) := by
  rcases he : ev env mw g with ⟨e1, w1, c1, g1⟩
  rw [he] at h
  simp only at h
  subst h
  simp only [stepG, he]

end NobleByteLev.Myers.Reg
