import NobleNttCheckpoints
import NobleTransformInputs

/-! Paths in the whole image, with a shared leakage trace. The coefficient-loop
cutpoints are predictions, not premises: replay checks all registers and flags,
stack, call count and memory, and proves each transition in the linked semantics. -/
namespace NobleProtocolExecution.Checkpoints
open NobleProtocolSuccess (sealWritable)
open NobleMemSem (Mem)
open NobleWholeProtocolCryptoByteProof
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

open X86_64RegAllocLinkedSem (RALinkedState raDefaultHavoc decodeLinkedAt)

-- Keep the trace shared across all contract label assignments.
def Path (v : Vector) (n : Nat) (s t : RALinkedState) : Prop :=
  ∃ tr, ∀ labels, ExecRALinkedCtLogged image (table labels) v.init.readable sealWritable
    raDefaultHavoc (childTrace sealWritable) n s t tr

private theorem append_run {v : Vector} {n m s t u tr obs labels}
    (a : ExecRALinkedCtLogged image (table labels) v.init.readable sealWritable
      raDefaultHavoc (childTrace sealWritable) n s t tr)
    (b : ExecRALinkedCtLogged image (table labels) v.init.readable sealWritable
      raDefaultHavoc (childTrace sealWritable) m t u obs) :
    ExecRALinkedCtLogged image (table labels) v.init.readable sealWritable
      raDefaultHavoc (childTrace sealWritable) (m+n) s u (tr ++ obs) := by
  induction a with
  | refl => exact b
  | step h _ ih => rw [List.append_assoc]; exact .step h (ih b)

theorem Path.join {v n m s t u} (a : Path v n s t) (b : Path v m t u) : Path v (m+n) s u := by
  obtain ⟨tr, p⟩ := a
  obtain ⟨obs, q⟩ := b
  exact ⟨_, fun labels => append_run (v := v) (p labels) (q labels)⟩

theorem gap {v : Vector} {n s} (ok : (nextN v n s _ rfl).isSome = true) :
    Path v n s (before v s n) := by
  unfold before
  cases h : nextN v n s _ rfl with
  | none => rw [h] at ok; contradiction
  | some t => exact nextN_sound h

def ends (v : Vector) (n : Nat) (s : RALinkedState) : Bool :=
  match nextN v n s _ rfl with
  | none => false
  | some t => t.halted && decide (v.result t)

theorem finish {v : Vector} {n m s} (p : Path v n (entry v) s)
    (layout : X86_64CallLinkSem.hasBytesAt image v.base v.code)
    (disjoint : apart v.init.rsp0 v.bound v.init.readable sealWritable = true)
    (ok : ends v m s = true) : Complete v (m+n) := by
  unfold ends at ok
  split at ok
  · contradiction
  · rename_i t he
    obtain ⟨tr, run⟩ := p.join (t := s) (u := t) (m := m) (nextN_sound he)
    obtain ⟨halt, pass⟩ := (Bool.and_eq_true _ _).mp ok
    exact ⟨tr, layout, apart_sound disjoint, m+n, t, Nat.le_refl _, halt, of_decide_eq_true pass,
      fun labels => ⟨run labels, execRALinkedCtLogged_sound_execRALinked (run labels)⟩⟩

open NobleMemSem (readU8Bv writeU16 writeU32 writeU8Bv inAnyRangeSpanB)
open X86_64RegAllocLinkedSem (SubWidth stepRANonCall)
open NobleCtLeakageByteSem (instLeakEvents)

-- The coefficient loop writes a zero result over zero. Check the store and
-- its bounds but avoid accumulating 512 or 1024 nested identity updates.
private def unchanged (m : Mem) (a val : BitVec 64) : SubWidth → Bool
  | .u16 =>
    let x := val.extractLsb' 0 16
    readU8Bv m a == x.extractLsb' 0 8 && readU8Bv m (a+1#64) == x.extractLsb' 8 8
  | .u32 =>
    let x := val.extractLsb' 0 32
    readU8Bv m a == x.extractLsb' 0 8 && readU8Bv m (a+1#64) == x.extractLsb' 8 8 &&
    readU8Bv m (a+2#64) == x.extractLsb' 16 8 && readU8Bv m (a+3#64) == x.extractLsb' 24 8
  | _ => false

private def store (s : RALinkedState) : Option RALinkedState := do
  guard (!s.halted)
  let (.storeMemSub w b i r, pc) ← decodeLinkedAt image s.pc | none
  let a := s.regs b + s.regs i
  guard (inAnyRangeSpanB a w.toStoreWidth.byteWidth sealWritable)
  guard (unchanged s.mem a (s.regs r) w)
  return {s with pc := pc}


open X86_64StoreWorldSem (writeStoreWidth)
private theorem put_same {m : Mem} {a v} (h : readU8Bv m a = v) : writeU8Bv m a v = m := by
  subst v
  funext p
  by_cases hp : p = a
  · subst p; simp
  · simp [hp]

private theorem unchanged_sound {m a v w} (ok : unchanged m a v w = true) :
    writeStoreWidth m a w.toStoreWidth v = m := by
  cases w with
  | u8 => contradiction
  | u16 =>
    simp only [unchanged, Bool.and_eq_true, beq_iff_eq] at ok
    dsimp only [SubWidth.toStoreWidth, writeStoreWidth, writeU16]
    rw [put_same ok.1, put_same ok.2]
  | u32 =>
    simp only [unchanged, Bool.and_eq_true, beq_iff_eq] at ok
    dsimp only [SubWidth.toStoreWidth, writeStoreWidth, writeU32]
    rw [put_same ok.1.1.1, put_same ok.1.1.2, put_same ok.1.2, put_same ok.2]

private theorem store_sound {s t} (v : Vector) (ok : store s = some t) : t.mem = s.mem ∧ Path v 1 s t := by
  unfold store at ok
  cases live : s.halted with
  | true => rw [live] at ok; contradiction
  | false =>
    rw [live] at ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ok
    obtain ⟨_, _, ⟨inst, pc⟩, dec, ok⟩ := ok
    cases inst <;> try contradiction
    rename_i w b i r
    simp only [Option.bind_eq_some_iff, guard, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, bound, _, same, rfl⟩ := ok
    refine ⟨rfl, instLeakEvents (.storeMemSub w b i r) s ++ [], fun _ => .step (.nonCall _ _ _ _ live dec ?_) (.refl _)⟩
    split at bound <;> try contradiction
    split at same <;> try contradiction
    rename_i hb h
    simp only [stepRANonCall, live, hb, ↓reduceIte, unchanged_sound h]


open X86_64RegAllocLinkedSem (LinkedX86Inst decodeLinkedPrefix)

-- Each iteration must reach the next store with unchanged memory, including
-- stack. Restrict this fast path to the instructions in the arithmetic loops.
private def plain : LinkedX86Inst → Bool
  | .loadMemSub .. => true
  | .base b => match b with
    | .aluRI8 _ .rsp _ | .aluRI32 _ .rsp _ => false
    | .movRR .. | .aluRI32 .. | .aluRI8 .. | .aluRR .. | .cmpRI32 .. | .cmpRR ..
    | .jccRel32 .. | .jmpRel32 .. | .setccAl .. | .movzxAl .. | .xorSelf32 .. => true
    | _ => false
  | _ => false

private theorem plain_mem {rr wr i s pc t} (ok : plain i = true)
    (run : stepRANonCall rr wr i s pc = some t) : t.mem = s.mem := by
  cases i <;> try contradiction
  case' base b =>
    cases b <;> try contradiction
    case' aluRI32 op d _ => cases d <;> try contradiction
    case' aluRI8 op d _ => cases d <;> try contradiction
  all_goals
    simp only [stepRANonCall, beq_iff_eq, reduceCtorEq, ↓reduceIte] at run
    repeat' split at run
    all_goals cases run
    all_goals rfl

private def runBlock (v : Vector) : Nat → RALinkedState → List UInt8 → Option RALinkedState
  | 0, s, _ => some s
  | n+1, s, bs => do
    guard (!s.halted)
    let (i, k) ← decodeLinkedPrefix bs
    guard (plain i)
    let t ← stepRANonCall v.init.readable sealWritable i s (s.pc+k)
    let cs := if s.pc ≤ t.pc then bs.drop (t.pc-s.pc) else image.drop t.pc
    runBlock v n t cs

private theorem runBlock_sound {v n} {s : RALinkedState} {bs t} (cursor : bs = image.drop s.pc)
    (run : runBlock v n s bs = some t) : t.mem = s.mem ∧ Path v n s t := by
  induction n generalizing s bs with
  | zero => cases run; exact ⟨rfl, [], fun _ => .refl _⟩
  | succ n ih =>
    rw [runBlock] at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at run
    obtain ⟨_, h, ⟨i, k⟩, dec, _, ok, u, step, rest⟩ := run
    split at h <;> try contradiction
    split at ok <;> try contradiction
    rename_i live hp
    have eq : (if s.pc ≤ u.pc then bs.drop (u.pc - s.pc) else image.drop u.pc) =
        image.drop u.pc := by
      split
      · rename_i le; rw [cursor, List.drop_drop, Nat.add_sub_of_le le]
      · rfl
    obtain ⟨e, obs, next⟩ := ih eq rest
    have atpc : decodeLinkedAt image s.pc = some (i, s.pc+k) := by
      unfold decodeLinkedAt; rw [← cursor, dec]
    exact ⟨e.trans (plain_mem hp step), instLeakEvents i s ++ obs,
      fun labels => .step (.nonCall s u i _ (by simpa using live) atpc step) (next labels)⟩


def sameRA (s t : RALinkedState) :=
  sameState ⟨s.regs, fun _ => 0#256, s.flags, s.mem, s.pc⟩
    ⟨t.regs, fun _ => 0#256, t.flags, t.mem, t.pc⟩ &&
  s.stackDepth == t.stackDepth && s.peakStack == t.peakStack && s.halted == t.halted &&
  s.retPc == t.retPc && s.callCount == t.callCount

private theorem sameRA_sound {s t} (ok : sameRA s t = true) (mem : s.mem = t.mem) : s = t := by
  cases s; cases t
  simp only [sameRA, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := ok
  cases sameState_sound a mem; cases b; cases c; cases d; cases e; cases f; rfl

private def loop (v : Vector) (dist : Nat) : Nat → RALinkedState → Option RALinkedState
  | 0, s => some s
  | k+1, s => do
    let t ← store s
    let u ← runBlock v dist t (image.drop t.pc)
    loop v dist k u

private theorem loop_sound {v dist k s t} (ok : loop v dist k s = some t) :
    t.mem = s.mem ∧ Path v (k*(dist+1)) s t := by
  induction k generalizing s with
  | zero => cases ok; rw [Nat.zero_mul]; exact ⟨rfl, [], fun _ => .refl _⟩
  | succ k ih =>
    rw [loop] at ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨u, h, a, run, tail⟩ := ok
    obtain ⟨mem, path⟩ := store_sound v h
    obtain ⟨e, mid⟩ := runBlock_sound rfl run
    obtain ⟨f, last⟩ := ih tail
    rw [Nat.succ_mul]
    exact ⟨f.trans (e.trans mem), (path.join mid).join last⟩

def coeff (s : RALinkedState) (stride k : Nat) :=
  {s with regs := X86_64RegAllocSem.updateReg s.regs .rcx (BitVec.ofNat 64 (stride*k))}

def iterB (v : Vector) (s : RALinkedState) (dist stride i len : Nat) :=
  match loop v dist len (coeff s stride i) with
  | none => false
  | some u => sameRA u (coeff s stride (i+len))

theorem iter {v s dist stride i len} (ok : iterB v s dist stride i len = true) :
    Path v (len*(dist+1)) (coeff s stride i) (coeff s stride (i+len)) := by
  unfold iterB at ok
  split at ok
  · contradiction
  · rename_i u h
    obtain ⟨mem, path⟩ := loop_sound h
    rw [← sameRA_sound ok mem]; exact path

-- The last increment takes the exit edge, not the back edge. Check that
-- store separately, then use the full interpreter (including the final call).
def exitB (v : Vector) (s : RALinkedState) (n : Nat) : Bool :=
  match store s with
  | none => false
  | some u => ends v n u

theorem complete_coeffs {v n s stride dist last}
    (p : Path v n (entry v) s)
    (zero : sameRA s (coeff s stride 0) = true)
    (body : Path v dist (coeff s stride 0) (coeff s stride 255))
    (layout : X86_64CallLinkSem.hasBytesAt image v.base v.code)
    (disjoint : apart v.init.rsp0 v.bound v.init.readable sealWritable = true)
    (ok : exitB v (coeff s stride 255) last = true) : Complete v (last+(1+(dist+n))) := by
  have eq : s = coeff s stride 0 := sameRA_sound zero rfl
  rw [eq] at p
  unfold exitB at ok
  split at ok
  · contradiction
  · rename_i u h
    exact finish ((p.join body).join (store_sound v h).2) layout disjoint ok

end NobleProtocolExecution.Checkpoints
