import NobleNativeMachine
import NobleBlocksMachine

/-!
`NobleNativeMachine` at the Blocks layout is `NobleBlocksMachine`: the same
validity condition, entry state, instruction steps, compaction, fragment
lookup and plain runs, field for field. The layout-generic machine therefore
adds no semantics beyond the rules already used for the Blocks proof; it only
takes the image, the frame size and the scratch size as parameters.
-/
set_option autoImplicit false
namespace NobleByteLev.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem

private abbrev BCall := NobleByteLev.Blocks.Native.Call
private abbrev BCpu := NobleByteLev.Blocks.Native.Cpu
private abbrev BCode := NobleByteLev.Blocks.Native.Code

/-- 224 bytes of locals below the six pushes; eight scratch bytes per pattern byte plus one. -/
def blocksLayout : Layout := ⟨NobleByteLev.Blocks.Native.image, 224, fun m => 8 * (m + 1)⟩

def callOf (a : BCall) : Call := ⟨a.regs, a.stackMem0, a.input, a.xo, a.yo, a.m, a.n⟩

def cpuOf (s : BCpu) : Cpu := ⟨s.pc, s.r, s.flags, s.stack, s.scratch, s.returned, s.ok⟩

private def codeOf (b : BCode) : Code := ⟨b.pc, b.nextPC, b.ops⟩

theorem valid_eq (a : BCall) : valid blocksLayout (callOf a) = a.valid := rfl

theorem entry_eq (a : BCall) :
    entry blocksLayout (callOf a) = cpuOf (NobleByteLev.Blocks.Native.entry a) := rfl

private theorem ite_cpu (c : Bool) (x y : BCpu) :
    cpuOf (if c = true then x else y) = if c = true then cpuOf x else cpuOf y := by
  cases c <;> rfl

private theorem loadBytes_eq (buf : Array (Option UInt8)) (i : Nat) :
    ∀ n, loadBytes buf i n = NobleByteLev.Blocks.Native.loadBytes buf i n
  | 0 => rfl
  | n+1 => by rw [loadBytes, NobleByteLev.Blocks.Native.loadBytes, loadBytes_eq buf i n]

private theorem writeBytes_eq (i : Nat) (v : W) :
    ∀ n buf, writeBytes i v n buf = NobleByteLev.Blocks.Native.writeBytes i v n buf
  | 0, _ => rfl
  | n+1, buf => by
    rw [writeBytes, NobleByteLev.Blocks.Native.writeBytes]
    exact writeBytes_eq i v n _

private theorem loadHeap_eq (a : BCall) (s : BCpu) (addr : W) (byteOp : Bool) :
    loadHeap (callOf a) (cpuOf s) addr byteOp =
      NobleByteLev.Blocks.Native.loadHeap a s addr byteOp := by
  unfold loadHeap NobleByteLev.Blocks.Native.loadHeap
  simp only [loadBytes_eq]
  rfl

private theorem store_eq (a : BCall) (s : BCpu) (addr v : W) (byteOp : Bool) :
    storeHeap (callOf a) (cpuOf s) addr v byteOp =
      cpuOf (NobleByteLev.Blocks.Native.storeHeap a s addr v byteOp) := by
  unfold storeHeap NobleByteLev.Blocks.Native.storeHeap
  dsimp only
  rw [ite_cpu, writeBytes_eq]
  rfl

private theorem loadInput_eq (a : BCall) (i : Nat) :
    ∀ n, loadInput (callOf a) i n = NobleByteLev.Blocks.Native.loadInput a i n
  | 0 => rfl
  | n+1 => by rw [loadInput, NobleByteLev.Blocks.Native.loadInput, loadInput_eq a i n]; rfl

private theorem loadAt_eq (a : BCall) (s : BCpu) (addr : W) (n : Nat) :
    loadAt (callOf a) (cpuOf s) addr n = NobleByteLev.Blocks.Native.loadAt a s addr n := by
  unfold loadAt NobleByteLev.Blocks.Native.loadAt
  simp only [loadBytes_eq, loadInput_eq]
  rfl

private theorem storeAt_eq (a : BCall) (s : BCpu) (addr v : W) (n : Nat) :
    storeAt (callOf a) (cpuOf s) addr v n =
      cpuOf (NobleByteLev.Blocks.Native.storeAt a s addr v n) := by
  unfold storeAt NobleByteLev.Blocks.Native.storeAt
  dsimp only
  rw [ite_cpu, writeBytes_eq]
  rfl

-- Blocks' `regOp` and `branch` are private; `show` states their bodies, which
-- the kernel unfolds by definition.
private theorem jmp_eq (a : BCall) (s : BCpu) (d : BitVec 32) :
    step blocksLayout (callOf a) (cpuOf s) (.reg (.jmpRel32 d)) =
      cpuOf (NobleByteLev.Blocks.Native.step a s (.reg (.jmpRel32 d))) := by
  show (match applyRel32 s.pc d with
      | some pc => {cpuOf s with pc := pc}
      | none => {cpuOf s with ok := false}) =
    cpuOf (match applyRel32 s.pc d with
      | some pc => {s with pc := pc}
      | none => {s with ok := false})
  cases applyRel32 s.pc d <;> rfl

private theorem jcc_eq (a : BCall) (s : BCpu) (cc : CondCode) (d : BitVec 32) :
    step blocksLayout (callOf a) (cpuOf s) (.reg (.jccRel32 cc d)) =
      cpuOf (NobleByteLev.Blocks.Native.step a s (.reg (.jccRel32 cc d))) := by
  show (if evalCond cc (s.flags.getD .zero) = true then
      (match applyRel32 s.pc d with
        | some pc => {cpuOf s with ok := s.ok && s.flags.isSome, pc := pc}
        | none => {cpuOf s with ok := false})
      else {cpuOf s with ok := s.ok && s.flags.isSome}) =
    cpuOf (if evalCond cc (s.flags.getD .zero) = true then
      (match applyRel32 s.pc d with
        | some pc => {s with ok := s.ok && s.flags.isSome, pc := pc}
        | none => {s with ok := false})
      else {s with ok := s.ok && s.flags.isSome})
  cases evalCond cc (s.flags.getD .zero) <;> cases applyRel32 s.pc d <;> rfl

theorem step_eq (a : BCall) (s : BCpu) (i : Inst) :
    step blocksLayout (callOf a) (cpuOf s) i = cpuOf (NobleByteLev.Blocks.Native.step a s i) := by
  cases i with
  | reg op =>
    cases op with
    | jccRel32 cc d => exact jcc_eq a s cc d
    | jmpRel32 d => exact jmp_eq a s d
    | _ => rfl
  | lea => rfl
  | imul => rfl
  | cmpSlot => rfl
  | load byteOp r p =>
    simp only [step, NobleByteLev.Blocks.Native.step]
    split
    · rfl
    · rw [loadHeap_eq]
      rfl
  | store byteOp p r =>
    simp only [step, NobleByteLev.Blocks.Native.step]
    split
    · rfl
    · exact store_eq a s _ _ byteOp
  | loadZ wd r p =>
    simp only [step, NobleByteLev.Blocks.Native.step]
    rw [loadAt_eq]
    rfl
  | storeN wd p r =>
    simp only [step, NobleByteLev.Blocks.Native.step]
    exact storeAt_eq a s _ _ _
  | mov32 => rfl

theorem compact_eq (s : BCpu) :
    compact blocksLayout (cpuOf s) = cpuOf (NobleByteLev.Blocks.Native.compact s) := rfl

private theorem compile_map (l : List Fragment) :
    l.filterMap compile = (l.filterMap NobleByteLev.Blocks.Native.compile).map codeOf := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.filterMap_cons, compile, NobleByteLev.Blocks.Native.compile]
    cases f.decoded <;> simp [ih, codeOf]

theorem atPC_eq (pc : Nat) :
    atPC blocksLayout pc = (NobleByteLev.Blocks.Native.atPC pc).map codeOf := by
  unfold atPC NobleByteLev.Blocks.Native.atPC program NobleByteLev.Blocks.Native.program
  rw [show blocksLayout.image = NobleByteLev.Blocks.Native.image from rfl, compile_map,
    List.find?_map]
  rfl

private theorem fold_eq (a : BCall) (ops : List Inst) (s : BCpu) :
    ops.foldl (step blocksLayout (callOf a)) (cpuOf s) =
      cpuOf (ops.foldl (NobleByteLev.Blocks.Native.step a) s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons i ops ih => simp only [List.foldl_cons, step_eq, ih]

private theorem shrink_cpu (t : BCpu) (pc : Nat) :
    shrink blocksLayout (cpuOf t) pc =
      cpuOf (if t.pc ≤ pc then NobleByteLev.Blocks.Native.compact t else t) := by
  unfold shrink
  by_cases h : t.pc ≤ pc
  · have h' : (cpuOf t).pc ≤ pc := h
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : ¬ (cpuOf t).pc ≤ pc := h
    simp only [h, h', ↓reduceIte]

theorem tick_eq (a : BCall) (pc : Nat) (s : BCpu) :
    tick blocksLayout (callOf a) pc (cpuOf s) = cpuOf (NobleByteLev.Blocks.Native.tick a pc s) := by
  unfold tick NobleByteLev.Blocks.Native.tick
  rw [atPC_eq]
  cases NobleByteLev.Blocks.Native.atPC pc with
  | none => rfl
  | some b =>
    simp only [Option.map_some, evalCode, codeOf, NobleByteLev.Blocks.Native.evalCode]
    rw [show ({cpuOf s with pc := b.nextPC} : Cpu) = cpuOf {s with pc := b.nextPC} from rfl,
      fold_eq, shrink_cpu]
    rfl

theorem advance_eq_blocks (a : BCall) (s : BCpu) :
    advance blocksLayout (callOf a) (cpuOf s) =
      (NobleByteLev.Blocks.Native.advance a s).map cpuOf := by
  unfold advance NobleByteLev.Blocks.Native.advance
  rw [show (cpuOf s).pc = s.pc from rfl, tick_eq]
  dsimp only
  change (if (s.ok && s.returned.isNone && (NobleByteLev.Blocks.Native.tick a s.pc s).ok) = true
    then some (cpuOf (NobleByteLev.Blocks.Native.tick a s.pc s)) else none) = _
  split <;> simp_all

theorem runMachine_eq (a : BCall) (f : Nat) (s : BCpu) :
    runMachine blocksLayout (callOf a) f (cpuOf s) =
      (NobleByteLev.Blocks.Native.runMachine a f s).map cpuOf := by
  induction f generalizing s with
  | zero =>
    change (if s.returned.isSome = true then some (cpuOf s) else none) = _
    simp only [NobleByteLev.Blocks.Native.runMachine]
    split <;> simp_all
  | succ f ih =>
    change (if s.returned.isSome = true then some (cpuOf s)
      else (advance blocksLayout (callOf a) (cpuOf s)).bind (runMachine blocksLayout (callOf a) f)) = _
    simp only [NobleByteLev.Blocks.Native.runMachine]
    split
    · simp_all
    · rw [advance_eq_blocks]
      cases NobleByteLev.Blocks.Native.advance a s with
      | none => rfl
      | some t => exact ih t

end NobleByteLev.Native
