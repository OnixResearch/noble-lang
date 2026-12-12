/-
  Entry prefixes and placement lemmas for the four linked crypto callers.
  The standalone witnesses execute the first 25 (seal/open), 17 (KEM) or
  16 (DSA) non-call steps with concrete in-range inputs. At standalone
  offset zero the first relative call underflows. Its target is correct
  only at the symbol's actual base in the shared image.

  The seal first-call lemma here takes the child result as a premise.
  NobleProtocolExecution constructs the shared image and runs the children
  from their bytes; NobleProtocolVectors checks concrete return values and
  memory. Neither the entry lemmas nor interpreter tests establish all-input
  refinement. In particular the arithmetic examples below show why a range
  hypothesis on polynomial coefficients cannot simply be omitted.
-/
import NobleWholeProtocolCryptoByteProof

namespace NobleProtocolSuccess

open NobleWholeProtocolCryptoByteProof
open NobleMemSem (Mem MemRange inAnyRangeSpanB inRange)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode AluOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  readMem64Le_writeMem64Le_eq readMem64Le_writeMem64Le_disjoint rangesDisjoint
  evalAluOp evalCond flagsOfSub flagsOfTest applyRel32)
open X86_64CallLinkSem (CalleeContract hasBytesAt StackMemDisjoint LoadWidth
  readLoadWidth)
open X86_64StoreWorldSem (StoreWidth writeStoreWidth)
open X86_64RegAllocLinkedSem (LinkedX86Inst wfLinkedInst encodeLinkedInst
  decodeLinkedAt RALinkedState RALinkedCallee RAHavoc
  StepRALinked ExecRALinked stepRANonCall mkInitialRAState mkUnifiedMem initRegVal applyCallPostRegs
  CalleeInterfaceHolds CalleeResourceSoundUnified)
open NobleWholeProtocolCryptoByteProof (encodeLinkedProg wfLinkedInstB mkCallChildInit)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Placement library — decoding the same symbol bytes at a package
               base offset (this is the wiring the imported module lacks)
    ============================================================================ -/

theorem encodeLinkedProg_append (a b : List LinkedX86Inst) :
    encodeLinkedProg (a ++ b) = encodeLinkedProg a ++ encodeLinkedProg b := by
  induction a with
  | nil => rfl
  | cons i rest ih => simp [encodeLinkedProg, ih, List.append_assoc]

/-- Every instruction of a list whose `wfLinkedInstB` check is true is well formed. -/
theorem all_wfLinkedInstB_sound (insts : List LinkedX86Inst)
    (h : insts.all wfLinkedInstB = true) : ∀ i ∈ insts, wfLinkedInst i := by
  induction insts with
  | nil => intro i hi; cases hi
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨ha, has⟩
    intro i hi
    rcases List.mem_cons.mp hi with heq | hmem
    · cases heq
      cases a with
      | base b =>
        cases b <;> simp [wfLinkedInstB, wfLinkedInst, X86_64RegAllocSem.wfInst] at ha ⊢
        all_goals first | exact ha | (rcases ha with ⟨h1, h2⟩; exact ⟨h1, h2⟩)
      | callRel32 _ => trivial
      | loadMemSub _ _ _ idx => simp [wfLinkedInstB, wfLinkedInst] at ha ⊢; exact ha
      | storeMemSub _ _ idx _ => simp [wfLinkedInstB, wfLinkedInst] at ha ⊢; exact ha
      | bswap16Reg _ | bswap32Reg _ | bswap64Reg _ | loadSpillNeg128 _ | storeSpillNeg128 _ => trivial
      | loadSpill32 _ d =>
        simp [wfLinkedInstB, wfLinkedInst] at ha ⊢; rcases ha with ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      | storeSpill32 d _ =>
        simp [wfLinkedInstB, wfLinkedInst] at ha ⊢; rcases ha with ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · exact ih has i hmem

/-- `hasBytesAt` is exactly a `drop` equation. -/
theorem hasBytesAt_drop_eq {code : List UInt8} {pc : Nat} {bs : List UInt8}
    (h : hasBytesAt code pc bs) :
    code.drop pc = bs ++ code.drop (pc + bs.length) := h

/-- Splitting a placed symbol's bytes at an instruction boundary: the bytes of
`inst` really sit at `base + (encodeLinkedProg (insts.take k)).length`, where
`insts.drop k = inst :: insts.drop (k + 1)`. -/
theorem hasBytesAt_placed_inst (img : List UInt8) (base : Nat) (rest : List UInt8)
    (insts : List LinkedX86Inst) (inst : LinkedX86Inst) (k : Nat)
    (hplaced : img.drop base = encodeLinkedProg insts ++ rest)
    (hdrop : insts.drop k = inst :: insts.drop (k + 1)) :
    hasBytesAt img (base + (encodeLinkedProg (insts.take k)).length)
      (encodeLinkedInst inst) := by
  have hprog_gen : ∀ (pre suf : List LinkedX86Inst) (i : LinkedX86Inst),
      insts = pre ++ i :: suf →
      encodeLinkedProg insts = encodeLinkedProg pre ++ encodeLinkedInst i ++ encodeLinkedProg suf := by
    intro pre suf i heq
    rw [heq, encodeLinkedProg_append]
    simp [encodeLinkedProg, List.append_assoc]
  have hdecomp : insts = insts.take k ++ inst :: insts.drop (k + 1) := by
    calc insts = insts.take k ++ insts.drop k := (List.take_append_drop k insts).symm
      _ = insts.take k ++ inst :: insts.drop (k + 1) := by rw [hdrop]
  have hprog : encodeLinkedProg insts =
      encodeLinkedProg (insts.take k) ++ encodeLinkedInst inst ++
        encodeLinkedProg (insts.drop (k + 1)) := hprog_gen _ _ _ hdecomp
  have hM : img.drop base =
      (encodeLinkedProg (insts.take k) ++ encodeLinkedInst inst ++
        encodeLinkedProg (insts.drop (k + 1))) ++ rest := by
    rw [hplaced, hprog, List.append_assoc]
  unfold hasBytesAt
  have hdrop1 : img.drop (base + (encodeLinkedProg (insts.take k)).length) =
      encodeLinkedInst inst ++ (encodeLinkedProg (insts.drop (k + 1)) ++ rest) := by
    rw [← List.drop_drop, hM, List.append_assoc,
      List.drop_append_of_le_length (by simp), List.drop_left]
  have h12 : (img.drop base).drop (encodeLinkedProg (insts.take k)).length =
      encodeLinkedInst inst ++ (encodeLinkedProg (insts.drop (k + 1)) ++ rest) := by
    rw [hM, List.append_assoc,
      List.drop_append_of_le_length (by simp), List.drop_left]
  have h123 : ((img.drop base).drop (encodeLinkedProg (insts.take k)).length).drop
        (encodeLinkedInst inst).length =
      encodeLinkedProg (insts.drop (k + 1)) ++ rest := by
    rw [h12, List.drop_left]
  have hdrop2 : img.drop (base + (encodeLinkedProg (insts.take k)).length +
      (encodeLinkedInst inst).length) =
      encodeLinkedProg (insts.drop (k + 1)) ++ rest := by
    rw [Nat.add_assoc, ← List.drop_drop, ← List.drop_drop]
    exact h123
  rw [hdrop1, hdrop2]

/-- Decoding `inst` at its real package base offset. -/
theorem decodeLinkedAt_placed_inst (img : List UInt8) (base : Nat) (rest : List UInt8)
    (insts : List LinkedX86Inst) (inst : LinkedX86Inst) (k : Nat)
    (hplaced : img.drop base = encodeLinkedProg insts ++ rest)
    (hdrop : insts.drop k = inst :: insts.drop (k + 1))
    (hwf : wfLinkedInst inst) :
    decodeLinkedAt img (base + (encodeLinkedProg (insts.take k)).length) =
      some (inst, base + (encodeLinkedProg (insts.take k)).length +
        (encodeLinkedInst inst).length) :=
  X86_64RegAllocLinkedSem.decodeLinkedAt_of_hasBytesAt img _ inst hwf
    (hasBytesAt_placed_inst img base rest insts inst k hplaced hdrop)

/-- The entry state of a symbol placed at package offset `base`: identical to
`mkInitialRAState` except that the program counter starts at `base`. -/
def placedEntryState (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem)
    (base : Nat) : RALinkedState :=
  { regs := initRegVal init
    flags := { zf := init.zf0.getD false, cf := init.cf0.getD false,
               sf := init.sf0.getD false, of_ := init.of0.getD false }
    mem := X86_64RegAllocLinkedSem.mkUnifiedMem init.rsp0 stackLimit init.mem0 stackMem0 init.retAddr
    pc := base
    halted := false
    retPc := 0#64
    stackDepth := 0
    peakStack := 0
    callCount := 0 }




/-! ============================================================================
    SECTION 2: Concrete successful in-range entry — AEAD Seal
    ============================================================================ -/

/-- Concrete satisfiable in-range entry environment for the seal symbol:
`aad_len = 0x20`, `pt_len = 0x30`, key/plaintext work areas readable and writable,
System V entry alignment (`rsp0 % 16 = 8`), poisoned stack bytes. -/
def sealInit : MemAbiInitState where
  rdi := 0x10000#64
  rsi := 0x20000#64
  rdx := 0x20#64
  rcx := 0x30#64
  rax0 := 0#64
  rbx0 := 0x1111#64
  rbp0 := 0x2222#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  r12_0 := 0x3333#64
  r13_0 := 0x4444#64
  r14_0 := 0x5555#64
  r15_0 := 0x6666#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := 0x80008#64
  retAddr := 0x90000#64
  mem0 := fun _ => 0
  readable := [(0x10000#64, 0x1000#64), (0x20000#64, 0x1000#64)]

def sealWritable : List MemRange := [(0x10000#64, 0x1000#64), (0x20000#64, 0x1000#64)]


/-- **Successful in-range entry of `noble_aead_chacha20_poly1305_seal`** (concrete
satisfiable witness): with `aad_len = 0x20`, `pt_len = 0x30`, writable work areas,
System V alignment and a poisoned stack, the exact 1,673 bytes execute 25 real
non-call steps: both bound guards are *not taken*, the callee-saved registers are
pushed, the `0x88` frame is allocated, the argument spills are written, `rdi` is
reloaded from its spill, the Poly1305 accumulator word is zeroed, and
`rsi/rdx/rcx` are marshalled for the ChaCha20 block-0 call. -/
theorem aeadSeal_success_in_range_entry_concrete :
    ∃ s : RALinkedState,
      ExecRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc 25
        (mkInitialRAState sealInit 4096 (fun _ => 0xA5)) s ∧
      s.halted = false ∧ s.pc = 96 ∧ s.callCount = 0 ∧
      s.stackDepth = 184 ∧ s.peakStack = 184 ∧
      s.regs .rsp = 0x80008#64 - 184#64 ∧
      s.regs .rbp = 0x80008#64 - 48#64 ∧
      s.regs .rax = 0#64 ∧
      s.regs .rdi = 0x10000#64 ∧
      s.regs .rsi = 0x10000#64 + 0x100#64 ∧
      s.regs .rdx = 1#64 ∧
      s.regs .rcx = 0#64 ∧
      s.regs .rbx = 0x1111#64 ∧ s.regs .r12 = 0x3333#64 ∧
      s.regs .r13 = 0x4444#64 ∧ s.regs .r14 = 0x5555#64 ∧
      s.regs .r15 = 0x6666#64 := by
  let s0 : RALinkedState := mkInitialRAState sealInit 4096 (fun _ => 0xA5)
  let s1 : RALinkedState := { s0 with regs := updateReg s0.regs .rax 0x2000000000000000#64, pc := 10 }
  let s2 : RALinkedState := { s1 with flags := flagsOfSub (s1.regs Gpr.rdx) (s1.regs Gpr.rax), pc := 13 }
  let s3 : RALinkedState := { s2 with pc := 19 }
  let s4 : RALinkedState := { s3 with flags := flagsOfSub (s3.regs Gpr.rcx) (s3.regs Gpr.rax), pc := 22 }
  let s5 : RALinkedState := { s4 with pc := 28 }
  let s6 : RALinkedState := { s5 with regs := updateReg s5.regs .rsp (s5.regs Gpr.rsp - 8#64), mem := writeMem64Le s5.mem (s5.regs Gpr.rsp - 8#64) (s5.regs Gpr.rbx), pc := 29, stackDepth := 8, peakStack := 8 }
  let s7 : RALinkedState := { s6 with regs := updateReg s6.regs .rsp (s6.regs Gpr.rsp - 8#64), mem := writeMem64Le s6.mem (s6.regs Gpr.rsp - 8#64) (s6.regs Gpr.r12), pc := 31, stackDepth := 16, peakStack := 16 }
  let s8 : RALinkedState := { s7 with regs := updateReg s7.regs .rsp (s7.regs Gpr.rsp - 8#64), mem := writeMem64Le s7.mem (s7.regs Gpr.rsp - 8#64) (s7.regs Gpr.r13), pc := 33, stackDepth := 24, peakStack := 24 }
  let s9 : RALinkedState := { s8 with regs := updateReg s8.regs .rsp (s8.regs Gpr.rsp - 8#64), mem := writeMem64Le s8.mem (s8.regs Gpr.rsp - 8#64) (s8.regs Gpr.r14), pc := 35, stackDepth := 32, peakStack := 32 }
  let s10 : RALinkedState := { s9 with regs := updateReg s9.regs .rsp (s9.regs Gpr.rsp - 8#64), mem := writeMem64Le s9.mem (s9.regs Gpr.rsp - 8#64) (s9.regs Gpr.r15), pc := 37, stackDepth := 40, peakStack := 40 }
  let s11 : RALinkedState := { s10 with regs := updateReg s10.regs .rsp (s10.regs Gpr.rsp - 8#64), mem := writeMem64Le s10.mem (s10.regs Gpr.rsp - 8#64) (s10.regs Gpr.rbp), pc := 38, stackDepth := 48, peakStack := 48 }
  let s12 : RALinkedState := { s11 with regs := updateReg s11.regs .rbp (s11.regs Gpr.rsp), pc := 41 }
  let s13 : RALinkedState := { s12 with regs := updateReg s12.regs .rsp (s12.regs Gpr.rsp - BitVec.signExtend 64 0x00000088#32), pc := 48, stackDepth := 184, peakStack := 184 }
  let s14 : RALinkedState := { s13 with mem := writeMem64Le s13.mem (s13.regs Gpr.rbp - 8#64) (s13.regs Gpr.rdi), pc := 52 }
  let s15 : RALinkedState := { s14 with mem := writeMem64Le s14.mem (s14.regs Gpr.rbp - 16#64) (s14.regs Gpr.rsi), pc := 56 }
  let s16 : RALinkedState := { s15 with mem := writeMem64Le s15.mem (s15.regs Gpr.rbp - 24#64) (s15.regs Gpr.rdx), pc := 60 }
  let s17 : RALinkedState := { s16 with mem := writeMem64Le s16.mem (s16.regs Gpr.rbp - 32#64) (s16.regs Gpr.rcx), pc := 64 }
  let s18 : RALinkedState := { s17 with regs := updateReg s17.regs .rdi (readMem64Le s17.mem (s17.regs Gpr.rbp - 8#64)), pc := 68 }
  let s19 : RALinkedState := { s18 with regs := updateReg s18.regs .rax 0#64, flags := flagsOfTest 0#64, pc := 70 }
  let s20 : RALinkedState := { s19 with regs := updateReg s19.regs .rdx (BitVec.zeroExtend 64 0x2c#32), pc := 75 }
  let s21 : RALinkedState := { s20 with mem := writeStoreWidth s20.mem (s20.regs Gpr.rdi + s20.regs Gpr.rdx) .u32 (s20.regs Gpr.rax), pc := 79 }
  let s22 : RALinkedState := { s21 with regs := updateReg s21.regs .rsi (s21.regs Gpr.rdi), pc := 82 }
  let s23 : RALinkedState := { s22 with regs := updateReg s22.regs .rsi (evalAluOp .add (s22.regs Gpr.rsi) (BitVec.signExtend 64 0x100#32)), pc := 89 }
  let s24 : RALinkedState := { s23 with regs := updateReg s23.regs .rdx (BitVec.zeroExtend 64 1#32), pc := 94 }
  let s25 : RALinkedState := { s24 with regs := updateReg s24.regs .rcx 0#64, flags := flagsOfTest 0#64, pc := 96 }
  have d0 : decodeLinkedAt aeadSealComposedBytes 0 = some (.base (.movImm64 .rax 0x2000000000000000#64), 10) := rfl
  have d1 : decodeLinkedAt aeadSealComposedBytes 10 = some (.base (.cmpRR .rdx .rax), 13) := rfl
  have d2 : decodeLinkedAt aeadSealComposedBytes 13 = some (.base (.jccRel32 .uge 0x0000066e#32), 19) := rfl
  have d3 : decodeLinkedAt aeadSealComposedBytes 19 = some (.base (.cmpRR .rcx .rax), 22) := rfl
  have d4 : decodeLinkedAt aeadSealComposedBytes 22 = some (.base (.jccRel32 .uge 0x00000665#32), 28) := rfl
  have d5 : decodeLinkedAt aeadSealComposedBytes 28 = some (.base (.pushReg .rbx), 29) := rfl
  have d6 : decodeLinkedAt aeadSealComposedBytes 29 = some (.base (.pushReg .r12), 31) := rfl
  have d7 : decodeLinkedAt aeadSealComposedBytes 31 = some (.base (.pushReg .r13), 33) := rfl
  have d8 : decodeLinkedAt aeadSealComposedBytes 33 = some (.base (.pushReg .r14), 35) := rfl
  have d9 : decodeLinkedAt aeadSealComposedBytes 35 = some (.base (.pushReg .r15), 37) := rfl
  have d10 : decodeLinkedAt aeadSealComposedBytes 37 = some (.base (.pushReg .rbp), 38) := rfl
  have d11 : decodeLinkedAt aeadSealComposedBytes 38 = some (.base (.movRR .rbp .rsp), 41) := rfl
  have d12 : decodeLinkedAt aeadSealComposedBytes 41 = some (.base (.aluRI32 .sub .rsp 0x00000088#32), 48) := rfl
  have d13 : decodeLinkedAt aeadSealComposedBytes 48 = some (.base (.storeSpill 8 .rdi), 52) := rfl
  have d14 : decodeLinkedAt aeadSealComposedBytes 52 = some (.base (.storeSpill 16 .rsi), 56) := rfl
  have d15 : decodeLinkedAt aeadSealComposedBytes 56 = some (.base (.storeSpill 24 .rdx), 60) := rfl
  have d16 : decodeLinkedAt aeadSealComposedBytes 60 = some (.base (.storeSpill 32 .rcx), 64) := rfl
  have d17 : decodeLinkedAt aeadSealComposedBytes 64 = some (.base (.loadSpill .rdi 8), 68) := rfl
  have d18 : decodeLinkedAt aeadSealComposedBytes 68 = some (.base (.xorSelf32 .rax), 70) := rfl
  have d19 : decodeLinkedAt aeadSealComposedBytes 70 = some (.base (.movImm32Z .rdx 0x0000002c#32), 75) := rfl
  have d20 : decodeLinkedAt aeadSealComposedBytes 75 = some (.storeMemSub .u32 .rdi .rdx .rax, 79) := rfl
  have d21 : decodeLinkedAt aeadSealComposedBytes 79 = some (.base (.movRR .rsi .rdi), 82) := rfl
  have d22 : decodeLinkedAt aeadSealComposedBytes 82 = some (.base (.aluRI32 .add .rsi 0x00000100#32), 89) := rfl
  have d23 : decodeLinkedAt aeadSealComposedBytes 89 = some (.base (.movImm32Z .rdx 0x00000001#32), 94) := rfl
  have d24 : decodeLinkedAt aeadSealComposedBytes 94 = some (.base (.xorSelf32 .rcx), 96) := rfl
  have hrange : inAnyRangeSpanB (0x10000#64 + 0x2c#64) 4 sealWritable = true := by decide

  have hread : readMem64Le s17.mem (0x80008#64 - 56#64) = 0x10000#64 := by
    simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne, sealInit, readMem64Le_writeMem64Le_eq, readMem64Le_writeMem64Le_disjoint]
    all_goals decide

  have haddr : (0x80008#64 - 48#64) - 8#64 = 0x80008#64 - 56#64 := by decide
  have hrdi : s18.regs Gpr.rdi = 0x10000#64 := by
    have h1 : s18.regs Gpr.rdi = readMem64Le s17.mem (s17.regs Gpr.rbp - 8#64) := by
      simp [s18, updateReg_eq]
    rw [h1]
    have h2 : s17.regs Gpr.rbp = 0x80008#64 - 48#64 := by
      first
      | (simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne, sealInit]; done)
      | decide
    rw [h2, haddr]
    exact hread

  have hstore2 : inAnyRangeSpanB (0x10000#64 + BitVec.zeroExtend 64 0x2c#32) 4 sealWritable = true := by
    decide

  have hstore3 : inAnyRangeSpanB 65580#64 4 sealWritable = true := by
    decide

  have hs1 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s0 s1 :=
    .nonCall s0 s1 _ 10 rfl d0 (by rfl)
  have hs2 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s1 s2 :=
    .nonCall s1 s2 _ 13 rfl d1 (by rfl)
  have hs3 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s2 s3 :=
    .nonCall s2 s3 _ 19 rfl d2 (by rfl)
  have hs4 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s3 s4 :=
    .nonCall s3 s4 _ 22 rfl d3 (by rfl)
  have hs5 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s4 s5 :=
    .nonCall s4 s5 _ 28 rfl d4 (by rfl)
  have hs6 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s5 s6 :=
    .nonCall s5 s6 _ 29 rfl d5 (by rfl)
  have hs7 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s6 s7 :=
    .nonCall s6 s7 _ 31 rfl d6 (by rfl)
  have hs8 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s7 s8 :=
    .nonCall s7 s8 _ 33 rfl d7 (by rfl)
  have hs9 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s8 s9 :=
    .nonCall s8 s9 _ 35 rfl d8 (by rfl)
  have hs10 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s9 s10 :=
    .nonCall s9 s10 _ 37 rfl d9 (by rfl)
  have hs11 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s10 s11 :=
    .nonCall s10 s11 _ 38 rfl d10 (by rfl)
  have hs12 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s11 s12 :=
    .nonCall s11 s12 _ 41 rfl d11 (by rfl)
  have hs13 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s12 s13 :=
    .nonCall s12 s13 _ 48 rfl d12 (by rfl)
  have hs14 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s13 s14 :=
    .nonCall s13 s14 _ 52 rfl d13 (by rfl)
  have hs15 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s14 s15 :=
    .nonCall s14 s15 _ 56 rfl d14 (by rfl)
  have hs16 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s15 s16 :=
    .nonCall s15 s16 _ 60 rfl d15 (by rfl)
  have hs17 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s16 s17 :=
    .nonCall s16 s17 _ 64 rfl d16 (by rfl)
  have hs18 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s17 s18 :=
    .nonCall s17 s18 _ 68 rfl d17 (by rfl)
  have hs19 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s18 s19 :=
    .nonCall s18 s19 _ 70 rfl d18 (by rfl)
  have hs20 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s19 s20 :=
    .nonCall s19 s20 _ 75 rfl d19 (by rfl)
  have hs21 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s20 s21 :=
    .nonCall s20 s21 _ 79 rfl d20 (by simp [stepRANonCall, s19, s20, s21, updateReg_eq, updateReg_ne, hrdi, hstore2, hstore3, X86_64RegAllocLinkedSem.SubWidth.toStoreWidth])
  have hs22 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s21 s22 :=
    .nonCall s21 s22 _ 82 rfl d21 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  have hs23 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s22 s23 :=
    .nonCall s22 s23 _ 89 rfl d22 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  have hs24 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s23 s24 :=
    .nonCall s23 s24 _ 94 rfl d23 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  have hs25 : StepRALinked aeadSealComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s24 s25 :=
    .nonCall s24 s25 _ 96 rfl d24 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  refine ⟨s25, .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6 (.step hs7 (.step hs8 (.step hs9 (.step hs10 (.step hs11 (.step hs12 (.step hs13 (.step hs14 (.step hs15 (.step hs16 (.step hs17 (.step hs18 (.step hs19 (.step hs20 (.step hs21 (.step hs22 (.step hs23 (.step hs24 (.step hs25 (.refl s25))))))))))))))))))))))))), ?_⟩
  repeat' constructor
  all_goals first
    | (simp [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne]; done)
    | (simpa [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne] using hread)
    | decide



theorem aeadOpen_success_in_range_entry_concrete :
    ∃ s : RALinkedState,
      ExecRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc 25
        (mkInitialRAState sealInit 4096 (fun _ => 0xA5)) s ∧
      s.halted = false ∧ s.pc = 96 ∧ s.callCount = 0 ∧
      s.stackDepth = 184 ∧ s.peakStack = 184 ∧
      s.regs .rsp = 0x80008#64 - 184#64 ∧
      s.regs .rbp = 0x80008#64 - 48#64 ∧
      s.regs .rax = 0#64 ∧
      s.regs .rdi = 0x10000#64 ∧
      s.regs .rsi = 0x10000#64 + 0x100#64 ∧
      s.regs .rdx = 1#64 ∧
      s.regs .rcx = 0#64 ∧
      s.regs .rbx = 0x1111#64 ∧ s.regs .r12 = 0x3333#64 ∧
      s.regs .r13 = 0x4444#64 ∧ s.regs .r14 = 0x5555#64 ∧
      s.regs .r15 = 0x6666#64 := by
  let s0 : RALinkedState := mkInitialRAState sealInit 4096 (fun _ => 0xA5)
  let s1 : RALinkedState := { s0 with regs := updateReg s0.regs .rax 0x2000000000000000#64, pc := 10 }
  let s2 : RALinkedState := { s1 with flags := flagsOfSub (s1.regs Gpr.rdx) (s1.regs Gpr.rax), pc := 13 }
  let s3 : RALinkedState := { s2 with pc := 19 }
  let s4 : RALinkedState := { s3 with flags := flagsOfSub (s3.regs Gpr.rcx) (s3.regs Gpr.rax), pc := 22 }
  let s5 : RALinkedState := { s4 with pc := 28 }
  let s6 : RALinkedState := { s5 with regs := updateReg s5.regs .rsp (s5.regs Gpr.rsp - 8#64), mem := writeMem64Le s5.mem (s5.regs Gpr.rsp - 8#64) (s5.regs Gpr.rbx), pc := 29, stackDepth := 8, peakStack := 8 }
  let s7 : RALinkedState := { s6 with regs := updateReg s6.regs .rsp (s6.regs Gpr.rsp - 8#64), mem := writeMem64Le s6.mem (s6.regs Gpr.rsp - 8#64) (s6.regs Gpr.r12), pc := 31, stackDepth := 16, peakStack := 16 }
  let s8 : RALinkedState := { s7 with regs := updateReg s7.regs .rsp (s7.regs Gpr.rsp - 8#64), mem := writeMem64Le s7.mem (s7.regs Gpr.rsp - 8#64) (s7.regs Gpr.r13), pc := 33, stackDepth := 24, peakStack := 24 }
  let s9 : RALinkedState := { s8 with regs := updateReg s8.regs .rsp (s8.regs Gpr.rsp - 8#64), mem := writeMem64Le s8.mem (s8.regs Gpr.rsp - 8#64) (s8.regs Gpr.r14), pc := 35, stackDepth := 32, peakStack := 32 }
  let s10 : RALinkedState := { s9 with regs := updateReg s9.regs .rsp (s9.regs Gpr.rsp - 8#64), mem := writeMem64Le s9.mem (s9.regs Gpr.rsp - 8#64) (s9.regs Gpr.r15), pc := 37, stackDepth := 40, peakStack := 40 }
  let s11 : RALinkedState := { s10 with regs := updateReg s10.regs .rsp (s10.regs Gpr.rsp - 8#64), mem := writeMem64Le s10.mem (s10.regs Gpr.rsp - 8#64) (s10.regs Gpr.rbp), pc := 38, stackDepth := 48, peakStack := 48 }
  let s12 : RALinkedState := { s11 with regs := updateReg s11.regs .rbp (s11.regs Gpr.rsp), pc := 41 }
  let s13 : RALinkedState := { s12 with regs := updateReg s12.regs .rsp (s12.regs Gpr.rsp - BitVec.signExtend 64 0x00000088#32), pc := 48, stackDepth := 184, peakStack := 184 }
  let s14 : RALinkedState := { s13 with mem := writeMem64Le s13.mem (s13.regs Gpr.rbp - 8#64) (s13.regs Gpr.rdi), pc := 52 }
  let s15 : RALinkedState := { s14 with mem := writeMem64Le s14.mem (s14.regs Gpr.rbp - 16#64) (s14.regs Gpr.rsi), pc := 56 }
  let s16 : RALinkedState := { s15 with mem := writeMem64Le s15.mem (s15.regs Gpr.rbp - 24#64) (s15.regs Gpr.rdx), pc := 60 }
  let s17 : RALinkedState := { s16 with mem := writeMem64Le s16.mem (s16.regs Gpr.rbp - 32#64) (s16.regs Gpr.rcx), pc := 64 }
  let s18 : RALinkedState := { s17 with regs := updateReg s17.regs .rdi (readMem64Le s17.mem (s17.regs Gpr.rbp - 8#64)), pc := 68 }
  let s19 : RALinkedState := { s18 with regs := updateReg s18.regs .rax 0#64, flags := flagsOfTest 0#64, pc := 70 }
  let s20 : RALinkedState := { s19 with regs := updateReg s19.regs .rdx (BitVec.zeroExtend 64 0x2c#32), pc := 75 }
  let s21 : RALinkedState := { s20 with mem := writeStoreWidth s20.mem (s20.regs Gpr.rdi + s20.regs Gpr.rdx) .u32 (s20.regs Gpr.rax), pc := 79 }
  let s22 : RALinkedState := { s21 with regs := updateReg s21.regs .rsi (s21.regs Gpr.rdi), pc := 82 }
  let s23 : RALinkedState := { s22 with regs := updateReg s22.regs .rsi (evalAluOp .add (s22.regs Gpr.rsi) (BitVec.signExtend 64 0x100#32)), pc := 89 }
  let s24 : RALinkedState := { s23 with regs := updateReg s23.regs .rdx (BitVec.zeroExtend 64 1#32), pc := 94 }
  let s25 : RALinkedState := { s24 with regs := updateReg s24.regs .rcx 0#64, flags := flagsOfTest 0#64, pc := 96 }
  have d0 : decodeLinkedAt aeadOpenComposedBytes 0 = some (.base (.movImm64 .rax 0x2000000000000000#64), 10) := rfl
  have d1 : decodeLinkedAt aeadOpenComposedBytes 10 = some (.base (.cmpRR .rdx .rax), 13) := rfl
  have d2 : decodeLinkedAt aeadOpenComposedBytes 13 = some (.base (.jccRel32 .uge 0x0000070a#32), 19) := rfl
  have d3 : decodeLinkedAt aeadOpenComposedBytes 19 = some (.base (.cmpRR .rcx .rax), 22) := rfl
  have d4 : decodeLinkedAt aeadOpenComposedBytes 22 = some (.base (.jccRel32 .uge 0x00000701#32), 28) := rfl
  have d5 : decodeLinkedAt aeadOpenComposedBytes 28 = some (.base (.pushReg .rbx), 29) := rfl
  have d6 : decodeLinkedAt aeadOpenComposedBytes 29 = some (.base (.pushReg .r12), 31) := rfl
  have d7 : decodeLinkedAt aeadOpenComposedBytes 31 = some (.base (.pushReg .r13), 33) := rfl
  have d8 : decodeLinkedAt aeadOpenComposedBytes 33 = some (.base (.pushReg .r14), 35) := rfl
  have d9 : decodeLinkedAt aeadOpenComposedBytes 35 = some (.base (.pushReg .r15), 37) := rfl
  have d10 : decodeLinkedAt aeadOpenComposedBytes 37 = some (.base (.pushReg .rbp), 38) := rfl
  have d11 : decodeLinkedAt aeadOpenComposedBytes 38 = some (.base (.movRR .rbp .rsp), 41) := rfl
  have d12 : decodeLinkedAt aeadOpenComposedBytes 41 = some (.base (.aluRI32 .sub .rsp 0x00000088#32), 48) := rfl
  have d13 : decodeLinkedAt aeadOpenComposedBytes 48 = some (.base (.storeSpill 8 .rdi), 52) := rfl
  have d14 : decodeLinkedAt aeadOpenComposedBytes 52 = some (.base (.storeSpill 16 .rsi), 56) := rfl
  have d15 : decodeLinkedAt aeadOpenComposedBytes 56 = some (.base (.storeSpill 24 .rdx), 60) := rfl
  have d16 : decodeLinkedAt aeadOpenComposedBytes 60 = some (.base (.storeSpill 32 .rcx), 64) := rfl
  have d17 : decodeLinkedAt aeadOpenComposedBytes 64 = some (.base (.loadSpill .rdi 8), 68) := rfl
  have d18 : decodeLinkedAt aeadOpenComposedBytes 68 = some (.base (.xorSelf32 .rax), 70) := rfl
  have d19 : decodeLinkedAt aeadOpenComposedBytes 70 = some (.base (.movImm32Z .rdx 0x0000002c#32), 75) := rfl
  have d20 : decodeLinkedAt aeadOpenComposedBytes 75 = some (.storeMemSub .u32 .rdi .rdx .rax, 79) := rfl
  have d21 : decodeLinkedAt aeadOpenComposedBytes 79 = some (.base (.movRR .rsi .rdi), 82) := rfl
  have d22 : decodeLinkedAt aeadOpenComposedBytes 82 = some (.base (.aluRI32 .add .rsi 0x00000100#32), 89) := rfl
  have d23 : decodeLinkedAt aeadOpenComposedBytes 89 = some (.base (.movImm32Z .rdx 0x00000001#32), 94) := rfl
  have d24 : decodeLinkedAt aeadOpenComposedBytes 94 = some (.base (.xorSelf32 .rcx), 96) := rfl
  have hrange : inAnyRangeSpanB (0x10000#64 + 0x2c#64) 4 sealWritable = true := by decide

  have hread : readMem64Le s17.mem (0x80008#64 - 56#64) = 0x10000#64 := by
    simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne, sealInit, readMem64Le_writeMem64Le_eq, readMem64Le_writeMem64Le_disjoint]
    all_goals decide

  have haddr : (0x80008#64 - 48#64) - 8#64 = 0x80008#64 - 56#64 := by decide
  have hrdi : s18.regs Gpr.rdi = 0x10000#64 := by
    have h1 : s18.regs Gpr.rdi = readMem64Le s17.mem (s17.regs Gpr.rbp - 8#64) := by
      simp [s18, updateReg_eq]
    rw [h1]
    have h2 : s17.regs Gpr.rbp = 0x80008#64 - 48#64 := by
      first
      | (simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne, sealInit]; done)
      | decide
    rw [h2, haddr]
    exact hread

  have hstore2 : inAnyRangeSpanB (0x10000#64 + BitVec.zeroExtend 64 0x2c#32) 4 sealWritable = true := by
    decide

  have hstore3 : inAnyRangeSpanB 65580#64 4 sealWritable = true := by
    decide

  have hs1 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s0 s1 :=
    .nonCall s0 s1 _ 10 rfl d0 (by rfl)
  have hs2 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s1 s2 :=
    .nonCall s1 s2 _ 13 rfl d1 (by rfl)
  have hs3 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s2 s3 :=
    .nonCall s2 s3 _ 19 rfl d2 (by rfl)
  have hs4 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s3 s4 :=
    .nonCall s3 s4 _ 22 rfl d3 (by rfl)
  have hs5 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s4 s5 :=
    .nonCall s4 s5 _ 28 rfl d4 (by rfl)
  have hs6 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s5 s6 :=
    .nonCall s5 s6 _ 29 rfl d5 (by rfl)
  have hs7 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s6 s7 :=
    .nonCall s6 s7 _ 31 rfl d6 (by rfl)
  have hs8 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s7 s8 :=
    .nonCall s7 s8 _ 33 rfl d7 (by rfl)
  have hs9 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s8 s9 :=
    .nonCall s8 s9 _ 35 rfl d8 (by rfl)
  have hs10 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s9 s10 :=
    .nonCall s9 s10 _ 37 rfl d9 (by rfl)
  have hs11 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s10 s11 :=
    .nonCall s10 s11 _ 38 rfl d10 (by rfl)
  have hs12 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s11 s12 :=
    .nonCall s11 s12 _ 41 rfl d11 (by rfl)
  have hs13 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s12 s13 :=
    .nonCall s12 s13 _ 48 rfl d12 (by rfl)
  have hs14 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s13 s14 :=
    .nonCall s13 s14 _ 52 rfl d13 (by rfl)
  have hs15 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s14 s15 :=
    .nonCall s14 s15 _ 56 rfl d14 (by rfl)
  have hs16 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s15 s16 :=
    .nonCall s15 s16 _ 60 rfl d15 (by rfl)
  have hs17 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s16 s17 :=
    .nonCall s16 s17 _ 64 rfl d16 (by rfl)
  have hs18 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s17 s18 :=
    .nonCall s17 s18 _ 68 rfl d17 (by rfl)
  have hs19 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s18 s19 :=
    .nonCall s18 s19 _ 70 rfl d18 (by rfl)
  have hs20 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s19 s20 :=
    .nonCall s19 s20 _ 75 rfl d19 (by rfl)
  have hs21 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s20 s21 :=
    .nonCall s20 s21 _ 79 rfl d20 (by simp [stepRANonCall, s19, s20, s21, updateReg_eq, updateReg_ne, hrdi, hstore2, hstore3, X86_64RegAllocLinkedSem.SubWidth.toStoreWidth])
  have hs22 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s21 s22 :=
    .nonCall s21 s22 _ 82 rfl d21 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  have hs23 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s22 s23 :=
    .nonCall s22 s23 _ 89 rfl d22 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  have hs24 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s23 s24 :=
    .nonCall s23 s24 _ 94 rfl d23 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  have hs25 : StepRALinked aeadOpenComposedBytes [] sealInit.readable sealWritable raDefaultHavoc s24 s25 :=
    .nonCall s24 s25 _ 96 rfl d24 (by simp [stepRANonCall, s20, s21, s22, s23, s24, s25, updateReg_eq, updateReg_ne, hrdi])
  refine ⟨s25, .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6 (.step hs7 (.step hs8 (.step hs9 (.step hs10 (.step hs11 (.step hs12 (.step hs13 (.step hs14 (.step hs15 (.step hs16 (.step hs17 (.step hs18 (.step hs19 (.step hs20 (.step hs21 (.step hs22 (.step hs23 (.step hs24 (.step hs25 (.refl s25))))))))))))))))))))))))), ?_⟩
  repeat' constructor
  all_goals first
    | (simp [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne]; done)
    | (simpa [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne] using hread)
    | decide



/-- Concrete in-range ML-KEM-1024 core-pipeline entry: `op = 1`, three coefficient
vectors inside readable/writable ranges. -/
def kemInit : MemAbiInitState where
  rdi := 0x10000#64
  rsi := 0x20000#64
  rdx := 1#64
  rcx := 0#64
  rax0 := 0#64
  rbx0 := 0x1111#64
  rbp0 := 0x2222#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  r12_0 := 0x3333#64
  r13_0 := 0x4444#64
  r14_0 := 0x5555#64
  r15_0 := 0x6666#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := 0x80008#64
  retAddr := 0x90000#64
  mem0 := fun _ => 0
  readable := [(0x10000#64, 0x1000#64), (0x20000#64, 0x1000#64)]

def kemWritable : List MemRange := [(0x10000#64, 0x1000#64), (0x20000#64, 0x1000#64)]


theorem mlkemCorePipeline_success_in_range_entry :
    ∃ s : RALinkedState,
      ExecRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc 17
        (mkInitialRAState kemInit 4096 (fun _ => 0xA5)) s ∧
      s.halted = false ∧
      s.pc = 49 ∧
      s.callCount = 0 ∧
      s.stackDepth = 88 ∧
      s.peakStack = 88 ∧
      s.regs .rsp = 0x80008#64 - 88#64 ∧
      s.regs .rbp = 0x80008#64 - 48#64 ∧
      s.regs .rax = 0#64 ∧
      s.regs .rdi = 0x10000#64 ∧
      s.regs .rsi = 0x20000#64 ∧
      s.regs .rdx = 1#64 ∧
      s.regs .rcx = 0#64 ∧
      s.regs .r12 = 0x10000#64 ∧
      s.regs .r13 = 0x20000#64 ∧
      s.regs .r14 = 0#64 ∧
      s.regs .rbx = 0x1111#64 ∧
      s.regs .r15 = 0x6666#64 := by
  let s0 : RALinkedState := mkInitialRAState kemInit 4096 (fun _ => 0xA5)
  let s1 : RALinkedState := { s0 with flags := flagsOfSub (s0.regs Gpr.rdx) (BitVec.signExtend 64 0x01#8), pc := 4 }
  let s2 : RALinkedState := { s1 with pc := 10 }
  let s3 : RALinkedState := { s2 with regs := updateReg s2.regs .rsp (s2.regs Gpr.rsp - 8#64), mem := writeMem64Le s2.mem (s2.regs Gpr.rsp - 8#64) (s2.regs Gpr.rbx), pc := 11, stackDepth := 8, peakStack := 8 }
  let s4 : RALinkedState := { s3 with regs := updateReg s3.regs .rsp (s3.regs Gpr.rsp - 8#64), mem := writeMem64Le s3.mem (s3.regs Gpr.rsp - 8#64) (s3.regs Gpr.r12), pc := 13, stackDepth := 16, peakStack := 16 }
  let s5 : RALinkedState := { s4 with regs := updateReg s4.regs .rsp (s4.regs Gpr.rsp - 8#64), mem := writeMem64Le s4.mem (s4.regs Gpr.rsp - 8#64) (s4.regs Gpr.r13), pc := 15, stackDepth := 24, peakStack := 24 }
  let s6 : RALinkedState := { s5 with regs := updateReg s5.regs .rsp (s5.regs Gpr.rsp - 8#64), mem := writeMem64Le s5.mem (s5.regs Gpr.rsp - 8#64) (s5.regs Gpr.r14), pc := 17, stackDepth := 32, peakStack := 32 }
  let s7 : RALinkedState := { s6 with regs := updateReg s6.regs .rsp (s6.regs Gpr.rsp - 8#64), mem := writeMem64Le s6.mem (s6.regs Gpr.rsp - 8#64) (s6.regs Gpr.r15), pc := 19, stackDepth := 40, peakStack := 40 }
  let s8 : RALinkedState := { s7 with regs := updateReg s7.regs .rsp (s7.regs Gpr.rsp - 8#64), mem := writeMem64Le s7.mem (s7.regs Gpr.rsp - 8#64) (s7.regs Gpr.rbp), pc := 20, stackDepth := 48, peakStack := 48 }
  let s9 : RALinkedState := { s8 with regs := updateReg s8.regs .rbp (s8.regs Gpr.rsp), pc := 23 }
  let s10 : RALinkedState := { s9 with regs := updateReg s9.regs .rsp (s9.regs Gpr.rsp - BitVec.signExtend 64 0x28#8), pc := 27, stackDepth := 88, peakStack := 88 }
  let s11 : RALinkedState := { s10 with regs := updateReg s10.regs .r12 (s10.regs Gpr.rdi), pc := 30 }
  let s12 : RALinkedState := { s11 with regs := updateReg s11.regs .r13 (s11.regs Gpr.rsi), pc := 33 }
  let s13 : RALinkedState := { s12 with regs := updateReg s12.regs .r14 (s12.regs Gpr.rcx), pc := 36 }
  let s14 : RALinkedState := { s13 with regs := updateReg s13.regs .rdi (s13.regs Gpr.r12), pc := 39 }
  let s15 : RALinkedState := { s14 with regs := updateReg s14.regs .rsi (s14.regs Gpr.r13), pc := 42 }
  let s16 : RALinkedState := { s15 with regs := updateReg s15.regs .rdx (BitVec.zeroExtend 64 1#32), pc := 47 }
  let s17 : RALinkedState := { s16 with regs := updateReg s16.regs .rcx 0#64, flags := flagsOfTest 0#64, pc := 49 }
  have d0 : decodeLinkedAt mlkemCorePipelineBytes 0 = some (.base (.cmpRI8 .rdx 0x01#8), 4) := rfl
  have d1 : decodeLinkedAt mlkemCorePipelineBytes 4 = some (.base (.jccRel32 .ne 0x00000112#32), 10) := rfl
  have d2 : decodeLinkedAt mlkemCorePipelineBytes 10 = some (.base (.pushReg .rbx), 11) := rfl
  have d3 : decodeLinkedAt mlkemCorePipelineBytes 11 = some (.base (.pushReg .r12), 13) := rfl
  have d4 : decodeLinkedAt mlkemCorePipelineBytes 13 = some (.base (.pushReg .r13), 15) := rfl
  have d5 : decodeLinkedAt mlkemCorePipelineBytes 15 = some (.base (.pushReg .r14), 17) := rfl
  have d6 : decodeLinkedAt mlkemCorePipelineBytes 17 = some (.base (.pushReg .r15), 19) := rfl
  have d7 : decodeLinkedAt mlkemCorePipelineBytes 19 = some (.base (.pushReg .rbp), 20) := rfl
  have d8 : decodeLinkedAt mlkemCorePipelineBytes 20 = some (.base (.movRR .rbp .rsp), 23) := rfl
  have d9 : decodeLinkedAt mlkemCorePipelineBytes 23 = some (.base (.aluRI8 .sub .rsp 0x28#8), 27) := rfl
  have d10 : decodeLinkedAt mlkemCorePipelineBytes 27 = some (.base (.movRR .r12 .rdi), 30) := rfl
  have d11 : decodeLinkedAt mlkemCorePipelineBytes 30 = some (.base (.movRR .r13 .rsi), 33) := rfl
  have d12 : decodeLinkedAt mlkemCorePipelineBytes 33 = some (.base (.movRR .r14 .rcx), 36) := rfl
  have d13 : decodeLinkedAt mlkemCorePipelineBytes 36 = some (.base (.movRR .rdi .r12), 39) := rfl
  have d14 : decodeLinkedAt mlkemCorePipelineBytes 39 = some (.base (.movRR .rsi .r13), 42) := rfl
  have d15 : decodeLinkedAt mlkemCorePipelineBytes 42 = some (.base (.movImm32Z .rdx 0x00000001#32), 47) := rfl
  have d16 : decodeLinkedAt mlkemCorePipelineBytes 47 = some (.base (.xorSelf32 .rcx), 49) := rfl
  have hs1 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s0 s1 :=
    .nonCall s0 s1 _ 4 rfl d0 (by rfl)
  have hs2 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s1 s2 :=
    .nonCall s1 s2 _ 10 rfl d1 (by rfl)
  have hs3 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s2 s3 :=
    .nonCall s2 s3 _ 11 rfl d2 (by rfl)
  have hs4 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s3 s4 :=
    .nonCall s3 s4 _ 13 rfl d3 (by rfl)
  have hs5 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s4 s5 :=
    .nonCall s4 s5 _ 15 rfl d4 (by rfl)
  have hs6 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s5 s6 :=
    .nonCall s5 s6 _ 17 rfl d5 (by rfl)
  have hs7 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s6 s7 :=
    .nonCall s6 s7 _ 19 rfl d6 (by rfl)
  have hs8 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s7 s8 :=
    .nonCall s7 s8 _ 20 rfl d7 (by rfl)
  have hs9 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s8 s9 :=
    .nonCall s8 s9 _ 23 rfl d8 (by rfl)
  have hs10 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s9 s10 :=
    .nonCall s9 s10 _ 27 rfl d9 (by rfl)
  have hs11 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s10 s11 :=
    .nonCall s10 s11 _ 30 rfl d10 (by rfl)
  have hs12 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s11 s12 :=
    .nonCall s11 s12 _ 33 rfl d11 (by rfl)
  have hs13 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s12 s13 :=
    .nonCall s12 s13 _ 36 rfl d12 (by rfl)
  have hs14 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s13 s14 :=
    .nonCall s13 s14 _ 39 rfl d13 (by rfl)
  have hs15 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s14 s15 :=
    .nonCall s14 s15 _ 42 rfl d14 (by rfl)
  have hs16 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s15 s16 :=
    .nonCall s15 s16 _ 47 rfl d15 (by rfl)
  have hs17 : StepRALinked mlkemCorePipelineBytes [] kemInit.readable kemInitWritable raDefaultHavoc s16 s17 :=
    .nonCall s16 s17 _ 49 rfl d16 (by rfl)
  refine ⟨s17, .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6 (.step hs7 (.step hs8 (.step hs9 (.step hs10 (.step hs11 (.step hs12 (.step hs13 (.step hs14 (.step hs15 (.step hs16 (.step hs17 (.refl s17))))))))))))))))), ?_⟩
  repeat' constructor
  all_goals first
    | (simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne]; done)
    | decide


/-- Concrete in-range ML-DSA-87 verify-pipeline entry. -/
def dsaInit : MemAbiInitState where
  rdi := 0x10000#64
  rsi := 0x20000#64
  rdx := 0x30#64
  rcx := 0x40#64
  rax0 := 0#64
  rbx0 := 0x1111#64
  rbp0 := 0x2222#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  r12_0 := 0x3333#64
  r13_0 := 0x4444#64
  r14_0 := 0x5555#64
  r15_0 := 0x6666#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := 0x80008#64
  retAddr := 0x90000#64
  mem0 := fun _ => 0
  readable := [(0x10000#64, 0x1000#64), (0x20000#64, 0x1000#64)]

def dsaWritable : List MemRange := [(0x10000#64, 0x1000#64), (0x20000#64, 0x1000#64)]


theorem mldsaVerifyPipeline_success_in_range_entry :
    ∃ s : RALinkedState,
      ExecRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc 16
        (mkInitialRAState dsaInit 4096 (fun _ => 0xA5)) s ∧
      s.halted = false ∧
      s.pc = 42 ∧
      s.callCount = 0 ∧
      s.stackDepth = 88 ∧
      s.peakStack = 88 ∧
      s.regs .rsp = 0x80008#64 - 88#64 ∧
      s.regs .rbp = 0x80008#64 - 48#64 ∧
      s.regs .rax = 0#64 ∧
      s.regs .rdi = 0x10000#64 ∧
      s.regs .rsi = 0x20000#64 ∧
      s.regs .rdx = 1#64 ∧
      s.regs .rcx = 0#64 ∧
      s.regs .r12 = 0x10000#64 ∧
      s.regs .r13 = 0x20000#64 ∧
      s.regs .r14 = 0x30#64 ∧
      s.regs .r15 = 0x40#64 ∧
      s.regs .rbx = 0x1111#64 := by
  let s0 : RALinkedState := mkInitialRAState dsaInit 4096 (fun _ => 0xA5)
  let s1 : RALinkedState := { s0 with regs := updateReg s0.regs .rsp (s0.regs Gpr.rsp - 8#64), mem := writeMem64Le s0.mem (s0.regs Gpr.rsp - 8#64) (s0.regs Gpr.rbx), pc := 1, stackDepth := 8, peakStack := 8 }
  let s2 : RALinkedState := { s1 with regs := updateReg s1.regs .rsp (s1.regs Gpr.rsp - 8#64), mem := writeMem64Le s1.mem (s1.regs Gpr.rsp - 8#64) (s1.regs Gpr.r12), pc := 3, stackDepth := 16, peakStack := 16 }
  let s3 : RALinkedState := { s2 with regs := updateReg s2.regs .rsp (s2.regs Gpr.rsp - 8#64), mem := writeMem64Le s2.mem (s2.regs Gpr.rsp - 8#64) (s2.regs Gpr.r13), pc := 5, stackDepth := 24, peakStack := 24 }
  let s4 : RALinkedState := { s3 with regs := updateReg s3.regs .rsp (s3.regs Gpr.rsp - 8#64), mem := writeMem64Le s3.mem (s3.regs Gpr.rsp - 8#64) (s3.regs Gpr.r14), pc := 7, stackDepth := 32, peakStack := 32 }
  let s5 : RALinkedState := { s4 with regs := updateReg s4.regs .rsp (s4.regs Gpr.rsp - 8#64), mem := writeMem64Le s4.mem (s4.regs Gpr.rsp - 8#64) (s4.regs Gpr.r15), pc := 9, stackDepth := 40, peakStack := 40 }
  let s6 : RALinkedState := { s5 with regs := updateReg s5.regs .rsp (s5.regs Gpr.rsp - 8#64), mem := writeMem64Le s5.mem (s5.regs Gpr.rsp - 8#64) (s5.regs Gpr.rbp), pc := 10, stackDepth := 48, peakStack := 48 }
  let s7 : RALinkedState := { s6 with regs := updateReg s6.regs .rbp (s6.regs Gpr.rsp), pc := 13 }
  let s8 : RALinkedState := { s7 with regs := updateReg s7.regs .rsp (s7.regs Gpr.rsp - BitVec.signExtend 64 0x28#8), pc := 17, stackDepth := 88, peakStack := 88 }
  let s9 : RALinkedState := { s8 with regs := updateReg s8.regs .r12 (s8.regs Gpr.rdi), pc := 20 }
  let s10 : RALinkedState := { s9 with regs := updateReg s9.regs .r13 (s9.regs Gpr.rsi), pc := 23 }
  let s11 : RALinkedState := { s10 with regs := updateReg s10.regs .r14 (s10.regs Gpr.rdx), pc := 26 }
  let s12 : RALinkedState := { s11 with regs := updateReg s11.regs .r15 (s11.regs Gpr.rcx), pc := 29 }
  let s13 : RALinkedState := { s12 with regs := updateReg s12.regs .rdi (s12.regs Gpr.r12), pc := 32 }
  let s14 : RALinkedState := { s13 with regs := updateReg s13.regs .rsi (s13.regs Gpr.r13), pc := 35 }
  let s15 : RALinkedState := { s14 with regs := updateReg s14.regs .rdx (BitVec.zeroExtend 64 1#32), pc := 40 }
  let s16 : RALinkedState := { s15 with regs := updateReg s15.regs .rcx 0#64, flags := flagsOfTest 0#64, pc := 42 }
  have d0 : decodeLinkedAt mldsaVerifyPipelineBytes 0 = some (.base (.pushReg .rbx), 1) := rfl
  have d1 : decodeLinkedAt mldsaVerifyPipelineBytes 1 = some (.base (.pushReg .r12), 3) := rfl
  have d2 : decodeLinkedAt mldsaVerifyPipelineBytes 3 = some (.base (.pushReg .r13), 5) := rfl
  have d3 : decodeLinkedAt mldsaVerifyPipelineBytes 5 = some (.base (.pushReg .r14), 7) := rfl
  have d4 : decodeLinkedAt mldsaVerifyPipelineBytes 7 = some (.base (.pushReg .r15), 9) := rfl
  have d5 : decodeLinkedAt mldsaVerifyPipelineBytes 9 = some (.base (.pushReg .rbp), 10) := rfl
  have d6 : decodeLinkedAt mldsaVerifyPipelineBytes 10 = some (.base (.movRR .rbp .rsp), 13) := rfl
  have d7 : decodeLinkedAt mldsaVerifyPipelineBytes 13 = some (.base (.aluRI8 .sub .rsp 0x28#8), 17) := rfl
  have d8 : decodeLinkedAt mldsaVerifyPipelineBytes 17 = some (.base (.movRR .r12 .rdi), 20) := rfl
  have d9 : decodeLinkedAt mldsaVerifyPipelineBytes 20 = some (.base (.movRR .r13 .rsi), 23) := rfl
  have d10 : decodeLinkedAt mldsaVerifyPipelineBytes 23 = some (.base (.movRR .r14 .rdx), 26) := rfl
  have d11 : decodeLinkedAt mldsaVerifyPipelineBytes 26 = some (.base (.movRR .r15 .rcx), 29) := rfl
  have d12 : decodeLinkedAt mldsaVerifyPipelineBytes 29 = some (.base (.movRR .rdi .r12), 32) := rfl
  have d13 : decodeLinkedAt mldsaVerifyPipelineBytes 32 = some (.base (.movRR .rsi .r13), 35) := rfl
  have d14 : decodeLinkedAt mldsaVerifyPipelineBytes 35 = some (.base (.movImm32Z .rdx 0x00000001#32), 40) := rfl
  have d15 : decodeLinkedAt mldsaVerifyPipelineBytes 40 = some (.base (.xorSelf32 .rcx), 42) := rfl
  have hs1 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s0 s1 :=
    .nonCall s0 s1 _ 1 rfl d0 (by rfl)
  have hs2 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s1 s2 :=
    .nonCall s1 s2 _ 3 rfl d1 (by rfl)
  have hs3 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s2 s3 :=
    .nonCall s2 s3 _ 5 rfl d2 (by rfl)
  have hs4 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s3 s4 :=
    .nonCall s3 s4 _ 7 rfl d3 (by rfl)
  have hs5 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s4 s5 :=
    .nonCall s4 s5 _ 9 rfl d4 (by rfl)
  have hs6 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s5 s6 :=
    .nonCall s5 s6 _ 10 rfl d5 (by rfl)
  have hs7 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s6 s7 :=
    .nonCall s6 s7 _ 13 rfl d6 (by rfl)
  have hs8 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s7 s8 :=
    .nonCall s7 s8 _ 17 rfl d7 (by rfl)
  have hs9 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s8 s9 :=
    .nonCall s8 s9 _ 20 rfl d8 (by rfl)
  have hs10 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s9 s10 :=
    .nonCall s9 s10 _ 23 rfl d9 (by rfl)
  have hs11 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s10 s11 :=
    .nonCall s10 s11 _ 26 rfl d10 (by rfl)
  have hs12 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s11 s12 :=
    .nonCall s11 s12 _ 29 rfl d11 (by rfl)
  have hs13 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s12 s13 :=
    .nonCall s12 s13 _ 32 rfl d12 (by rfl)
  have hs14 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s13 s14 :=
    .nonCall s13 s14 _ 35 rfl d13 (by rfl)
  have hs15 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s14 s15 :=
    .nonCall s14 s15 _ 40 rfl d14 (by rfl)
  have hs16 : StepRALinked mldsaVerifyPipelineBytes [] dsaInit.readable dsaInitWritable raDefaultHavoc s15 s16 :=
    .nonCall s15 s16 _ 42 rfl d15 (by rfl)
  refine ⟨s16, .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6 (.step hs7 (.step hs8 (.step hs9 (.step hs10 (.step hs11 (.step hs12 (.step hs13 (.step hs14 (.step hs15 (.step hs16 (.refl s16)))))))))))))))), ?_⟩
  repeat' constructor
  all_goals first
    | (simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mkInitialRAState, initRegVal, updateReg_eq, updateReg_ne]; done)
    | decide


/-! ============================================================================
    SECTION 4: Negative controls — the standalone success path is stuck at its
    first call, and the exported arithmetic steps are not canonical without
    input bounds the machine never checks.
    ============================================================================ -/

/-- **Standalone-image call-site deadness.** If the decoded instruction at `pc`
is `call rel32` and its base-relative displacement is negative (as it is for every
symbol executed at pc 0 in its standalone image), then *no* `StepRALinked` exists
from any state at that pc. This is why the imported module's `ExecRALinked`
statements — all of which start at pc 0 — can only ever exercise rejection paths;
the base-relative `checkCallerCallsAux` facts are not connected to an executable
success path. -/
theorem standalone_call_no_step
    (sym : List UInt8) (callees : List RALinkedCallee)
    (readable writable : List MemRange) (havoc : RAHavoc)
    (pc : Nat) (rel32 : BitVec 32) (nextPc : Nat)
    (hdec : decodeLinkedAt sym pc = some (.callRel32 rel32, nextPc))
    (hnone : applyRel32 nextPc rel32 = none)
    (st st' : RALinkedState) (hpc : st.pc = pc) :
    ¬ StepRALinked sym callees readable writable havoc st st' := by
  intro h
  cases h with
  | nonCall =>
    rename_i inst0 nextPc0 hrun0 hdec0 hstep0
    rw [hpc, hdec] at hdec0
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec0
    obtain ⟨hinst, _⟩ := hdec0
    subst hinst
    simp [stepRANonCall] at hstep0
  | callRel32 =>
    rename_i rel32' nextPc' targetOff lc fuel childPeak cPost hrun0 hdec0 halign htgt hmem hoff
      hbytes hdisj hpre hexec
    rw [hpc, hdec] at hdec0
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec0
    obtain ⟨hrel, hnext⟩ := hdec0
    cases hrel
    cases hnext
    rw [hnone] at htgt
    exact nomatch htgt

/-- The four standalone images decode their first call to a *negative* target:
the success path is dead at pc `96` (seal/open) and `49`/`42` (ML-KEM/ML-DSA). -/
theorem aeadSeal_standalone_call_none :
    applyRel32 101 0xffffea80#32 = none := rfl
theorem aeadOpen_standalone_call_none :
    applyRel32 101 0xffffe3f7#32 = none := rfl
theorem mlkem_standalone_call_none :
    applyRel32 54 0xffffdf17#32 = none := rfl
theorem mldsa_standalone_call_none :
    applyRel32 47 0xffffe530#32 = none := rfl

/-- Instantiated deadness: no linked step exists at the seal's standalone call site. -/
theorem aeadSeal_standalone_call_no_step
    (callees : List RALinkedCallee) (readable writable : List MemRange) (havoc : RAHavoc)
    (st st' : RALinkedState) (hpc : st.pc = 96) :
    ¬ StepRALinked aeadSealComposedBytes callees readable writable havoc st st' :=
  standalone_call_no_step aeadSealComposedBytes callees readable writable havoc 96
    0xffffea80#32 101 (by rfl) (by rfl) st st' hpc

/-- Instantiated deadness: no linked step exists at the open's standalone call site. -/
theorem aeadOpen_standalone_call_no_step
    (callees : List RALinkedCallee) (readable writable : List MemRange) (havoc : RAHavoc)
    (st st' : RALinkedState) (hpc : st.pc = 96) :
    ¬ StepRALinked aeadOpenComposedBytes callees readable writable havoc st st' :=
  standalone_call_no_step aeadOpenComposedBytes callees readable writable havoc 96
    0xffffe3f7#32 101 (by rfl) (by rfl) st st' hpc

/-- Instantiated deadness: no linked step exists at the ML-KEM pipeline's standalone call site. -/
theorem mlkem_standalone_call_no_step
    (callees : List RALinkedCallee) (readable writable : List MemRange) (havoc : RAHavoc)
    (st st' : RALinkedState) (hpc : st.pc = 49) :
    ¬ StepRALinked mlkemCorePipelineBytes callees readable writable havoc st st' :=
  standalone_call_no_step mlkemCorePipelineBytes callees readable writable havoc 49
    0xffffdf17#32 54 (by rfl) (by rfl) st st' hpc

/-- Instantiated deadness: no linked step exists at the ML-DSA pipeline's standalone call site. -/
theorem mldsa_standalone_call_no_step
    (callees : List RALinkedCallee) (readable writable : List MemRange) (havoc : RAHavoc)
    (st st' : RALinkedState) (hpc : st.pc = 42) :
    ¬ StepRALinked mldsaVerifyPipelineBytes callees readable writable havoc st st' :=
  standalone_call_no_step mldsaVerifyPipelineBytes callees readable writable havoc 42
    0xffffe530#32 47 (by rfl) (by rfl) st st' hpc

/-- **Base-relative resolution is real.** At the symbol's actual package base the
same displacement does resolve to the placed callee offset, which is exactly what
`checkCallerCallsAux` asserts; the executable relation would need to run at the
base (the placement library in Section 1 supplies the decoding wiring). -/
theorem aeadSeal_base_call_target :
    applyRel32 (offAeadSeal + 101) 0xffffea80#32 = some offChaCha20Block := rfl
theorem aeadOpen_base_call_target :
    applyRel32 (offAeadOpen + 101) 0xffffe3f7#32 = some offChaCha20Block := rfl
theorem mlkem_base_call_target :
    applyRel32 (offMlKemCorePipeline + 54) 0xffffdf17#32 = some offMlKem1024Ntt := rfl
theorem mldsa_base_call_target :
    applyRel32 (offMlDsaVerifyPipe + 47) 0xffffe530#32 = some offMlDsa87Ntt := rfl

/-- **The ML-KEM "modular add" is canonical only for canonical inputs.** The
machine performs a single conditional subtraction, so for arbitrary 16-bit memory
inputs the stored value is not the field element `(a+b) % 3329`. The imported
soundness theorem's hypothesis `a,b < 3329` is therefore essential; the pipeline
does not check it. -/
theorem mlkemAddMod3329_requires_canonical_inputs :
    ∃ a b : Nat, a + b - (if a + b ≥ 3329 then 3329 else 0) ≠ (a + b) % 3329 :=
  ⟨0xFFFF, 0xFFFF, by decide⟩

/-- **The ML-DSA "modular subtraction" is canonical only for canonical inputs.**
With `w ≥ q` the machine's single conditional `+q` leaves `w`, not `w % q`. -/
theorem mldsaSubModQ_requires_canonical_inputs :
    ∃ w t : Nat, w + (if w < t then 8380417 else 0) - t ≠ (w + 8380417 - t) % 8380417 :=
  ⟨8380417, 0, by decide⟩

/-- **Callee result pinning.** `StepRALinked.callRel32` takes `rax` from the
child's *actual* post-state, so without a callee model the pipeline result is not
determined by the bytes. The repository's `CalleeInterfaceHolds` is exactly the
missing hypothesis: it pins `cPost.rax` to the contract's `specRet`. -/
theorem callee_call_rax_pinned_by_interface
    (lc : RALinkedCallee) (init : MemAbiInitState) (writable : List MemRange)
    (fuel : Nat) (cPost : MemAbiPostState)
    (hI : CalleeInterfaceHolds lc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hdisj : StackMemDisjoint init.rsp0 lc.contract.calleeStackBytes init.readable writable)
    (hpre : lc.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable)
    (hexec : lc.execFn lc.calleeBytes writable fuel init = some cPost) :
    cPost.rax = lc.contract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 := by
  rcases hI with ⟨hSound, _hFrame, _hLocal⟩
  rcases hSound init writable halign hdisj hpre with
    ⟨fuel0, pk0, post0, _hf, _hpk, hex0, _hpkEq, hrax, _hmem, _hrbx, _hrbp, _hr12, _hr13,
      _hr14, _hr15, _hrsp, _hret, hdet, _hdetPk⟩
  have hEq : cPost = post0 := hdet fuel fuel0 cPost post0 hexec hex0
  rw [hEq, hrax]

/-- The concrete entry environments satisfy every in-range premise (so the four
successful-entry theorems are non-vacuous). -/
theorem success_entry_preconditions_satisfiable :
    sealInit.rdx.toNat < 2 ^ 61 ∧ sealInit.rcx.toNat < 2 ^ 61 ∧
    sealInit.rsp0.toNat % 16 = 8 ∧
    inAnyRangeSpanB (sealInit.rdi + BitVec.zeroExtend 64 0x2c#32) 4 sealWritable = true ∧
    kemInit.rdx = 1#64 ∧ kemInit.rsp0.toNat % 16 = 8 ∧
    dsaInit.rsp0.toNat % 16 = 8 := by
  decide



/-! ============================================================================
    SECTION 5: The first linked call at the real package base
    ============================================================================ -/

/-- A concrete package image with the seal symbol placed at offset `5570`
(the fixed linked prefix layout). The leading `5570` bytes are a zero stand-in:
only the placed seal slice and the call-target arithmetic are used here. A real
`libnoble_crypto.npkg` image satisfies the same `hasBytesAt` hypothesis, and the
callee's real bytes enter through the `hbytes` hypothesis of the call theorem. -/
def sealImage : List UInt8 := List.replicate 5570 (0 : UInt8) ++ aeadSealComposedBytes

theorem sealImage_hasBytes :
    hasBytesAt sealImage 5570 (encodeLinkedProg aeadSealComposedInsts) := by
  unfold hasBytesAt sealImage
  rw [aeadSeal_encode_eq_chunks]
  simp [aeadSealComposedBytes_length, List.drop_append_of_le_length]

/-- The call instruction at the seal's real base offset decodes from the placed image. -/
theorem sealImage_call_decode :
    decodeLinkedAt sealImage 5666 = some (.callRel32 0xffffea80#32, 5671) := by
  have hplacedE : sealImage.drop 5570 = encodeLinkedProg aeadSealComposedInsts ++
      sealImage.drop (5570 + (encodeLinkedProg aeadSealComposedInsts).length) := sealImage_hasBytes
  have h := decodeLinkedAt_placed_inst sealImage 5570 _ aeadSealComposedInsts
    (.callRel32 0xffffea80#32) 25 hplacedE (by rfl)
    (by unfold wfLinkedInst; trivial)
  rw [show (encodeLinkedProg (aeadSealComposedInsts.take 25)).length = 96 from rfl,
      show (encodeLinkedInst (.callRel32 0xffffea80#32)).length = 5 from rfl] at h
  simpa using h

/-- **Generic placed call step.** Given the real machine preconditions of
`StepRALinked.callRel32`, a `call rel32` decoded from the placed image takes one
linked step to the exact `applyCallPostRegs`/havoc post-state. Nothing about the
callee's behaviour is assumed beyond the step's own `execFn`/`peakStackFn` results;
its semantics must come from a `CalleeInterfaceHolds` model (see the bridge above). -/
theorem placed_call_step
    (img : List UInt8) (callees : List RALinkedCallee)
    (readable writable : List MemRange) (havoc : RAHavoc) (st : RALinkedState)
    (pc nextPc target : Nat) (rel32 : BitVec 32)
    (lc : RALinkedCallee) (fuel childPeak : Nat) (cPost : MemAbiPostState)
    (hdec : decodeLinkedAt img pc = some (.callRel32 rel32, nextPc))
    (hpc : st.pc = pc) (hrun : st.halted = false)
    (halign : (st.regs .rsp).toNat % 16 = 0)
    (htgt : applyRel32 nextPc rel32 = some target)
    (hmem : lc ∈ callees) (hoff : lc.targetOff = target)
    (hbytes : hasBytesAt img target lc.calleeBytes)
    (hdisj : StackMemDisjoint (st.regs .rsp - 8#64) lc.contract.calleeStackBytes readable writable)
    (hpre : lc.contract.precond (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx)
      (writeMem64Le st.mem (st.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) readable writable)
    (hexec : lc.execFn lc.calleeBytes writable fuel (mkCallChildInit st nextPc readable) = some cPost)
    (hpeak : lc.peakStackFn lc.calleeBytes writable fuel (mkCallChildInit st nextPc readable) = some childPeak)
    (hret : cPost.retPc = BitVec.ofNat 64 nextPc)
    (hrsp : cPost.rsp = st.regs .rsp) :
    ∃ post : RALinkedState,
      StepRALinked img callees readable writable havoc st post ∧
      post.pc = nextPc ∧ post.callCount = st.callCount + 1 ∧ post.halted = false ∧
      post.regs = applyCallPostRegs cPost (havoc.callerSaved st.callCount) ∧
      post.peakStack = Nat.max st.peakStack (st.stackDepth + 8 + childPeak) := by
  subst hpc
  refine ⟨_, .callRel32 st rel32 nextPc target lc fuel childPeak cPost hrun (by simpa using hdec)
    halign htgt hmem hoff hbytes hdisj hpre ⟨hexec, hpeak, hret, hrsp⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- **The seal's first call resolves to the placed ChaCha20 block at offset 167.**
This connects the executable relation to the base-relative call-layout theorem for
the concrete package image, which is the wiring the imported module lacks. It is a
schema: instantiate `hbytes` with the production image's real callee bytes and
`lc` with the verified `noble_chacha20_block` record; the step itself is fully
discharged here. -/
theorem aeadSeal_placed_first_call
    (callees : List RALinkedCallee) (readable writable : List MemRange)
    (havoc : RAHavoc) (st : RALinkedState)
    (lc : RALinkedCallee) (fuel childPeak : Nat) (cPost : MemAbiPostState)
    (hpc : st.pc = 5666) (hrun : st.halted = false)
    (halign : (st.regs .rsp).toNat % 16 = 0)
    (hmem : lc ∈ callees) (hoff : lc.targetOff = offChaCha20Block)
    (hbytes : hasBytesAt sealImage offChaCha20Block lc.calleeBytes)
    (hdisj : StackMemDisjoint (st.regs .rsp - 8#64) lc.contract.calleeStackBytes readable writable)
    (hpre : lc.contract.precond (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx)
      (writeMem64Le st.mem (st.regs .rsp - 8#64) (BitVec.ofNat 64 5671)) readable writable)
    (hexec : lc.execFn lc.calleeBytes writable fuel (mkCallChildInit st 5671 readable) = some cPost)
    (hpeak : lc.peakStackFn lc.calleeBytes writable fuel (mkCallChildInit st 5671 readable) = some childPeak)
    (hret : cPost.retPc = BitVec.ofNat 64 5671)
    (hrsp : cPost.rsp = st.regs .rsp) :
    ∃ post : RALinkedState,
      StepRALinked sealImage callees readable writable havoc st post ∧
      post.pc = 5671 ∧ post.callCount = st.callCount + 1 ∧
      post.regs = applyCallPostRegs cPost (havoc.callerSaved st.callCount) := by
  rcases placed_call_step sealImage callees readable writable havoc st 5666 5671 offChaCha20Block
      0xffffea80#32 lc fuel childPeak cPost sealImage_call_decode hpc hrun halign
      aeadSeal_base_call_target hmem hoff hbytes hdisj hpre hexec hpeak hret hrsp
    with ⟨post, hstep, hpc', hcc, _hh, hregs, _hpeak⟩
  exact ⟨post, hstep, hpc', hcc, hregs⟩



end NobleProtocolSuccess
/-! ============================================================================
    SECTION 5: Axiom audit (strictly ⊆ [propext, Classical.choice, Quot.sound])
    ============================================================================ -/

#print axioms NobleProtocolSuccess.encodeLinkedProg_append
#print axioms NobleProtocolSuccess.all_wfLinkedInstB_sound
#print axioms NobleProtocolSuccess.hasBytesAt_placed_inst
#print axioms NobleProtocolSuccess.decodeLinkedAt_placed_inst
#print axioms NobleProtocolSuccess.aeadSeal_success_in_range_entry_concrete
#print axioms NobleProtocolSuccess.aeadOpen_success_in_range_entry_concrete
#print axioms NobleProtocolSuccess.mlkemCorePipeline_success_in_range_entry
#print axioms NobleProtocolSuccess.mldsaVerifyPipeline_success_in_range_entry
#print axioms NobleProtocolSuccess.standalone_call_no_step
#print axioms NobleProtocolSuccess.aeadSeal_standalone_call_none
#print axioms NobleProtocolSuccess.aeadOpen_standalone_call_none
#print axioms NobleProtocolSuccess.mlkem_standalone_call_none
#print axioms NobleProtocolSuccess.mldsa_standalone_call_none
#print axioms NobleProtocolSuccess.aeadSeal_standalone_call_no_step
#print axioms NobleProtocolSuccess.aeadOpen_standalone_call_no_step
#print axioms NobleProtocolSuccess.mlkem_standalone_call_no_step
#print axioms NobleProtocolSuccess.mldsa_standalone_call_no_step
#print axioms NobleProtocolSuccess.aeadSeal_base_call_target
#print axioms NobleProtocolSuccess.aeadOpen_base_call_target
#print axioms NobleProtocolSuccess.mlkem_base_call_target
#print axioms NobleProtocolSuccess.mldsa_base_call_target
#print axioms NobleProtocolSuccess.mlkemAddMod3329_requires_canonical_inputs
#print axioms NobleProtocolSuccess.mldsaSubModQ_requires_canonical_inputs
#print axioms NobleProtocolSuccess.callee_call_rax_pinned_by_interface
#print axioms NobleProtocolSuccess.success_entry_preconditions_satisfiable
#print axioms NobleProtocolSuccess.sealImage_hasBytes
#print axioms NobleProtocolSuccess.sealImage_call_decode
#print axioms NobleProtocolSuccess.placed_call_step
#print axioms NobleProtocolSuccess.aeadSeal_placed_first_call
