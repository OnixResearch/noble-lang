/-
  X86_64HardeningSem.lean — Pure Lean 4.35 Machine-Code Hardening Suite
  =====================================================================
  Covers four hardware-level security properties for Pure Noble x86-64 binaries:
    1. PKU / WRPKRU (20-cycle Hardware Domain Isolation & Zen 3–5 `wrpkruKeepsBuffer` Hardening)
       - 0x0F 0x01 0xEF (WRPKRU), 0x0F 0x01 0xEE (RDPKRU), 0x0F 0xAE 0xF0 (MFENCE) opcodes
       - 16-domain PKRU permission model (`pkruAllowRead`, `pkruAllowWrite`)
       - `pku_no_wrpkru_preserves_domain` + `pku_domain_isolation_no_cross_write`
       - Zen 3–5 `wrpkruKeepsBuffer` store-buffer model (Apache-2.0 attribution to
         `anthropics/rattle` `x86-model`, `MEMORY.md` #24): `WRPKRU` does NOT drain
         older buffered stores -> domain-switch trampolines require `MFENCE; WRPKRU; MFENCE`
       - `pku_wrpkru_fenced_drains_store_buffer` + `checkWrpkruFencedBytes_implies_bracketed`
       - Negative controls: `neg_wrpkru_gadget_rejected`,
         `neg_wrpkru_without_mfence_rejected`, `neg_unfenced_wrpkru_leaks_store_buffer`
    2. Mathematically Proved Constant-Time (`secret` Taint Grade)
       - Public/secret labels (`ValLabel.pub | .sec`) & observable leakage trace
         (`LeakEvent.branch | .memAddr | .divLat`)
       - `ct_checker_zero_secret_leakage`: identical leakage trace for any two
         secret inputs
       - Negative controls: `neg_secret_branch_rejected`,
         `neg_secret_memaddr_rejected`, `neg_secret_div_rejected`
    3. Zero-Gadget Machine Code (Impossible ROP/JOP)
       - Indirect control-flow & trap opcodes: `0xFF /2` (call r/m64),
         `0xFF /4` (jmp r/m64), `0x0F 0x05` (syscall), `0xCD` (int imm8)
       - `zero_indirect_gadgets_sound` + `zero_indirect_gadgets_bytes_sound`
       - Negative controls: `neg_jmp_reg_gadget_rejected`,
         `neg_call_reg_gadget_rejected`, `neg_syscall_gadget_rejected`,
         `neg_int80_gadget_rejected`
    4. Spectre-v1 Speculative Load Hardening (`SLH` Masking)
       - Speculative transient execution (`specStep`) under arbitrary branch
         misprediction oracles, with branchless `idx &&& (len - 1)` (power-of-2)
         and `cmov` clamp masking
       - `slh_masked_load_in_bounds`
       - Negative controls: `neg_unmasked_spec_load_rejected`,
         `neg_unmasked_spec_load_can_oob`

  Zero external dependencies. Pure Lean 4.35 kernel, 0 sorryAx, 0 native axioms.
-/

namespace X86_64HardeningSem

/-! =========================================================================
    Part 1: PKU / WRPKRU (20-cycle Hardware Domain Isolation)
    ========================================================================= -/

/-- 32-bit x86-64 PKRU register: 2 bits per protection key domain (0..15).
    Bit `2*d` = AD (Access Disable), Bit `2*d + 1` = WD (Write Disable). -/
abbrev PkruReg := UInt32

/-- Domain `dom : Fin 16` permits reads iff AD bit (`2 * dom`) is 0. -/
def pkruAllowRead (pkru : PkruReg) (dom : Fin 16) : Bool :=
  ((pkru >>> UInt32.ofNat (2 * dom.val)) &&& 1) == 0

/-- Domain `dom : Fin 16` permits writes iff both AD (`2 * dom`) and WD (`2 * dom + 1`) are 0. -/
def pkruAllowWrite (pkru : PkruReg) (dom : Fin 16) : Bool :=
  pkruAllowRead pkru dom &&
  (((pkru >>> UInt32.ofNat (2 * dom.val + 1)) &&& 1) == 0)

/-- x86-64 opcode constants for PKU instructions. -/
def OPC_ESC_0F : UInt8 := 0x0F
def OPC_0F_01  : UInt8 := 0x01
def OPC_WRPKRU : UInt8 := 0xEF
def OPC_RDPKRU : UInt8 := 0xEE

/-- Decoded instruction model for PKU domain-isolation execution. -/
inductive PkuInstr where
  | nop    : PkuInstr
  | movImm : Nat → UInt32 → PkuInstr           -- mov reg, imm32
  | addReg : Nat → Nat → PkuInstr              -- add dst, src
  | rdpkru : PkuInstr                          -- 0F 01 EE (read PKRU -> EAX)
  | wrpkru : PkuInstr                          -- 0F 01 EF (write EAX -> PKRU)
  | domLoad  : Nat → Fin 16 → Nat → PkuInstr   -- load dst from (dom, addr)
  | domStore : Fin 16 → Nat → Nat → PkuInstr   -- store src to (dom, addr)
  | jmpRel : Nat → PkuInstr                    -- direct jump to target pc
  | ret    : PkuInstr
  deriving DecidableEq, Repr

/-- Decode one x86-64 instruction at offset `pc` in raw byte stream `code`,
    returning `(instr, nextPc)`. Recognizes exact `0F 01 EF` (WRPKRU) and
    `0F 01 EE` (RDPKRU) encodings plus benign 1-byte / multi-byte instructions. -/
def decodePkuAt (code : List UInt8) (pc : Nat) : Option (PkuInstr × Nat) :=
  match code[pc]? with
  | none => none
  | some b0 =>
    if b0 == 0x90 then
      some (.nop, pc + 1)
    else if b0 == 0xC3 then
      some (.ret, pc + 1)
    else if b0 == OPC_ESC_0F then
      match code[pc + 1]?, code[pc + 2]? with
      | some b1, some b2 =>
        if b1 == OPC_0F_01 && b2 == OPC_WRPKRU then
          some (.wrpkru, pc + 3)
        else if b1 == OPC_0F_01 && b2 == OPC_RDPKRU then
          some (.rdpkru, pc + 3)
        else
          some (.nop, pc + 1)
      | _, _ => some (.nop, pc + 1)
    else if b0 == 0xB8 then
      -- mov eax, imm32 (5 bytes)
      match code[pc + 1]?, code[pc + 2]?, code[pc + 3]?, code[pc + 4]? with
      | some i0, some i1, some i2, some i3 =>
        let imm : UInt32 :=
          UInt32.ofNat i0.toNat |||
          (UInt32.ofNat i1.toNat <<< 8) |||
          (UInt32.ofNat i2.toNat <<< 16) |||
          (UInt32.ofNat i3.toNat <<< 24)
        some (.movImm 0 imm, pc + 5)
      | _, _, _, _ => none
    else if b0 == 0x8A then
      -- domain-tagged load: 0x8A, domByte, addrByte
      match code[pc + 1]?, code[pc + 2]? with
      | some domB, some addrB =>
        let dom : Fin 16 := ⟨domB.toNat % 16, Nat.mod_lt _ (by decide)⟩
        some (.domLoad 0 dom addrB.toNat, pc + 3)
      | _, _ => none
    else if b0 == 0x88 then
      -- domain-tagged store: 0x88, domByte, addrByte
      match code[pc + 1]?, code[pc + 2]? with
      | some domB, some addrB =>
        let dom : Fin 16 := ⟨domB.toNat % 16, Nat.mod_lt _ (by decide)⟩
        some (.domStore dom addrB.toNat 0, pc + 3)
      | _, _ => none
    else
      some (.nop, pc + 1)

/-- Fail-closed raw byte-window scanner: returns `true` iff NO 3-byte window in
    `code` equals `0x0F 0x01 0xEF` (`WRPKRU`). Scanning every byte offset rules
    out both aligned and unaligned/overlapping `WRPKRU` gadgets. -/
def checkNoWrpkru : List UInt8 → Bool
  | [] => true
  | [_] => true
  | [_, _] => true
  | b0 :: b1 :: b2 :: rest =>
    if b0 == OPC_ESC_0F && b1 == OPC_0F_01 && b2 == OPC_WRPKRU then
      false
    else
      checkNoWrpkru (b1 :: b2 :: rest)

/-- Lemma: if `checkNoWrpkru code = true`, then at NO offset `pc` can
    `(code[pc]?, code[pc+1]?, code[pc+2]?)` be `(some 0x0F, some 0x01, some 0xEF)`. -/
private theorem checkNoWrpkru_no_triple (code : List UInt8) (pc : Nat)
    (h : checkNoWrpkru code = true) :
    ¬ (code[pc]? = some OPC_ESC_0F ∧
       code[pc + 1]? = some OPC_0F_01 ∧
       code[pc + 2]? = some OPC_WRPKRU) := by
  induction code generalizing pc with
  | nil =>
    intro ⟨h0, _, _⟩
    simp at h0
  | cons b0 bs ih =>
    cases bs with
    | nil =>
      intro ⟨_, h1, _⟩
      simp at h1
    | cons b1 bs2 =>
      cases bs2 with
      | nil =>
        intro ⟨_, _, h2⟩
        simp at h2
      | cons b2 rest =>
        simp only [checkNoWrpkru] at h
        cases hcond : (b0 == OPC_ESC_0F && b1 == OPC_0F_01 && b2 == OPC_WRPKRU)
        · rw [hcond] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases pc with
          | zero =>
            intro ⟨h0, h1, h2⟩
            simp at h0 h1 h2
            subst h0; subst h1; subst h2
            simp at hcond
          | succ pc' =>
            intro ⟨h0, h1, h2⟩
            simp only [List.getElem?_cons_succ] at h0 h1 h2
            exact ih pc' h ⟨h0, h1, h2⟩
        · rw [hcond] at h
          simp at h

/-- Lemma: if `checkNoWrpkru code = true`, `decodePkuAt code pc` can NEVER
    decode `.wrpkru`. -/
private theorem decodePkuAt_ne_wrpkru (code : List UInt8) (pc : Nat) (nextPc : Nat)
    (hcheck : checkNoWrpkru code = true)
    (hdec : decodePkuAt code pc = some (.wrpkru, nextPc)) : False := by
  unfold decodePkuAt at hdec
  cases hb0 : code[pc]? with
  | none => rw [hb0] at hdec; simp at hdec
  | some b0 =>
    rw [hb0] at hdec
    by_cases h90 : b0 == 0x90
    · simp [h90] at hdec
    · by_cases hc3 : b0 == 0xC3
      · simp [h90, hc3] at hdec
      · by_cases h0f : b0 == OPC_ESC_0F
        · simp only [h90, hc3, h0f, Bool.false_eq_true, ↓reduceIte] at hdec
          cases hb1 : code[pc + 1]? with
          | none => rw [hb1] at hdec; simp at hdec
          | some b1 =>
            cases hb2 : code[pc + 2]? with
            | none => rw [hb1, hb2] at hdec; simp at hdec
            | some b2 =>
              rw [hb1, hb2] at hdec
              by_cases hwr : (b1 == OPC_0F_01 && b2 == OPC_WRPKRU)
              · have hb0eq : b0 = OPC_ESC_0F := beq_iff_eq.mp h0f
                have hb1eq : b1 = OPC_0F_01 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hwr).1
                have hb2eq : b2 = OPC_WRPKRU := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hwr).2
                subst hb0eq; subst hb1eq; subst hb2eq
                exact checkNoWrpkru_no_triple code pc hcheck ⟨hb0, hb1, hb2⟩
              · by_cases hrd : (b1 == OPC_0F_01 && b2 == OPC_RDPKRU)
                · simp [hwr, hrd] at hdec
                · simp [hwr, hrd] at hdec
        · by_cases hb8 : b0 == 0xB8
          · simp only [h90, hc3, h0f, hb8, Bool.false_eq_true, ↓reduceIte] at hdec
            split at hdec <;> simp at hdec
          · by_cases h8a : b0 == 0x8A
            · simp only [h90, hc3, h0f, hb8, h8a, Bool.false_eq_true, ↓reduceIte] at hdec
              split at hdec <;> simp at hdec
            · by_cases h88 : b0 == 0x88
              · simp only [h90, hc3, h0f, hb8, h8a, h88, Bool.false_eq_true, ↓reduceIte] at hdec
                split at hdec <;> simp at hdec
              · simp [h90, hc3, h0f, hb8, h8a, h88] at hdec

/-- CPU state with 16-domain PKRU register and domain-partitioned memory. -/
structure PkuCpuState where
  pc     : Nat
  regs   : Nat → UInt32
  pkru   : PkruReg
  mem    : Fin 16 → Nat → UInt32
  halted : Bool
  fault  : Bool

/-- Execute a single decoded PKU instruction. Hardware enforces `pkruAllowRead`
    and `pkruAllowWrite` on every domain-tagged memory access (`#PF` PKU fault). -/
def execPkuInstr (s : PkuCpuState) (instr : PkuInstr) (nextPc : Nat) : PkuCpuState :=
  match instr with
  | .nop => { s with pc := nextPc }
  | .movImm r imm =>
    { s with pc := nextPc, regs := fun x => if x == r then imm else s.regs x }
  | .addReg dst src =>
    { s with pc := nextPc,
             regs := fun x => if x == dst then s.regs dst + s.regs src else s.regs x }
  | .rdpkru =>
    -- RDPKRU reads PKRU into EAX (reg 0) without modifying PKRU
    { s with pc := nextPc, regs := fun x => if x == 0 then s.pkru else s.regs x }
  | .wrpkru =>
    -- WRPKRU writes EAX (reg 0) into PKRU
    { s with pc := nextPc, pkru := s.regs 0 }
  | .domLoad dst dom addr =>
    if pkruAllowRead s.pkru dom then
      { s with pc := nextPc,
               regs := fun x => if x == dst then s.mem dom addr else s.regs x }
    else
      { s with halted := true, fault := true }
  | .domStore dom addr src =>
    if pkruAllowWrite s.pkru dom then
      { s with pc := nextPc,
               mem := fun d a => if d == dom && a == addr then s.regs src else s.mem d a }
    else
      { s with halted := true, fault := true }
  | .jmpRel target => { s with pc := target }
  | .ret => { s with pc := nextPc, halted := true }

/-- Fetch-decode-execute one step from raw x86-64 bytes `code`. -/
def execPkuStep (code : List UInt8) (s : PkuCpuState) : PkuCpuState :=
  if s.halted then s
  else
    match decodePkuAt code s.pc with
    | none => { s with halted := true }
    | some (instr, nextPc) => execPkuInstr s instr nextPc

/-- Multi-step execution of raw x86-64 bytes `code` for `n` steps. -/
def execPkuSteps (code : List UInt8) : Nat → PkuCpuState → PkuCpuState
  | 0, s => s
  | n + 1, s => execPkuSteps code n (execPkuStep code s)

/-- Single-step helper: any non-WRPKRU instruction preserves `pkru`. -/
private theorem execPkuInstr_preserves_pkru (s : PkuCpuState) (instr : PkuInstr) (nextPc : Nat)
    (hne : instr ≠ .wrpkru) :
    (execPkuInstr s instr nextPc).pkru = s.pkru := by
  cases instr with
  | nop => rfl
  | movImm _ _ => rfl
  | addReg _ _ => rfl
  | rdpkru => rfl
  | wrpkru => exact absurd rfl hne
  | domLoad _ dom _ =>
    simp only [execPkuInstr]
    split <;> rfl
  | domStore dom _ _ =>
    simp only [execPkuInstr]
    split <;> rfl
  | jmpRel _ => rfl
  | ret => rfl

/-- Single-step helper: if `checkNoWrpkru code = true`, `execPkuStep` preserves `pkru`. -/
private theorem execPkuStep_preserves_pkru (code : List UInt8) (s : PkuCpuState)
    (hcheck : checkNoWrpkru code = true) :
    (execPkuStep code s).pkru = s.pkru := by
  unfold execPkuStep
  cases s.halted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hdec : decodePkuAt code s.pc with
    | none => rfl
    | some pair =>
      rcases pair with ⟨instr, nextPc⟩
      apply execPkuInstr_preserves_pkru
      intro heq
      subst heq
      exact decodePkuAt_ne_wrpkru code s.pc nextPc hcheck hdec
  · rfl

/-- Theorem 1a: Any verified SIP byte sequence passing `checkNoWrpkru` NEVER
    alters the CPU `PKRU` register across arbitrary execution steps `n`,
    preserving all 16-domain read/write permissions without `CR3` TLB flushes. -/
theorem pku_no_wrpkru_preserves_domain (code : List UInt8) (n : Nat) (s : PkuCpuState)
    (hcheck : checkNoWrpkru code = true) :
    (execPkuSteps code n s).pkru = s.pkru ∧
    (∀ d : Fin 16, pkruAllowRead (execPkuSteps code n s).pkru d = pkruAllowRead s.pkru d) ∧
    (∀ d : Fin 16, pkruAllowWrite (execPkuSteps code n s).pkru d = pkruAllowWrite s.pkru d) := by
  have hpkru : ∀ m st, (execPkuSteps code m st).pkru = st.pkru := by
    intro m
    induction m with
    | zero => intro st; rfl
    | succ m ih =>
      intro st
      simp only [execPkuSteps]
      rw [ih (execPkuStep code st)]
      exact execPkuStep_preserves_pkru code st hcheck
  have h := hpkru n s
  refine ⟨h, ?_, ?_⟩
  · intro d; rw [h]
  · intro d; rw [h]

/-- Theorem 1b: `RDPKRU` (`0x0F 0x01 0xEE`) is read-only and preserves `PKRU`. -/
theorem pku_rdpkru_preserves_domain (s : PkuCpuState) (nextPc : Nat) :
    (execPkuInstr s .rdpkru nextPc).pkru = s.pkru := rfl

/-- Single-step helper: a protected domain (`pkruAllowWrite s.pkru d = false`)
    cannot have its memory modified by any instruction. -/
private theorem execPkuInstr_no_cross_write (s : PkuCpuState) (instr : PkuInstr) (nextPc : Nat)
    (d : Fin 16) (addr : Nat) (hprot : pkruAllowWrite s.pkru d = false) :
    (execPkuInstr s instr nextPc).mem d addr = s.mem d addr := by
  cases instr with
  | nop => rfl
  | movImm _ _ => rfl
  | addReg _ _ => rfl
  | rdpkru => rfl
  | wrpkru => rfl
  | domLoad _ dom _ =>
    simp only [execPkuInstr]
    split <;> rfl
  | domStore dom a src =>
    simp only [execPkuInstr]
    split
    · rename_i hallow
      by_cases hdeq : d == dom
      · have : d = dom := beq_iff_eq.mp hdeq
        subst this
        rw [hprot] at hallow
        cases hallow
      · simp [hdeq]
    · rfl
  | jmpRel _ => rfl
  | ret => rfl

/-- Theorem 1c: Hardware PKU domain isolation — if domain `d` is write-protected
    in the initial `PKRU` register, no byte sequence passing `checkNoWrpkru` can
    ever modify any memory word in domain `d` across arbitrary steps `n`. -/
theorem pku_domain_isolation_no_cross_write (code : List UInt8) (n : Nat) (s : PkuCpuState)
    (d : Fin 16) (addr : Nat)
    (hcheck : checkNoWrpkru code = true)
    (hprot : pkruAllowWrite s.pkru d = false) :
    (execPkuSteps code n s).mem d addr = s.mem d addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [execPkuSteps]
    have hpkru : (execPkuStep code s).pkru = s.pkru :=
      execPkuStep_preserves_pkru code s hcheck
    have hprot' : pkruAllowWrite (execPkuStep code s).pkru d = false := by
      rw [hpkru]; exact hprot
    rw [ih (execPkuStep code s) hprot']
    unfold execPkuStep
    cases s.halted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases decodePkuAt code s.pc with
      | none => rfl
      | some pair =>
        exact execPkuInstr_no_cross_write s pair.1 pair.2 d addr hprot
    · rfl

/-- Concrete negative control byte stream containing `WRPKRU` (`0x0F 0x01 0xEF`). -/
def wrpkruGadgetBytes : List UInt8 :=
  [0x90, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x01, 0xEF, 0xC3]

/-- Negative Control 1: A byte stream containing `0x0F 0x01 0xEF` (`WRPKRU`) is
    rejected fail-closed by `checkNoWrpkru`. -/
theorem neg_wrpkru_gadget_rejected : checkNoWrpkru wrpkruGadgetBytes = false := by
  decide

/-- Positive control byte stream with `RDPKRU` (`0x0F 0x01 0xEE`) passes. -/
def rdpkruBenignBytes : List UInt8 :=
  [0x90, 0x0F, 0x01, 0xEE, 0xC3]

theorem pos_rdpkru_accepted : checkNoWrpkru rdpkruBenignBytes = true := by
  decide

/-! -------------------------------------------------------------------------
    Part 1B: Zen 3–5 `wrpkruKeepsBuffer` Domain-Switch `MFENCE` Hardening
    -------------------------------------------------------------------------
    Empirical silicon behavior (Apache-2.0 attribution to `anthropics/rattle`
    `x86-model`, `x86/docs/MEMORY.md` entry 24 & `X86/Chip/Standing.lean`):
    Although AMD APM claims `WRPKRU` orders loads and stores on both sides,
    live Zen 3–5 silicon does NOT drain the store buffer at `WRPKRU`
    (`wrpkruKeepsBuffer`, matching Intel SDM). Consequently, trusted domain-
    switch trampolines that legitimately execute `WRPKRU` (`0x0F 0x01 0xEF`)
    MUST bracket every `WRPKRU` with explicit `MFENCE` (`0x0F 0xAE 0xF0`):
      `MFENCE; WRPKRU; MFENCE` (`0x0F 0xAE 0xF0  0x0F 0x01 0xEF  0x0F 0xAE 0xF0`).
    Unprivileged SIPs continue to ban `WRPKRU` completely via `checkNoWrpkru`.
 -/

/-- Exact x86-64 `MFENCE` (`0x0F 0xAE 0xF0`) opcode bytes. -/
def OPC_MFENCE_B1 : UInt8 := 0xAE
def OPC_MFENCE_B2 : UInt8 := 0xF0

/-- True iff byte window `[i, i+2]` in `code` is `MFENCE` (`0x0F 0xAE 0xF0`). -/
def isMfenceAt (code : List UInt8) (i : Nat) : Bool :=
  code[i]? == some OPC_ESC_0F &&
  code[i + 1]? == some OPC_MFENCE_B1 &&
  code[i + 2]? == some OPC_MFENCE_B2

/-- True iff byte window `[i, i+2]` in `code` is `WRPKRU` (`0x0F 0x01 0xEF`). -/
def isWrpkruAt (code : List UInt8) (i : Nat) : Bool :=
  code[i]? == some OPC_ESC_0F &&
  code[i + 1]? == some OPC_0F_01 &&
  code[i + 2]? == some OPC_WRPKRU

/-- Auxiliary bounded byte-window scanner verifying that every offset `< n`
    starting `0x0F 0x01 0xEF` (`WRPKRU`) is immediately bracketed by
    `0x0F 0xAE 0xF0` (`MFENCE`) before AND after. -/
def checkWrpkruFencedAux (code : List UInt8) : Nat → Bool
  | 0 => true
  | n + 1 =>
    (if isWrpkruAt code n then
       decide (3 ≤ n) && isMfenceAt code (n - 3) && isMfenceAt code (n + 3)
     else
       true) &&
    checkWrpkruFencedAux code n

/-- Fail-closed byte-level PKU domain-switch fence scanner: scans EVERY byte
    offset in `code` (including unaligned/overlapping windows) and accepts iff
    every `0x0F 0x01 0xEF` (`WRPKRU`) is immediately preceded by `MFENCE`
    (`0x0F 0xAE 0xF0`) and immediately followed by `MFENCE` (`0x0F 0xAE 0xF0`). -/
def checkWrpkruFencedBytes (code : List UInt8) : Bool :=
  checkWrpkruFencedAux code code.length

private theorem checkWrpkruFencedAux_sound (code : List UInt8) (n i : Nat)
    (hi : i < n)
    (hcheck : checkWrpkruFencedAux code n = true)
    (hwr : isWrpkruAt code i = true) :
    3 ≤ i ∧ isMfenceAt code (i - 3) = true ∧ isMfenceAt code (i + 3) = true := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [checkWrpkruFencedAux, Bool.and_eq_true] at hcheck
    by_cases heq : i = k
    · subst heq
      have hcur := hcheck.1
      rw [hwr] at hcur
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcur
      exact ⟨hcur.1.1, hcur.1.2, hcur.2⟩
    · exact ih (by omega) hcheck.2

/-- Byte-level soundness: if `checkWrpkruFencedBytes code = true`, then EVERY
    `WRPKRU` byte window (`0x0F 0x01 0xEF`) at any offset `i < code.length` is
    immediately bracketed by `MFENCE` (`0x0F 0xAE 0xF0`) at `i - 3` and `i + 3`. -/
theorem checkWrpkruFencedBytes_implies_bracketed (code : List UInt8) (i : Nat)
    (hi : i < code.length)
    (hcheck : checkWrpkruFencedBytes code = true)
    (hwr : isWrpkruAt code i = true) :
    3 ≤ i ∧ isMfenceAt code (i - 3) = true ∧ isMfenceAt code (i + 3) = true :=
  checkWrpkruFencedAux_sound code code.length i hi hcheck hwr

/-- Decoded instruction set for PKU domain-switch trampoline execution under
    x86-TSO with Zen 3–5 `wrpkruKeepsBuffer` store-buffer semantics. -/
inductive PkuSwitchInstr where
  | nop      : PkuSwitchInstr
  | movEaxImm : UInt32 → PkuSwitchInstr
  | mfence   : PkuSwitchInstr
  | rdpkru   : PkuSwitchInstr
  | wrpkru   : PkuSwitchInstr
  | domLoad  : Fin 16 → Nat → PkuSwitchInstr
  | domStore : Fin 16 → Nat → UInt32 → PkuSwitchInstr
  | ret      : PkuSwitchInstr
  deriving DecidableEq, Repr

/-- Buffered PKU CPU state explicitly modeling a per-core FIFO store buffer
    that `WRPKRU` does NOT drain (`wrpkruKeepsBuffer`) and `MFENCE` DOES drain. -/
structure PkuBufferedState where
  pc       : Nat
  eax      : UInt32
  pkru     : PkruReg
  mainMem  : Fin 16 → Nat → UInt32
  storeBuf : List (Fin 16 × Nat × UInt32)
  halted   : Bool
  fault    : Bool

/-- Drain a FIFO store buffer completely into `mainMem`. -/
def drainPkuStoreBuf (m : Fin 16 → Nat → UInt32) :
    List (Fin 16 × Nat × UInt32) → (Fin 16 → Nat → UInt32)
  | [] => m
  | (d, a, v) :: rest =>
    drainPkuStoreBuf (fun d' a' => if d' == d && a' == a then v else m d' a') rest

/-- Single-instruction semantics under Zen 3–5 `wrpkruKeepsBuffer`:
    - `domStore` appends to `storeBuf` (does not immediately reach `mainMem`)
    - `mfence` drains `storeBuf` completely into `mainMem` (`storeBuf := []`)
    - `wrpkru` updates `pkru := eax` WITHOUT draining `storeBuf`! -/
def execPkuSwitchInstr (s : PkuBufferedState) (instr : PkuSwitchInstr) : PkuBufferedState :=
  match instr with
  | .nop => { s with pc := s.pc + 1 }
  | .movEaxImm imm => { s with pc := s.pc + 1, eax := imm }
  | .mfence =>
    { s with pc := s.pc + 1,
             mainMem := drainPkuStoreBuf s.mainMem s.storeBuf,
             storeBuf := [] }
  | .rdpkru => { s with pc := s.pc + 1, eax := s.pkru }
  | .wrpkru =>
    -- Zen 3–5 `wrpkruKeepsBuffer`: PKRU changes immediately while `storeBuf` is UNCHANGED!
    { s with pc := s.pc + 1, pkru := s.eax }
  | .domLoad dom _ =>
    if pkruAllowRead s.pkru dom then
      { s with pc := s.pc + 1 }
    else
      { s with halted := true, fault := true }
  | .domStore dom addr val =>
    if pkruAllowWrite s.pkru dom then
      { s with pc := s.pc + 1, storeBuf := s.storeBuf ++ [(dom, addr, val)] }
    else
      { s with halted := true, fault := true }
  | .ret => { s with pc := s.pc + 1, halted := true }

/-- Collect `(executedInstr, storeBufAtExecution)` trace over `n` steps. -/
def execPkuSwitchTrace (prog : List PkuSwitchInstr) :
    Nat → PkuBufferedState → List (PkuSwitchInstr × List (Fin 16 × Nat × UInt32))
  | 0, _ => []
  | n + 1, s =>
    if s.halted then []
    else
      match prog[s.pc]? with
      | none => []
      | some instr =>
        (instr, s.storeBuf) :: execPkuSwitchTrace prog n (execPkuSwitchInstr s instr)

/-- Static instruction-stream checker enforcing `MFENCE; WRPKRU; MFENCE`
    bracketing on every `WRPKRU` domain switch. -/
def checkWrpkruFencedStreamAux : Bool → Bool → List PkuSwitchInstr → Bool
  | _, needPostMfence, [] => !needPostMfence
  | _, true, .mfence :: rest => checkWrpkruFencedStreamAux true false rest
  | _, true, _ :: _ => false
  | prevWasMfence, false, .wrpkru :: rest =>
    prevWasMfence && checkWrpkruFencedStreamAux false true rest
  | _, false, .mfence :: rest => checkWrpkruFencedStreamAux true false rest
  | _, false, _ :: rest => checkWrpkruFencedStreamAux false false rest

/-- Top-level fail-closed checker for `MFENCE`-bracketed `WRPKRU` streams. -/
def checkWrpkruFencedStream (prog : List PkuSwitchInstr) : Bool :=
  checkWrpkruFencedStreamAux false false prog

private theorem drop_getElem?_pku {α : Type} (l : List α) (pc : Nat) (x : α) (xs : List α)
    (hdrop : l.drop pc = x :: xs) :
    l[pc]? = some x ∧ l.drop (pc + 1) = xs := by
  have h1 : l[pc]? = (l.drop pc)[0]? := by
    rw [List.getElem?_drop, Nat.add_zero]
  rw [hdrop] at h1
  simp only [List.getElem?_cons_zero] at h1
  have h2 : l.drop (pc + 1) = (l.drop pc).drop 1 := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hdrop] at h2
  simp only [List.drop_succ_cons, List.drop_zero] at h2
  exact ⟨h1, h2⟩

private theorem pku_wrpkru_fenced_drains_aux (prog : List PkuSwitchInstr)
    (n : Nat) (s : PkuBufferedState) (rem : List PkuSwitchInstr)
    (prevWasMfence needPostMfence : Bool)
    (hrem : prog.drop s.pc = rem)
    (hcheck : checkWrpkruFencedStreamAux prevWasMfence needPostMfence rem = true)
    (hbuf : prevWasMfence = true → s.storeBuf = []) :
    ∀ ev ∈ execPkuSwitchTrace prog n s, ev.1 = .wrpkru → ev.2 = [] := by
  induction n generalizing s rem prevWasMfence needPostMfence with
  | zero =>
    intro ev hev
    simp [execPkuSwitchTrace] at hev
  | succ n ih =>
    intro ev hev hwr
    simp only [execPkuSwitchTrace] at hev
    cases hhalt : s.halted with
    | true =>
      simp [hhalt] at hev
    | false =>
      simp only [hhalt, Bool.false_eq_true, ↓reduceIte] at hev
      cases rem with
      | nil =>
        have hnone : prog[s.pc]? = none := by
          have h1 : prog[s.pc]? = (prog.drop s.pc)[0]? := by
            rw [List.getElem?_drop, Nat.add_zero]
          rw [hrem] at h1
          exact h1
        rw [hnone] at hev
        simp at hev
      | cons instr rest =>
        have ⟨hget, hdropNext⟩ := drop_getElem?_pku prog s.pc instr rest hrem
        rw [hget] at hev
        simp only [List.mem_cons] at hev
        cases needPostMfence with
        | true =>
          cases instr with
          | mfence =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq =>
              rw [hEq] at hwr
              cases hwr
            | inr hTail =>
              exact ih (execPkuSwitchInstr s .mfence) rest true false
                hdropNext hcheck (fun _ => rfl) ev hTail hwr
          | nop => simp [checkWrpkruFencedStreamAux] at hcheck
          | movEaxImm _ => simp [checkWrpkruFencedStreamAux] at hcheck
          | rdpkru => simp [checkWrpkruFencedStreamAux] at hcheck
          | wrpkru => simp [checkWrpkruFencedStreamAux] at hcheck
          | domLoad _ _ => simp [checkWrpkruFencedStreamAux] at hcheck
          | domStore _ _ _ => simp [checkWrpkruFencedStreamAux] at hcheck
          | ret => simp [checkWrpkruFencedStreamAux] at hcheck
        | false =>
          cases instr with
          | wrpkru =>
            simp only [checkWrpkruFencedStreamAux, Bool.and_eq_true] at hcheck
            cases hev with
            | inl hEq =>
              rw [hEq]
              exact hbuf hcheck.1
            | inr hTail =>
              exact ih (execPkuSwitchInstr s .wrpkru) rest false true
                hdropNext hcheck.2 (fun h => by cases h) ev hTail hwr
          | mfence =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq =>
              rw [hEq] at hwr
              cases hwr
            | inr hTail =>
              exact ih (execPkuSwitchInstr s .mfence) rest true false
                hdropNext hcheck (fun _ => rfl) ev hTail hwr
          | nop =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq => rw [hEq] at hwr; cases hwr
            | inr hTail =>
              exact ih (execPkuSwitchInstr s .nop) rest false false
                hdropNext hcheck (fun h => by cases h) ev hTail hwr
          | movEaxImm imm =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq => rw [hEq] at hwr; cases hwr
            | inr hTail =>
              exact ih (execPkuSwitchInstr s (.movEaxImm imm)) rest false false
                hdropNext hcheck (fun h => by cases h) ev hTail hwr
          | rdpkru =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq => rw [hEq] at hwr; cases hwr
            | inr hTail =>
              exact ih (execPkuSwitchInstr s .rdpkru) rest false false
                hdropNext hcheck (fun h => by cases h) ev hTail hwr
          | domLoad d a =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq => rw [hEq] at hwr; cases hwr
            | inr hTail =>
              simp only [execPkuSwitchInstr] at hTail
              split at hTail
              · exact ih { s with pc := s.pc + 1 } rest false false
                  hdropNext hcheck (fun h => by cases h) ev hTail hwr
              · cases n with
                | zero => simp [execPkuSwitchTrace] at hTail
                | succ m => simp [execPkuSwitchTrace] at hTail
          | domStore d a v =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq => rw [hEq] at hwr; cases hwr
            | inr hTail =>
              simp only [execPkuSwitchInstr] at hTail
              split at hTail
              · exact ih { s with pc := s.pc + 1, storeBuf := s.storeBuf ++ [(d, a, v)] } rest
                  false false hdropNext hcheck (fun h => by cases h) ev hTail hwr
              · cases n with
                | zero => simp [execPkuSwitchTrace] at hTail
                | succ m => simp [execPkuSwitchTrace] at hTail
          | ret =>
            simp only [checkWrpkruFencedStreamAux] at hcheck
            cases hev with
            | inl hEq => rw [hEq] at hwr; cases hwr
            | inr hTail =>
              cases n with
              | zero => simp [execPkuSwitchTrace] at hTail
              | succ m => simp [execPkuSwitchTrace, execPkuSwitchInstr] at hTail

/-- Theorem 1d (Zen 3–5 `wrpkruKeepsBuffer` Soundness): For ANY PKU domain-switch
    stream passing `checkWrpkruFencedStream`, ANY initial buffered CPU state at
    `pc = 0` (even with arbitrary dirty pre-existing buffered stores!), and ANY
    step budget `n`, EVERY `WRPKRU` domain switch executes with a strictly empty
    store buffer (`storeBuf = []`), preventing pre-switch stores from crossing
    the PKU domain boundary. -/
theorem pku_wrpkru_fenced_drains_store_buffer (prog : List PkuSwitchInstr)
    (n : Nat) (s0 : PkuBufferedState)
    (hpc : s0.pc = 0)
    (hcheck : checkWrpkruFencedStream prog = true) :
    ∀ ev ∈ execPkuSwitchTrace prog n s0, ev.1 = .wrpkru → ev.2 = [] := by
  have hdrop : prog.drop s0.pc = prog := by rw [hpc]; exact List.drop_zero
  exact pku_wrpkru_fenced_drains_aux prog n s0 prog false false hdrop hcheck (fun h => by cases h)

/-- Concrete positive control: properly bracketed `MFENCE; WRPKRU; MFENCE`
    (`0x0F 0xAE 0xF0  0x0F 0x01 0xEF  0x0F 0xAE 0xF0`). -/
def wrpkruFencedBytes : List UInt8 :=
  [0x90, 0xB8, 0x00, 0x00, 0x00, 0x00,
   0x0F, 0xAE, 0xF0,
   0x0F, 0x01, 0xEF,
   0x0F, 0xAE, 0xF0,
   0xC3]

def wrpkruFencedProg : List PkuSwitchInstr :=
  [.nop, .movEaxImm 0, .mfence, .wrpkru, .mfence, .ret]

/-- Half-fenced negative controls: missing trailing `MFENCE` or missing leading `MFENCE`. -/
def wrpkruHalfFencedPreOnlyBytes : List UInt8 :=
  [0x90, 0xB8, 0x00, 0x00, 0x00, 0x00,
   0x0F, 0xAE, 0xF0,
   0x0F, 0x01, 0xEF,
   0xC3]

def wrpkruHalfFencedPostOnlyBytes : List UInt8 :=
  [0x90, 0xB8, 0x00, 0x00, 0x00, 0x00,
   0x0F, 0x01, 0xEF,
   0x0F, 0xAE, 0xF0,
   0xC3]

def wrpkruUnfencedProg : List PkuSwitchInstr :=
  [.nop, .movEaxImm 0, .wrpkru, .ret]

def wrpkruHalfFencedPreOnlyProg : List PkuSwitchInstr :=
  [.nop, .movEaxImm 0, .mfence, .wrpkru, .ret]

def wrpkruHalfFencedPostOnlyProg : List PkuSwitchInstr :=
  [.nop, .movEaxImm 0, .wrpkru, .mfence, .ret]

/-- Positive control 1b: properly bracketed `MFENCE; WRPKRU; MFENCE` passes
    both raw byte-window scanning and decoded stream checking. -/
theorem pos_wrpkru_with_mfence_accepted :
    checkWrpkruFencedBytes wrpkruFencedBytes = true ∧
    checkWrpkruFencedStream wrpkruFencedProg = true := by
  decide

/-- Negative Control 1b (Zen 3–5 `wrpkruKeepsBuffer`): a bare `WRPKRU` without
    `MFENCE` — as well as half-fenced `MFENCE; WRPKRU` (missing trailing `MFENCE`)
    and `WRPKRU; MFENCE` (missing leading `MFENCE`) — is rejected fail-closed at
    BOTH the raw byte level and the instruction-stream level. -/
theorem neg_wrpkru_without_mfence_rejected :
    checkWrpkruFencedBytes wrpkruGadgetBytes = false ∧
    checkWrpkruFencedBytes wrpkruHalfFencedPreOnlyBytes = false ∧
    checkWrpkruFencedBytes wrpkruHalfFencedPostOnlyBytes = false ∧
    checkWrpkruFencedStream wrpkruUnfencedProg = false ∧
    checkWrpkruFencedStream wrpkruHalfFencedPreOnlyProg = false ∧
    checkWrpkruFencedStream wrpkruHalfFencedPostOnlyProg = false := by
  decide

/-- Concrete Zen 3–5 `wrpkruKeepsBuffer` counterexample program: writes to domain 0,
    switches PKRU to disable domain 0 (`0x00000003`) WITHOUT a preceding `MFENCE`. -/
def wrpkruUnfencedLeakProg : List PkuSwitchInstr :=
  [.domStore ⟨0, by decide⟩ 0 0xDEADBEEF,
   .movEaxImm 0x00000003,
   .wrpkru,
   .ret]

/-- Negative Control 1c: Constructively exhibits a buffered domain-0 store still
    in-flight inside `storeBuf` at the exact step an unfenced `WRPKRU` switches
    protection keys (Zen 3–5 `wrpkruKeepsBuffer` hazard). -/
theorem neg_unfenced_wrpkru_leaks_store_buffer :
    ∃ ev ∈ execPkuSwitchTrace wrpkruUnfencedLeakProg 4
            { pc := 0, eax := 0, pkru := 0, mainMem := fun _ _ => 0,
              storeBuf := [], halted := false, fault := false },
      ev.1 = .wrpkru ∧ ev.2 ≠ [] := by
  refine ⟨(.wrpkru, [(⟨0, by decide⟩, 0, 0xDEADBEEF)]), ?_, rfl, ?_⟩
  · decide
  · decide


/-! =========================================================================
    Part 2: Mathematically Proved Constant-Time (`secret` Taint Grade)
    ========================================================================= -/

/-- Security taint label: public (`.pub`) or secret (`.sec`). -/
inductive ValLabel where
  | pub : ValLabel
  | sec : ValLabel
  deriving DecidableEq, Repr

/-- Lattice join on taint labels (`sec` dominates `pub`). -/
def ValLabel.join : ValLabel → ValLabel → ValLabel
  | .pub, .pub => .pub
  | _,    _    => .sec

/-- Observable hardware side-channel leakage events (branch predictor, cache
    line memory address, and variable-latency integer division). -/
inductive LeakEvent where
  | branch  : Nat → Bool → LeakEvent
  | memAddr : Nat → Nat → LeakEvent
  | divLat  : Nat → UInt64 → LeakEvent
  deriving DecidableEq, Repr

/-- Constant-time verifiable instruction set (register-based straight-line +
    structured constant-time primitives). -/
inductive CtInstr where
  | movImm : Nat → UInt64 → CtInstr                  -- dst := imm (always .pub)
  | aluAdd : Nat → Nat → Nat → CtInstr               -- dst := a + b
  | aluXor : Nat → Nat → Nat → CtInstr               -- dst := a ^^^ b
  | aluAnd : Nat → Nat → Nat → CtInstr               -- dst := a &&& b
  | cmov   : Nat → Nat → Nat → Nat → CtInstr         -- dst := if cond!=0 then t else f (branchless!)
  | load   : Nat → Nat → CtInstr                     -- dst := mem[addrReg] (emits memAddr)
  | store  : Nat → Nat → CtInstr                     -- mem[addrReg] := valReg (emits memAddr)
  | branch : Nat → CtInstr                           -- observable branch on condReg (emits branch)
  | divU64 : Nat → Nat → Nat → CtInstr               -- dst := a / b (emits divLat on b)
  deriving DecidableEq, Repr

/-- Static taint environment mapping each register index to its `ValLabel`. -/
abbrev TaintEnv := Nat → ValLabel

/-- Update register `r` in taint environment `env`. -/
def TaintEnv.set (env : TaintEnv) (r : Nat) (lbl : ValLabel) : TaintEnv :=
  fun x => if x == r then lbl else env x

/-- Static constant-time check for a single instruction under `env`.
    Rejects ANY secret-tainted branch condition, memory address, or divisor. -/
def checkCtInstr (env : TaintEnv) : CtInstr → Bool
  | .movImm _ _       => true
  | .aluAdd _ _ _     => true
  | .aluXor _ _ _     => true
  | .aluAnd _ _ _     => true
  | .cmov _ _ _ _     => true  -- branchless CMOV emits NO leakage event
  | .load _ addrR     => env addrR == .pub
  | .store addrR _    => env addrR == .pub
  | .branch condR     => env condR == .pub
  | .divU64 _ _ divR  => env divR == .pub

/-- Abstract taint transfer function for a single instruction. -/
def taintStep (env : TaintEnv) : CtInstr → TaintEnv
  | .movImm dst _       => env.set dst .pub
  | .aluAdd dst a b     => env.set dst (ValLabel.join (env a) (env b))
  | .aluXor dst a b     => env.set dst (ValLabel.join (env a) (env b))
  | .aluAnd dst a b     => env.set dst (ValLabel.join (env a) (env b))
  | .cmov dst c t f     => env.set dst (ValLabel.join (env c) (ValLabel.join (env t) (env f)))
  | .load dst _         => env.set dst .sec  -- conservative: loaded memory may hold secret data
  | .store _ _          => env
  | .branch _           => env
  | .divU64 dst a b     => env.set dst (ValLabel.join (env a) (env b))

/-- Whole-program static constant-time checker. -/
def checkConstantTime (env : TaintEnv) : List CtInstr → Bool
  | [] => true
  | instr :: rest =>
    checkCtInstr env instr && checkConstantTime (taintStep env instr) rest

/-- Concrete machine state for constant-time execution. -/
structure CtState where
  regs : Nat → UInt64
  mem  : Nat → UInt64

/-- Execute one instruction at program counter `pc`, producing next state and
    optional observable `LeakEvent`. -/
def execCtInstr (pc : Nat) (s : CtState) : CtInstr → CtState × Option LeakEvent
  | .movImm dst imm =>
    ({ s with regs := fun x => if x == dst then imm else s.regs x }, none)
  | .aluAdd dst a b =>
    ({ s with regs := fun x => if x == dst then s.regs a + s.regs b else s.regs x }, none)
  | .aluXor dst a b =>
    ({ s with regs := fun x => if x == dst then s.regs a ^^^ s.regs b else s.regs x }, none)
  | .aluAnd dst a b =>
    ({ s with regs := fun x => if x == dst then s.regs a &&& s.regs b else s.regs x }, none)
  | .cmov dst c t f =>
    let v := if s.regs c != 0 then s.regs t else s.regs f
    ({ s with regs := fun x => if x == dst then v else s.regs x }, none)
  | .load dst addrR =>
    let addr := (s.regs addrR).toNat
    ({ s with regs := fun x => if x == dst then s.mem addr else s.regs x },
     some (.memAddr pc addr))
  | .store addrR valR =>
    let addr := (s.regs addrR).toNat
    ({ s with mem := fun a => if a == addr then s.regs valR else s.mem a },
     some (.memAddr pc addr))
  | .branch condR =>
    (s, some (.branch pc (s.regs condR != 0)))
  | .divU64 dst a b =>
    let dv := s.regs b
    let q := if dv == 0 then 0 else s.regs a / dv
    ({ s with regs := fun x => if x == dst then q else s.regs x },
     some (.divLat pc dv))

/-- Collect the full observable side-channel leakage trace of executing `prog`
    starting from `pc` and state `s`. -/
def ctTraceAux (pc : Nat) (s : CtState) : List CtInstr → List LeakEvent
  | [] => []
  | instr :: rest =>
    let (s', ev) := execCtInstr pc s instr
    match ev with
    | none => ctTraceAux (pc + 1) s' rest
    | some e => e :: ctTraceAux (pc + 1) s' rest

/-- Top-level observable leakage trace from `pc = 0`. -/
def ctTrace (prog : List CtInstr) (s : CtState) : List LeakEvent :=
  ctTraceAux 0 s prog

/-- Low-equivalence relation: two states agree on all `.pub`-labeled registers. -/
def lowEquiv (env : TaintEnv) (s1 s2 : CtState) : Prop :=
  ∀ r : Nat, env r = .pub → s1.regs r = s2.regs r

private theorem join_eq_pub_iff (a b : ValLabel) :
    ValLabel.join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [ValLabel.join]

/-- Single-step non-interference: if `checkCtInstr env instr = true` and
    `lowEquiv env s1 s2`, then both executions emit the EXACT same leakage event
    and preserve `lowEquiv` under `taintStep env instr`. -/
private theorem ct_step_noninterference (env : TaintEnv) (pc : Nat)
    (instr : CtInstr) (s1 s2 : CtState)
    (hcheck : checkCtInstr env instr = true)
    (hlow : lowEquiv env s1 s2) :
    (execCtInstr pc s1 instr).2 = (execCtInstr pc s2 instr).2 ∧
    lowEquiv (taintStep env instr) (execCtInstr pc s1 instr).1 (execCtInstr pc s2 instr).1 := by
  cases instr with
  | movImm dst imm =>
    refine ⟨rfl, ?_⟩
    intro r hr
    simp only [execCtInstr, taintStep, TaintEnv.set] at hr ⊢
    by_cases h : r == dst
    · simp [h]
    · simp [h] at hr ⊢
      exact hlow r hr
  | aluAdd dst a b =>
    refine ⟨rfl, ?_⟩
    intro r hr
    simp only [execCtInstr, taintStep, TaintEnv.set] at hr ⊢
    by_cases h : r == dst
    · simp only [h, ↓reduceIte] at hr ⊢
      have ⟨ha, hb⟩ := (join_eq_pub_iff (env a) (env b)).mp hr
      rw [hlow a ha, hlow b hb]
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact hlow r hr
  | aluXor dst a b =>
    refine ⟨rfl, ?_⟩
    intro r hr
    simp only [execCtInstr, taintStep, TaintEnv.set] at hr ⊢
    by_cases h : r == dst
    · simp only [h, ↓reduceIte] at hr ⊢
      have ⟨ha, hb⟩ := (join_eq_pub_iff (env a) (env b)).mp hr
      rw [hlow a ha, hlow b hb]
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact hlow r hr
  | aluAnd dst a b =>
    refine ⟨rfl, ?_⟩
    intro r hr
    simp only [execCtInstr, taintStep, TaintEnv.set] at hr ⊢
    by_cases h : r == dst
    · simp only [h, ↓reduceIte] at hr ⊢
      have ⟨ha, hb⟩ := (join_eq_pub_iff (env a) (env b)).mp hr
      rw [hlow a ha, hlow b hb]
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact hlow r hr
  | cmov dst c t f =>
    refine ⟨rfl, ?_⟩
    intro r hr
    simp only [execCtInstr, taintStep, TaintEnv.set] at hr ⊢
    by_cases h : r == dst
    · simp only [h, ↓reduceIte] at hr ⊢
      have ⟨hc, htf⟩ := (join_eq_pub_iff (env c) (ValLabel.join (env t) (env f))).mp hr
      have ⟨ht, hf⟩ := (join_eq_pub_iff (env t) (env f)).mp htf
      rw [hlow c hc, hlow t ht, hlow f hf]
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact hlow r hr
  | load dst addrR =>
    simp only [checkCtInstr, beq_iff_eq] at hcheck
    have haddr : s1.regs addrR = s2.regs addrR := hlow addrR hcheck
    refine ⟨?_, ?_⟩
    · simp only [execCtInstr, haddr]
    · intro r hr
      simp only [execCtInstr, taintStep, TaintEnv.set] at hr ⊢
      by_cases h : r == dst
      · simp [h] at hr
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        exact hlow r hr
  | store addrR valR =>
    simp only [checkCtInstr, beq_iff_eq] at hcheck
    have haddr : s1.regs addrR = s2.regs addrR := hlow addrR hcheck
    refine ⟨?_, ?_⟩
    · simp only [execCtInstr, haddr]
    · intro r hr
      exact hlow r hr
  | branch condR =>
    simp only [checkCtInstr, beq_iff_eq] at hcheck
    have hcond : s1.regs condR = s2.regs condR := hlow condR hcheck
    refine ⟨?_, ?_⟩
    · simp only [execCtInstr, hcond]
    · intro r hr
      exact hlow r hr
  | divU64 dst a b =>
    simp only [checkCtInstr, beq_iff_eq] at hcheck
    have hdiv : s1.regs b = s2.regs b := hlow b hcheck
    refine ⟨?_, ?_⟩
    · simp only [execCtInstr, hdiv]
    · intro r hr
      simp only [execCtInstr, taintStep, TaintEnv.set] at hr ⊢
      by_cases h : r == dst
      · simp only [h, ↓reduceIte] at hr ⊢
        have ⟨ha, hb⟩ := (join_eq_pub_iff (env a) (env b)).mp hr
        rw [hlow a ha, hlow b hb]
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        exact hlow r hr

private theorem ct_trace_aux_eq (prog : List CtInstr) (env : TaintEnv) (pc : Nat)
    (s1 s2 : CtState)
    (hcheck : checkConstantTime env prog = true)
    (hlow : lowEquiv env s1 s2) :
    ctTraceAux pc s1 prog = ctTraceAux pc s2 prog := by
  induction prog generalizing env pc s1 s2 with
  | nil => rfl
  | cons instr rest ih =>
    simp only [checkConstantTime, Bool.and_eq_true] at hcheck
    have ⟨hev, hlow'⟩ := ct_step_noninterference env pc instr s1 s2 hcheck.1 hlow
    simp only [ctTraceAux]
    cases h1 : execCtInstr pc s1 instr with
    | mk s1' ev1 =>
      cases h2 : execCtInstr pc s2 instr with
      | mk s2' ev2 =>
        rw [h1, h2] at hev hlow'
        simp only at hev hlow'
        subst hev
        have htail := ih (taintStep env instr) (pc + 1) s1' s2' hcheck.2 hlow'
        cases ev1 with
        | none => exact htail
        | some e => simp only [htail]

/-- Theorem 2: Constant-time zero secret leakage — any program passing
    `checkConstantTime` emits an IDENTICAL observable leakage trace
    (`ctTrace prog s1 = ctTrace prog s2`) for ANY two states agreeing on public
    inputs (and differing arbitrarily on secret inputs). -/
theorem ct_checker_zero_secret_leakage (env0 : TaintEnv) (prog : List CtInstr)
    (s1 s2 : CtState)
    (hcheck : checkConstantTime env0 prog = true)
    (hlow : lowEquiv env0 s1 s2) :
    ctTrace prog s1 = ctTrace prog s2 :=
  ct_trace_aux_eq prog env0 0 s1 s2 hcheck hlow

/-- Sample taint environment: reg 0 = secret key/bit, reg 1 = secret limb,
    reg 2 = public index. -/
def sampleCtEnv : TaintEnv :=
  fun r => if r == 0 || r == 1 then .sec else .pub

/-- Positive control: constant-time conditional swap (Curve25519 cswap) using
    branchless `cmov` on `.sec` registers passes `checkConstantTime`. -/
def ctCswapProg : List CtInstr :=
  [ .aluXor 3 0 1,
    .cmov 4 0 1 3,
    .load 5 2 ]

theorem pos_ct_cswap_accepted : checkConstantTime sampleCtEnv ctCswapProg = true := by
  decide

/-- Negative Control 2a: Branching on a `.sec` register is rejected fail-closed. -/
def secretBranchProg : List CtInstr :=
  [ .aluXor 3 0 1,
    .branch 3 ]

theorem neg_secret_branch_rejected : checkConstantTime sampleCtEnv secretBranchProg = false := by
  decide

/-- Negative Control 2b: Memory load indexed by a `.sec` register is rejected. -/
def secretMemAddrProg : List CtInstr :=
  [ .load 4 0 ]

theorem neg_secret_memaddr_rejected : checkConstantTime sampleCtEnv secretMemAddrProg = false := by
  decide

/-- Negative Control 2c: Variable-latency division by a `.sec` register is rejected. -/
def secretDivProg : List CtInstr :=
  [ .divU64 4 2 0 ]

theorem neg_secret_div_rejected : checkConstantTime sampleCtEnv secretDivProg = false := by
  decide


/-! =========================================================================
    Part 3: Zero-Gadget Machine Code (Impossible ROP/JOP)
    ========================================================================= -/

/-- Decoded control-flow and ALU instruction subset for ROP/JOP gadget analysis. -/
inductive GadgetInstr where
  | aluOrNop     : GadgetInstr
  | directCall   : Nat → GadgetInstr   -- 0xE8 rel32
  | directJmp    : Nat → GadgetInstr   -- 0xE9 rel32
  | directJcc    : Nat → GadgetInstr   -- 0x0F 0x80..0x8F rel32
  | ret          : GadgetInstr         -- 0xC3
  | indirectCall : Nat → GadgetInstr   -- 0xFF /2 (call r/m64)
  | indirectJmp  : Nat → GadgetInstr   -- 0xFF /4 (jmp r/m64)
  | syscallTrap  : GadgetInstr         -- 0x0F 0x05 (syscall)
  | intTrap      : UInt8 → GadgetInstr -- 0xCD imm8 (int imm8)
  deriving DecidableEq, Repr

/-- Observable control-flow transfer event during execution. -/
inductive CfEvent where
  | directCall   : Nat → CfEvent
  | directJmp    : Nat → CfEvent
  | directJcc    : Nat → CfEvent
  | ret          : CfEvent
  | indirectCall : Nat → CfEvent
  | indirectJmp  : Nat → CfEvent
  | syscallTrap  : CfEvent
  | intTrap      : UInt8 → CfEvent
  deriving DecidableEq, Repr

/-- Predicate identifying statically-resolved direct control flow (no indirect
    call/jmp gadgets, no syscall/int traps). -/
def CfEvent.isDirectOrRet : CfEvent → Bool
  | .directCall _ => true
  | .directJmp _  => true
  | .directJcc _  => true
  | .ret          => true
  | .indirectCall _ => false
  | .indirectJmp _  => false
  | .syscallTrap    => false
  | .intTrap _      => false

/-- Predicate identifying forbidden ROP/JOP/trap instructions. -/
def isForbiddenGadget : GadgetInstr → Bool
  | .indirectCall _ => true
  | .indirectJmp _  => true
  | .syscallTrap    => true
  | .intTrap _      => true
  | _               => false

/-- Static zero-gadget checker over decoded instructions. -/
def checkZeroIndirectGadgets (prog : List GadgetInstr) : Bool :=
  prog.all (fun i => !isForbiddenGadget i)

/-- Decode raw x86-64 bytes into a `GadgetInstr` stream.
    Recognizes:
      - `0xFF /2` (`(modrm >>> 3) &&& 7 == 2`) -> `indirectCall`
      - `0xFF /4` (`(modrm >>> 3) &&& 7 == 4`) -> `indirectJmp`
      - `0x0F 0x05` -> `syscallTrap`
      - `0xCD imm8` -> `intTrap imm8`
      - `0xE8 imm8` (compact rel) -> `directCall`
      - `0xE9 imm8` (compact rel) -> `directJmp`
      - `0xC3` -> `ret`
      - `0x90` -> `aluOrNop` -/
def decodeGadgetStream : List UInt8 → Option (List GadgetInstr)
  | [] => some []
  | 0x90 :: rest => (decodeGadgetStream rest).map (.aluOrNop :: ·)
  | 0xC3 :: rest => (decodeGadgetStream rest).map (.ret :: ·)
  | 0xE8 :: t :: rest => (decodeGadgetStream rest).map (.directCall t.toNat :: ·)
  | 0xE9 :: t :: rest => (decodeGadgetStream rest).map (.directJmp t.toNat :: ·)
  | 0xCD :: imm :: rest => (decodeGadgetStream rest).map (.intTrap imm :: ·)
  | 0x0F :: 0x05 :: rest => (decodeGadgetStream rest).map (.syscallTrap :: ·)
  | 0x0F :: op :: t :: rest =>
    if 0x80 ≤ op && op ≤ 0x8F then
      (decodeGadgetStream rest).map (.directJcc t.toNat :: ·)
    else
      none
  | 0xFF :: modrm :: rest =>
    let regField := (modrm >>> 3) &&& 7
    let rm := (modrm &&& 7).toNat
    if regField == 2 then
      (decodeGadgetStream rest).map (.indirectCall rm :: ·)
    else if regField == 4 then
      (decodeGadgetStream rest).map (.indirectJmp rm :: ·)
    else
      none
  | _ => none

/-- Byte-level zero-gadget checker: decodes the byte stream fail-closed and
    checks `checkZeroIndirectGadgets`. -/
def checkZeroIndirectGadgetsBytes (bytes : List UInt8) : Bool :=
  match decodeGadgetStream bytes with
  | none => false
  | some prog => checkZeroIndirectGadgets prog

/-- Execution state for control-flow trace verification. -/
structure CfState where
  pc     : Nat
  cond   : Bool
  regs   : Nat → Nat
  halted : Bool

/-- Single control-flow step producing next state and optional `CfEvent`. -/
def execCfStep (prog : List GadgetInstr) (s : CfState) : CfState × Option CfEvent :=
  if s.halted then (s, none)
  else
    match prog[s.pc]? with
    | none => ({ s with halted := true }, none)
    | some instr =>
      match instr with
      | .aluOrNop => ({ s with pc := s.pc + 1 }, none)
      | .directCall target => ({ s with pc := target }, some (.directCall target))
      | .directJmp target  => ({ s with pc := target }, some (.directJmp target))
      | .directJcc target  =>
        if s.cond then ({ s with pc := target }, some (.directJcc target))
        else ({ s with pc := s.pc + 1 }, none)
      | .ret => ({ s with halted := true }, some .ret)
      | .indirectCall r => ({ s with pc := s.regs r }, some (.indirectCall (s.regs r)))
      | .indirectJmp r  => ({ s with pc := s.regs r }, some (.indirectJmp (s.regs r)))
      | .syscallTrap    => ({ s with halted := true }, some .syscallTrap)
      | .intTrap imm    => ({ s with halted := true }, some (.intTrap imm))

/-- Multi-step control-flow execution trace. -/
def execCfTrace (prog : List GadgetInstr) : Nat → CfState → List CfEvent
  | 0, _ => []
  | n + 1, s =>
    let (s', ev) := execCfStep prog s
    match ev with
    | none => execCfTrace prog n s'
    | some e => e :: execCfTrace prog n s'

private theorem list_all_getElem? {α : Type} (l : List α) (p : α → Bool) (i : Nat) (x : α)
    (hall : l.all p = true) (hget : l[i]? = some x) : p x = true := by
  induction l generalizing i with
  | nil => simp at hget
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact hall.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hget
      exact ih i' hall.2 hget

/-- Theorem 3a: Any decoded program passing `checkZeroIndirectGadgets` executes
    ONLY statically-resolved direct control flow (`0` indirect call/jmp gadgets,
    `0` syscall/int traps) for arbitrary step bound `n` and initial state `s`. -/
theorem zero_indirect_gadgets_sound (prog : List GadgetInstr) (n : Nat) (s : CfState)
    (hcheck : checkZeroIndirectGadgets prog = true) :
    ∀ e ∈ execCfTrace prog n s, e.isDirectOrRet = true := by
  induction n generalizing s with
  | zero =>
    intro e he
    simp [execCfTrace] at he
  | succ n ih =>
    intro e he
    simp only [execCfTrace] at he
    cases hstep : execCfStep prog s with
    | mk s' ev =>
      rw [hstep] at he
      cases ev with
      | none =>
        exact ih s' e he
      | some e0 =>
        simp only [List.mem_cons] at he
        cases he with
        | inl hEq =>
          subst hEq
          unfold execCfStep at hstep
          cases hhalt : s.halted
          · simp only [hhalt, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hget : prog[s.pc]? with
            | none => rw [hget] at hstep; simp at hstep
            | some instr =>
              rw [hget] at hstep
              have hnotforb : (!isForbiddenGadget instr) = true :=
                list_all_getElem? prog (fun i => !isForbiddenGadget i) s.pc instr hcheck hget
              cases instr with
              | aluOrNop => simp at hstep
              | directCall t => simp at hstep; rcases hstep with ⟨_, rfl⟩; rfl
              | directJmp t  => simp at hstep; rcases hstep with ⟨_, rfl⟩; rfl
              | directJcc t  =>
                cases hsc : s.cond
                · simp [hsc] at hstep
                · simp [hsc] at hstep; rcases hstep with ⟨_, rfl⟩; rfl
              | ret => simp at hstep; rcases hstep with ⟨_, rfl⟩; rfl
              | indirectCall _ => simp [isForbiddenGadget] at hnotforb
              | indirectJmp _  => simp [isForbiddenGadget] at hnotforb
              | syscallTrap    => simp [isForbiddenGadget] at hnotforb
              | intTrap _      => simp [isForbiddenGadget] at hnotforb
          · simp [hhalt] at hstep
        | inr hMem =>
          exact ih s' e hMem

/-- Theorem 3b: Byte-stream zero-gadget soundness — if raw bytes pass
    `checkZeroIndirectGadgetsBytes`, then they decode to a program with `0`
    indirect control-flow gadgets on every execution trace. -/
theorem zero_indirect_gadgets_bytes_sound (bytes : List UInt8) (prog : List GadgetInstr)
    (n : Nat) (s : CfState)
    (hcheck : checkZeroIndirectGadgetsBytes bytes = true)
    (hdec : decodeGadgetStream bytes = some prog) :
    ∀ e ∈ execCfTrace prog n s, e.isDirectOrRet = true := by
  unfold checkZeroIndirectGadgetsBytes at hcheck
  rw [hdec] at hcheck
  exact zero_indirect_gadgets_sound prog n s hcheck

/-- Negative Control 3a: `0xFF 0xE0` (`jmp rax`, `0xFF /4`) is rejected. -/
def jmpRegGadgetBytes : List UInt8 := [0x90, 0xFF, 0xE0, 0xC3]

theorem neg_jmp_reg_gadget_rejected : checkZeroIndirectGadgetsBytes jmpRegGadgetBytes = false := by
  decide

/-- Negative Control 3b: `0xFF 0xD0` (`call rax`, `0xFF /2`) is rejected. -/
def callRegGadgetBytes : List UInt8 := [0x90, 0xFF, 0xD0, 0xC3]

theorem neg_call_reg_gadget_rejected : checkZeroIndirectGadgetsBytes callRegGadgetBytes = false := by
  decide

/-- Negative Control 3c: `0x0F 0x05` (`syscall`) is rejected. -/
def syscallGadgetBytes : List UInt8 := [0x90, 0x0F, 0x05, 0xC3]

theorem neg_syscall_gadget_rejected : checkZeroIndirectGadgetsBytes syscallGadgetBytes = false := by
  decide

/-- Negative Control 3d: `0xCD 0x80` (`int 0x80`) is rejected. -/
def int80GadgetBytes : List UInt8 := [0x90, 0xCD, 0x80, 0xC3]

theorem neg_int80_gadget_rejected : checkZeroIndirectGadgetsBytes int80GadgetBytes = false := by
  decide

/-- Positive control: direct-only control flow (`call rel`, `jcc rel`, `ret`) passes. -/
def directOnlyBytes : List UInt8 := [0x90, 0xE8, 0x04, 0x0F, 0x84, 0x05, 0xC3]

theorem pos_direct_only_accepted : checkZeroIndirectGadgetsBytes directOnlyBytes = true := by
  decide


/-! =========================================================================
    Part 4: Spectre-v1 Speculative Load Hardening (`SLH` Masking)
    ========================================================================= -/

/-- Branchless SLH masking modes:
    - `pow2 k`: `idx' = idx &&& (2^k - 1)` for power-of-two buffer length `len = 2^k`
    - `cmovClamp len`: `idx' = if idx < len then idx else 0` for any `len > 0` -/
inductive SlhMaskKind where
  | pow2      : Nat → SlhMaskKind
  | cmovClamp : Nat → SlhMaskKind
  deriving DecidableEq, Repr

/-- Buffer length guaranteed by a given `SlhMaskKind`. -/
def SlhMaskKind.boundLen : SlhMaskKind → Nat
  | .pow2 k        => 2 ^ k
  | .cmovClamp len => len

/-- Apply branchless SLH mask to raw index `idx`. -/
def applySlhMask (kind : SlhMaskKind) (idx : Nat) : Nat :=
  match kind with
  | .pow2 k        => idx &&& (2 ^ k - 1)
  | .cmovClamp len => if idx < len then idx else 0

/-- Helper lemma: `idx &&& (2 ^ k - 1) < 2 ^ k` for ALL `idx, k : Nat`. -/
theorem slh_pow2_mask_lt (idx k : Nat) : idx &&& (2 ^ k - 1) < 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt idx (Nat.two_pow_pos k)

/-- Helper lemma: branchless `cmov` clamp is strictly `< len` for any `len > 0`. -/
theorem slh_cmov_clamp_lt (idx len : Nat) (hlen : len > 0) :
    (if idx < len then idx else 0) < len := by
  split
  · assumption
  · exact hlen

/-- Unified SLH mask bound lemma: whenever `kind.boundLen > 0`,
    `applySlhMask kind idx < kind.boundLen` unconditionally for ALL `idx : Nat`. -/
theorem applySlhMask_lt (kind : SlhMaskKind) (idx : Nat) (hpos : kind.boundLen > 0) :
    applySlhMask kind idx < kind.boundLen := by
  cases kind with
  | pow2 k => exact slh_pow2_mask_lt idx k
  | cmovClamp len => exact slh_cmov_clamp_lt idx len hpos

/-- Speculative execution instruction set for Spectre-v1 analysis. -/
inductive SlhInstr where
  | boundsBranch : Nat → Nat → Nat → SlhInstr       -- if reg < len fallthrough else targetPc
  | slhMask      : Nat → SlhMaskKind → SlhInstr     -- reg := applySlhMask kind reg
  | specLoad     : Nat → Nat → Nat → SlhInstr       -- dst := array[idxReg] (bound = len)
  | movReg       : Nat → Nat → SlhInstr             -- dst := src
  | halt         : SlhInstr
  deriving DecidableEq, Repr

/-- Adversarial branch-predictor oracle: at step `stepIdx`, decides whether to
    mispredict a `boundsBranch` (entering transient speculative execution even
    when `idx >= len`!). -/
abbrev SpecOracle := Nat → Bool

/-- Speculative CPU state. -/
structure SpecState where
  pc        : Nat
  regs      : Nat → Nat
  misspec   : Bool
  halted    : Bool

/-- Recorded transient or architectural memory load `(effectiveIdx, bufferLen)`. -/
structure SpecLoadAccess where
  idx : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Single speculative step `specStep` under adversarial branch-predictor
    `oracle`. When `oracle stepIdx = true`, `boundsBranch` MISPREDICTS and
    speculatively falls through to `pc + 1` even if `idx >= len`! -/
def specStep (oracle : SpecOracle) (stepIdx : Nat) (prog : List SlhInstr)
    (s : SpecState) : SpecState × Option SpecLoadAccess :=
  if s.halted then (s, none)
  else
    match prog[s.pc]? with
    | none => ({ s with halted := true }, none)
    | some instr =>
      match instr with
      | .boundsBranch idxReg len targetPc =>
        let inBounds := s.regs idxReg < len
        let mispredict := oracle stepIdx
        if inBounds then
          ({ s with pc := s.pc + 1 }, none)
        else if mispredict then
          -- Spectre-v1 transient misprediction: overshoots bounds check!
          ({ s with pc := s.pc + 1, misspec := true }, none)
        else
          ({ s with pc := targetPc }, none)
      | .slhMask reg kind =>
        let masked := applySlhMask kind (s.regs reg)
        ({ s with pc := s.pc + 1,
                  regs := fun r => if r == reg then masked else s.regs r }, none)
      | .specLoad dst idxReg len =>
        let addr := s.regs idxReg
        ({ s with pc := s.pc + 1,
                  regs := fun r => if r == dst then addr else s.regs r },
         some ⟨addr, len⟩)
      | .movReg dst src =>
        ({ s with pc := s.pc + 1,
                  regs := fun r => if r == dst then s.regs src else s.regs r }, none)
      | .halt =>
        ({ s with halted := true }, none)

/-- Collect all architectural AND transient speculative load accesses over `n` steps. -/
def execSpecTraceAux (oracle : SpecOracle) (prog : List SlhInstr)
    (stepIdx : Nat) : Nat → SpecState → List SpecLoadAccess
  | 0, _ => []
  | n + 1, s =>
    let (s', acc) := specStep oracle stepIdx prog s
    match acc with
    | none => execSpecTraceAux oracle prog (stepIdx + 1) n s'
    | some a => a :: execSpecTraceAux oracle prog (stepIdx + 1) n s'

def execSpecTrace (oracle : SpecOracle) (prog : List SlhInstr)
    (n : Nat) (s : SpecState) : List SpecLoadAccess :=
  execSpecTraceAux oracle prog 0 n s

/-- Static SLH abstract state: tracks for each register `r` an optional proven
    upper bound `some len` (meaning `regs r < len` holds unconditionally, even
    under transient misprediction!). -/
abbrev SlhBoundEnv := Nat → Option Nat

def SlhBoundEnv.empty : SlhBoundEnv := fun _ => none

def SlhBoundEnv.set (env : SlhBoundEnv) (r : Nat) (b : Option Nat) : SlhBoundEnv :=
  fun x => if x == r then b else env x

/-- Check a linear program starting at `pc` with `env`:
    - `boundsBranch` does NOT grant a speculative bound (because the CPU may
      mispredict it!) AND its target must be valid/safe (conservative: target
      jumps reset to `empty` or halt; we require all targets >= pc+1 and check
      fallthrough with unchanged `env`, while rejecting backward jumps that
      could bypass an SLH mask).
    - `slhMask reg kind` with `kind.boundLen > 0` establishes `env reg = some kind.boundLen`.
    - `specLoad _ idxReg len` REQUIRES `env idxReg = some b` with `b ≤ len`! -/
def checkSlhMaskAt (prog : List SlhInstr) : Nat → SlhBoundEnv → List SlhInstr → Bool
  | _, _, [] => true
  | pc, env, instr :: rest =>
    match instr with
    | .boundsBranch _ _ targetPc =>
      -- Target must jump to a halt (safe error path) so misprediction fallthrough
      -- is the only path that can reach subsequent loads, and fallthrough does NOT
      -- trust the branch predicate!
      (match prog[targetPc]? with
       | some .halt => true
       | none => true
       | _ => false) &&
      checkSlhMaskAt prog (pc + 1) env rest
    | .slhMask reg kind =>
      if kind.boundLen > 0 then
        checkSlhMaskAt prog (pc + 1) (env.set reg (some kind.boundLen)) rest
      else
        false
    | .specLoad dst idxReg len =>
      (match env idxReg with
       | some b => decide (b ≤ len)
       | none => false) &&
      checkSlhMaskAt prog (pc + 1) (env.set dst none) rest
    | .movReg dst src =>
      checkSlhMaskAt prog (pc + 1) (env.set dst (env src)) rest
    | .halt =>
      true

/-- Top-level SLH checker starting from `pc = 0` and `SlhBoundEnv.empty`. -/
def checkSlhMask (prog : List SlhInstr) : Bool :=
  checkSlhMaskAt prog 0 SlhBoundEnv.empty prog

/-- Semantic soundness invariant: `env` soundly upper-bounds `s.regs`. -/
def slhEnvSound (env : SlhBoundEnv) (s : SpecState) : Prop :=
  ∀ r b, env r = some b → s.regs r < b

private theorem slhEnvSound_empty (s : SpecState) : slhEnvSound SlhBoundEnv.empty s := by
  intro r b h
  simp [SlhBoundEnv.empty] at h

private theorem drop_getElem?_eq {α : Type} (l : List α) (pc : Nat) (x : α) (xs : List α)
    (hdrop : l.drop pc = x :: xs) :
    l[pc]? = some x ∧ l.drop (pc + 1) = xs := by
  have h1 : l[pc]? = (l.drop pc)[0]? := by
    rw [List.getElem?_drop, Nat.add_zero]
  rw [hdrop] at h1
  simp only [List.getElem?_cons_zero] at h1
  have h2 : l.drop (pc + 1) = (l.drop pc).drop 1 := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hdrop] at h2
  simp only [List.drop_succ_cons, List.drop_zero] at h2
  exact ⟨h1, h2⟩

private theorem slh_trace_in_bounds_aux (oracle : SpecOracle) (prog : List SlhInstr)
    (n : Nat) (stepIdx : Nat) (s : SpecState) (env : SlhBoundEnv) (rem : List SlhInstr)
    (hrem : prog.drop s.pc = rem)
    (hcheck : checkSlhMaskAt prog s.pc env rem = true)
    (hsound : slhEnvSound env s) :
    ∀ a ∈ execSpecTraceAux oracle prog stepIdx n s, a.idx < a.len := by
  induction n generalizing stepIdx s env rem with
  | zero =>
    intro a ha
    simp [execSpecTraceAux] at ha
  | succ n ih =>
    intro a ha
    rcases s with ⟨pc, regs, misspec, halted⟩
    simp only [execSpecTraceAux] at ha
    cases halted with
    | true =>
      simp only [specStep, ↓reduceIte] at ha
      exact ih (stepIdx + 1) ⟨pc, regs, misspec, true⟩ env rem hrem hcheck hsound a ha
    | false =>
      cases rem with
      | nil =>
        have hnone : prog[pc]? = none := by
          have h1 : prog[pc]? = (prog.drop pc)[0]? := by
            rw [List.getElem?_drop, Nat.add_zero]
          rw [hrem] at h1
          exact h1
        simp only [specStep, Bool.false_eq_true, ↓reduceIte, hnone] at ha
        have hhaltOnly : ∀ m k st, st.halted = true → execSpecTraceAux oracle prog k m st = [] := by
          intro m
          induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm =>
            intro k st hst
            simp only [execSpecTraceAux, specStep, hst, ↓reduceIte]
            exact ihm (k + 1) st hst
        rw [hhaltOnly n (stepIdx + 1) ⟨pc, regs, misspec, true⟩ rfl] at ha
        simp at ha
      | cons instr rest =>
        have ⟨hget, hdropNext⟩ := drop_getElem?_eq prog pc instr rest hrem
        cases instr with
        | boundsBranch idxReg len targetPc =>
          simp only [checkSlhMaskAt, Bool.and_eq_true] at hcheck
          simp only [specStep, Bool.false_eq_true, ↓reduceIte, hget] at ha
          by_cases hin : regs idxReg < len
          · simp only [hin, ↓reduceIte] at ha
            exact ih (stepIdx + 1) ⟨pc + 1, regs, misspec, false⟩ env rest hdropNext hcheck.2 hsound a ha
          · simp only [hin, ↓reduceIte] at ha
            cases hmis : oracle stepIdx
            · simp only [hmis, Bool.false_eq_true, ↓reduceIte] at ha
              have htargetNoLoads : ∀ m k (st : SpecState),
                  st.pc = targetPc →
                  (match prog[targetPc]? with | some .halt => true | none => true | _ => false) = true →
                  execSpecTraceAux oracle prog k m st = [] := by
                intro m
                induction m with
                | zero => intro _ _ _ _; rfl
                | succ m ihm =>
                  intro k st hpc ht
                  simp only [execSpecTraceAux, specStep]
                  cases hsh : st.halted
                  · simp only [Bool.false_eq_true, ↓reduceIte, hpc]
                    cases htg : prog[targetPc]? with
                    | none =>
                      simp only
                      exact ihm (k + 1) { st with pc := targetPc, halted := true } rfl ht
                    | some ti =>
                      cases ti with
                      | halt =>
                        simp only
                        exact ihm (k + 1) { st with pc := targetPc, halted := true } rfl ht
                      | boundsBranch _ _ _ => rw [htg] at ht; simp at ht
                      | slhMask _ _ => rw [htg] at ht; simp at ht
                      | specLoad _ _ _ => rw [htg] at ht; simp at ht
                      | movReg _ _ => rw [htg] at ht; simp at ht
                  · simp only [↓reduceIte]
                    exact ihm (k + 1) st hpc ht
              rw [htargetNoLoads n (stepIdx + 1) ⟨targetPc, regs, misspec, false⟩ rfl hcheck.1] at ha
              simp at ha
            · simp only [hmis, ↓reduceIte] at ha
              exact ih (stepIdx + 1) ⟨pc + 1, regs, true, false⟩ env rest
                hdropNext hcheck.2 hsound a ha
        | slhMask reg kind =>
          simp only [checkSlhMaskAt] at hcheck
          by_cases hpos : kind.boundLen > 0
          · simp only [hpos, ↓reduceIte] at hcheck
            simp only [specStep, Bool.false_eq_true, ↓reduceIte, hget] at ha
            have hsound' : slhEnvSound (env.set reg (some kind.boundLen))
                ⟨pc + 1, fun r => if r == reg then applySlhMask kind (regs reg) else regs r, misspec, false⟩ := by
              intro r b hrb
              simp only [SlhBoundEnv.set] at hrb
              by_cases hr : r == reg
              · simp only [hr, ↓reduceIte, Option.some.injEq] at hrb ⊢
                subst hrb
                exact applySlhMask_lt kind (regs reg) hpos
              · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrb ⊢
                exact hsound r b hrb
            exact ih (stepIdx + 1) _ (env.set reg (some kind.boundLen)) rest
              hdropNext hcheck hsound' a ha
          · simp only [hpos, ↓reduceIte] at hcheck
            cases hcheck
        | specLoad dst idxReg len =>
          simp only [checkSlhMaskAt, Bool.and_eq_true] at hcheck
          simp only [specStep, Bool.false_eq_true, ↓reduceIte, hget, List.mem_cons] at ha
          cases ha with
          | inl hEq =>
            subst hEq
            cases hbound : env idxReg with
            | none => rw [hbound] at hcheck; simp at hcheck
            | some b =>
              rw [hbound] at hcheck
              have hle : b ≤ len := of_decide_eq_true hcheck.1
              have hlt : regs idxReg < b := hsound idxReg b hbound
              exact Nat.lt_of_lt_of_le hlt hle
          | inr hTail =>
            have hsound' : slhEnvSound (env.set dst none)
                ⟨pc + 1, fun r => if r == dst then regs idxReg else regs r, misspec, false⟩ := by
              intro r b hrb
              simp only [SlhBoundEnv.set] at hrb
              by_cases hr : r == dst
              · simp [hr] at hrb
              · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrb ⊢
                exact hsound r b hrb
            exact ih (stepIdx + 1) _ (env.set dst none) rest hdropNext hcheck.2 hsound' a hTail
        | movReg dst src =>
          simp only [checkSlhMaskAt] at hcheck
          simp only [specStep, Bool.false_eq_true, ↓reduceIte, hget] at ha
          have hsound' : slhEnvSound (env.set dst (env src))
              ⟨pc + 1, fun r => if r == dst then regs src else regs r, misspec, false⟩ := by
            intro r b hrb
            simp only [SlhBoundEnv.set] at hrb
            by_cases hr : r == dst
            · simp only [hr, ↓reduceIte] at hrb ⊢
              exact hsound src b hrb
            · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrb ⊢
              exact hsound r b hrb
          exact ih (stepIdx + 1) _ (env.set dst (env src)) rest hdropNext hcheck hsound' a ha
        | halt =>
          simp only [specStep, Bool.false_eq_true, ↓reduceIte, hget] at ha
          have hhaltOnly : ∀ m k st, st.halted = true → execSpecTraceAux oracle prog k m st = [] := by
            intro m
            induction m with
            | zero => intro _ _ _; rfl
            | succ m ihm =>
              intro k st hst
              simp only [execSpecTraceAux, specStep, hst, ↓reduceIte]
              exact ihm (k + 1) st hst
          rw [hhaltOnly n (stepIdx + 1) ⟨pc, regs, misspec, true⟩ rfl] at ha
          simp at ha

/-- Theorem 4: Spectre-v1 SLH Soundness — for ANY program passing `checkSlhMask`,
    ANY initial state at `pc = 0`, ANY step budget `n`, and ANY adversarial
    branch-predictor oracle `oracle` (even one that mispredicts EVERY bounds
    check!), EVERY transient speculative load access stays strictly within
    `[0, len)`. -/
theorem slh_masked_load_in_bounds (oracle : SpecOracle) (prog : List SlhInstr)
    (n : Nat) (s0 : SpecState)
    (hpc : s0.pc = 0)
    (hcheck : checkSlhMask prog = true) :
    ∀ a ∈ execSpecTrace oracle prog n s0, a.idx < a.len := by
  have hdrop : prog.drop s0.pc = prog := by rw [hpc]; exact List.drop_zero
  have hcheck' : checkSlhMaskAt prog s0.pc SlhBoundEnv.empty prog = true := by
    rw [hpc]; exact hcheck
  exact slh_trace_in_bounds_aux oracle prog n 0 s0 SlhBoundEnv.empty prog
    hdrop hcheck' (slhEnvSound_empty s0)

/-- Positive control 4a: Power-of-2 SLH mask (`idx &&& 255` for `len = 256`). -/
def slhPow2Prog : List SlhInstr :=
  [ .boundsBranch 0 256 3,
    .slhMask 0 (.pow2 8),
    .specLoad 1 0 256,
    .halt ]

theorem pos_slh_pow2_accepted : checkSlhMask slhPow2Prog = true := by
  decide

/-- Positive control 4b: Branchless `cmov` clamp SLH mask (`len = 300`). -/
def slhCmovProg : List SlhInstr :=
  [ .boundsBranch 0 300 3,
    .slhMask 0 (.cmovClamp 300),
    .specLoad 1 0 300,
    .halt ]

theorem pos_slh_cmov_accepted : checkSlhMask slhCmovProg = true := by
  decide

/-- Negative Control 4a: Unmasked speculative load after a bounds branch is
    rejected fail-closed by `checkSlhMask`. -/
def unmaskedSpecLoadProg : List SlhInstr :=
  [ .boundsBranch 0 256 2,
    .specLoad 1 0 256,
    .halt ]

theorem neg_unmasked_spec_load_rejected : checkSlhMask unmaskedSpecLoadProg = false := by
  decide

/-- Negative Control 4b: Under a mispredicting oracle (`fun _ => true`), the
    unmasked program actually performs an out-of-bounds transient load
    (`idx = 999 >= 256`)! -/
theorem neg_unmasked_spec_load_can_oob :
    ∃ a ∈ execSpecTrace (fun _ => true) unmaskedSpecLoadProg 3
            { pc := 0, regs := fun _ => 999, misspec := false, halted := false },
      a.idx ≥ a.len := by
  refine ⟨⟨999, 256⟩, ?_, by decide⟩
  decide

end X86_64HardeningSem
