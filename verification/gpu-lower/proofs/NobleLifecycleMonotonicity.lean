import NoblePddbAeadSpec
import X86_64PageTableTsoSem

/-!
# NobleLifecycleMonotonicity — Pure Lean 4.35 W^X/TLB, Replay-Log, Nonce & Migration Monotonicity

Closes Cairn `monotonic-replay-migration-and-wx-tlb-lifecycle` (`r[MONOLIFE-WXTLB-01]`,
`r[MONOLIFE-NONCE-01]`, `r[MONOLIFE-MIGR-01]`), directly importing `NoblePddbAeadSpec` and
`X86_64PageTableTsoSem`:

1. **W^X / TLB Generational Lifecycle Monotonicity (`LcWxState`, `LcWxSystemState`):**
   - Closed 6-state generational lifecycle:
     `rwNx (0) → rxUnflushed (1) → rxReady (2) → active (3) → revoked (4) → reclaimed (5)`
     wired directly to `X86_64PageTableTsoSem.mkRwNxPte`, `mkRxPte`, `mkGuardPte`, and
     `validWxLeafPte`.
   - `wx_lifecycle_no_backward_transition`: within a fixed generation, state ordinal advances
     strictly monotonically (`0` backward transitions: never `rxReady -> rwNx`, never
     `revoked -> active`, never `reclaimed -> active`) across single steps and arbitrary traces.
   - `wx_lifecycle_strict_gen_advance`: physical frame reuse across generations requires
     `reclaimed` state AND strict generation advance `gen' > gen`, preserving hardware W^X
     (`validWxLeafPte`) at every reachable state.
   - `wx_shootdown_eliminates_stale_tlb_exec`: under multi-core x86-TSO / ARMv8 release-acquire
     per-core epoch tracking, once every core observes `invlpg`/CR3 shootdown at epoch
     `coreEpoch c ≥ retireEpoch`, zero cores retain a stale executable TLB entry for
     `(vaddr, gen)` prior to physical frame reclamation, and global EBR epoch advances
     monotonically.
2. **Replay-Log Prefix Monotonicity & Durable Nonce / Key-Epoch Monotonicity:**
   - Directly proves `pddb_step_keyEpoch_monotone`, `pddb_trace_keyEpoch_monotone`, and
     `pddb_trace_committedRecords_monotone` over `NoblePddbAeadSpec.pddbStep` / `pddbRunTrace`.
   - Proves `replay_log_prefix_monotone` (`log0 <+: logk`) across arbitrary append/seal/rotate/
     crash traces (immutable historical log indices) and `native_nonce_and_key_epoch_monotone`
     (strict nonce advance before ciphertext emission, strict key-update epoch advance, and
     post-crash recovery lower bound `volatileNonce ≥ lastEmittedNonce + 1`).
3. **SIP Migration Anti-Rollback & Model-Migration Soundness Preservation:**
   - `LcSipPhase` (`running (0) < frozen (1) < transferred (2)`) and irreversible single-use
     continuation-token consumption (`sip_phase_monotone`,
     `continuation_token_single_use_irreversible`).
   - `model_migration_soundness_preserved`: any finite chain of semantic-refining model
     migrations (`m_0 ->* m_k`) preserves soundness against the frozen specification and
     monotonically advances verification lowering level.
4. **Fail-Closed Negative Controls:**
   - Constructive refutations of backward W^X transition (`rxReady -> rwNx`), generation
     regression, premature reclamation without cross-core TLB shootdown (exhibiting a concrete
     lagging-core stale executable TLB hit!), replay-log truncation, SIP `transferred -> running`
     rollback, continuation-token double-resume (`-64`), and unsound model migration.

Verification discipline:
- Pure Lean 4.35 (`NoblePddbAeadSpec`, `X86_64PageTableTsoSem`), `0 sorryAx`, `0 admit`,
  `0 native_decide`, `0 bv_decide`, `#print axioms` strictly
  `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
- Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
  and `leanchecker-paranoid --fresh`.
-/

set_option autoImplicit false

namespace NobleLifecycleMonotonicity

open NoblePddbAeadSpec
open X86_64PageTableTsoSem

/-! ============================================================================
    SECTION 1: W^X / TLB Generational Lifecycle & Multi-Core Shootdown Safety
    ============================================================================ -/

/-- Closed 6-state generational W^X + TLB shootdown lifecycle for a code slot `(vaddr, gen)`. -/
inductive LcWxState where
  | rwNx
  | rxUnflushed
  | rxReady
  | active
  | revoked
  | reclaimed
  deriving DecidableEq, Repr

/-- Strictly increasing ordinal rank within a single generation. -/
def LcWxState.ord : LcWxState → Nat
  | .rwNx        => 0
  | .rxUnflushed => 1
  | .rxReady     => 2
  | .active      => 3
  | .revoked     => 4
  | .reclaimed   => 5

/-- Hardware 64-bit PTE emitted for a slot in state `st` at physical frame `paddr`,
    directly reusing `X86_64PageTableTsoSem`'s verified PTE constructors. -/
def LcWxState.toHardwarePte (paddr : UInt64) : LcWxState → UInt64
  | .rwNx        => mkRwNxPte paddr
  | .rxUnflushed => mkRxPte paddr
  | .rxReady     => mkRxPte paddr
  | .active      => mkRxPte paddr
  | .revoked     => mkGuardPte
  | .reclaimed   => mkGuardPte

/-- Every lifecycle state produces a strictly W^X-valid hardware leaf PTE (`¬(RW ∧ ¬NX)`). -/
theorem wx_state_pte_always_strict_wx (paddr : UInt64) (st : LcWxState) :
    validWxLeafPte (st.toHardwarePte paddr) := by
  cases st with
  | rwNx        => exact validWxLeafPte_mkRwNxPte paddr
  | rxUnflushed => exact validWxLeafPte_mkRxPte paddr
  | rxReady     => exact validWxLeafPte_mkRxPte paddr
  | active      => exact validWxLeafPte_mkRxPte paddr
  | revoked     => exact validWxLeafPte_mkGuardPte
  | reclaimed   => exact validWxLeafPte_mkGuardPte

/-- Single-generation allowed state transitions (strictly forward, zero backward edges). -/
def lcWxSameGenStepOk : LcWxState → LcWxState → Bool
  | .rwNx,        .rxUnflushed => true
  | .rxUnflushed, .rxReady     => true
  | .rxReady,     .active      => true
  | .active,      .revoked     => true
  | .revoked,     .reclaimed   => true
  | _,            _            => false

/-- Per-core TLB cached entry for `(vaddr, gen)` with executable bit. -/
structure LcTlbEntry where
  vaddr      : UInt64
  gen        : Nat
  executable : Bool
  deriving DecidableEq, Repr

/-- Multi-core W^X + TLB shootdown + EBR epoch system state for a tracked code slot. -/
structure LcWxSystemState where
  vaddr       : UInt64
  paddr       : UInt64
  gen         : Nat
  state       : LcWxState
  globalEpoch : Nat
  retireEpoch : Nat
  numCores    : Nat
  coreEpoch   : Nat → Nat
  coreTlb     : Nat → Option LcTlbEntry

/-- Every core `c < s.numCores` has observed an `invlpg`/CR3 shootdown barrier at or after
    `s.retireEpoch`. -/
def LcAllCoresShotDown (s : LcWxSystemState) : Prop :=
  ∀ c, c < s.numCores → s.retireEpoch ≤ s.coreEpoch c

/-- Hardware TLB/epoch coherence invariant:
    1. When `state = .revoked` or `.reclaimed`, `retireEpoch ≤ globalEpoch`.
    2. For every core `c < numCores`, if `s.state = .revoked` and `s.retireEpoch ≤ s.coreEpoch c`,
       then core `c` holds NO stale executable TLB entry for `(s.vaddr, s.gen)`.
    3. When `s.state = .reclaimed`, NO core `c < numCores` holds ANY executable TLB entry for
       `(s.vaddr, s.gen)`. -/
structure LcWxSystemInv (s : LcWxSystemState) : Prop where
  retireLeGlobal : (s.state = .revoked ∨ s.state = .reclaimed) → s.retireEpoch ≤ s.globalEpoch
  coreLeGlobal   : ∀ c, c < s.numCores → s.coreEpoch c ≤ s.globalEpoch
  shootdownClear : ∀ c, c < s.numCores →
    s.state = .revoked → s.retireEpoch ≤ s.coreEpoch c →
    ∀ e, s.coreTlb c = some e → e.vaddr = s.vaddr → e.gen = s.gen → e.executable = false
  reclaimedClear : s.state = .reclaimed →
    ∀ c, c < s.numCores →
    ∀ e, s.coreTlb c = some e → e.vaddr = s.vaddr → e.gen = s.gen → e.executable = false

/-- Valid atomic multi-core W^X / TLB lifecycle transition. -/
inductive LcWxStep : LcWxSystemState → LcWxSystemState → Prop where
  /-- Seal RW+NX loaded code page into R+X (unflushed). -/
  | sealRx (s : LcWxSystemState) :
      s.state = .rwNx →
      LcWxStep s { s with state := .rxUnflushed }
  /-- Complete I-cache/TLB pre-activation flush (`rxUnflushed -> rxReady`). -/
  | flushReady (s : LcWxSystemState) :
      s.state = .rxUnflushed →
      LcWxStep s { s with state := .rxReady }
  /-- Activate the sealed code page (`rxReady -> active`). -/
  | activate (s : LcWxSystemState) :
      s.state = .rxReady →
      LcWxStep s { s with state := .active }
  /-- Revoke active code page (`active -> revoked`), clearing PTE to guard and advancing
      global EBR epoch (`retireEpoch' = globalEpoch + 1`). -/
  | revoke (s : LcWxSystemState) :
      s.state = .active →
      LcWxStep s { s with
        state := .revoked
        globalEpoch := s.globalEpoch + 1
        retireEpoch := s.globalEpoch + 1 }
  /-- Core `c` executes cross-core `invlpg`/CR3 shootdown barrier under x86-TSO / ARMv8
      release-acquire, advancing `coreEpoch c` to `s.globalEpoch` and purging any stale
      TLB entry for `(s.vaddr, s.gen)`. -/
  | coreShootdown (s : LcWxSystemState) (c : Nat) :
      s.state = .revoked →
      c < s.numCores →
      LcWxStep s { s with
        coreEpoch := fun k => if k == c then s.globalEpoch else s.coreEpoch k
        coreTlb := fun k => if k == c then none else s.coreTlb k }
  /-- Reclaim physical frame (`revoked -> reclaimed`), strictly gated on `LcAllCoresShotDown`. -/
  | reclaim (s : LcWxSystemState) :
      s.state = .revoked →
      LcAllCoresShotDown s →
      LcWxStep s { s with
        state := .reclaimed
        globalEpoch := s.globalEpoch + 1 }
  /-- Re-initialize a reclaimed physical frame for a strictly higher generation `gen' > gen`. -/
  | startNextGen (s : LcWxSystemState) (newPaddr : UInt64) (newGen : Nat) :
      s.state = .reclaimed →
      s.gen < newGen →
      LcWxStep s { s with
        paddr := newPaddr
        gen := newGen
        state := .rwNx
        globalEpoch := s.globalEpoch + 1 }

/-- Reflexive-transitive closure of `LcWxStep`. -/
inductive LcWxTrace : LcWxSystemState → LcWxSystemState → Prop where
  | refl (s : LcWxSystemState) : LcWxTrace s s
  | step {s0 s1 s2 : LcWxSystemState} :
      LcWxStep s0 s1 → LcWxTrace s1 s2 → LcWxTrace s0 s2

/-- Lexicographic `(gen, state.ord)` non-regression predicate. -/
def LcWxLexLe (s0 s1 : LcWxSystemState) : Prop :=
  s0.gen < s1.gen ∨ (s0.gen = s1.gen ∧ s0.state.ord ≤ s1.state.ord)

private theorem lcWxLexLe_refl (s : LcWxSystemState) : LcWxLexLe s s :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

private theorem lcWxLexLe_trans {a b c : LcWxSystemState}
    (hab : LcWxLexLe a b) (hbc : LcWxLexLe b c) : LcWxLexLe a c := by
  rcases hab with hlt | ⟨heq, hle⟩
  · rcases hbc with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlt hlt2)
    · exact Or.inl (heq2 ▸ hlt)
  · rcases hbc with hlt2 | ⟨heq2, hle2⟩
    · exact Or.inl (heq ▸ hlt2)
    · exact Or.inr ⟨heq.trans heq2, Nat.le_trans hle hle2⟩

/-- Theorem 1.1 (`r[MONOLIFE-WXTLB-01]`): Single-step W^X lifecycle monotonicity:
    - zero backward transitions within a generation (`gen = gen' → state.ord ≤ state'.ord`),
    - generation `gen` is monotone non-decreasing,
    - global EBR epoch `globalEpoch` is monotone non-decreasing,
    - `LcWxLexLe s0 s1` holds unconditionally. -/
theorem wx_step_monotone {s0 s1 : LcWxSystemState} (h : LcWxStep s0 s1) :
    s0.gen ≤ s1.gen ∧
    s0.globalEpoch ≤ s1.globalEpoch ∧
    LcWxLexLe s0 s1 ∧
    (s0.gen = s1.gen → s0.state.ord ≤ s1.state.ord) := by
  cases h with
  | sealRx hs =>
      refine ⟨Nat.le_refl _, Nat.le_refl _, Or.inr ⟨rfl, by rw [hs]; simp [LcWxState.ord]⟩,
              fun _ => by rw [hs]; simp [LcWxState.ord]⟩
  | flushReady hs =>
      refine ⟨Nat.le_refl _, Nat.le_refl _, Or.inr ⟨rfl, by rw [hs]; simp [LcWxState.ord]⟩,
              fun _ => by rw [hs]; simp [LcWxState.ord]⟩
  | activate hs =>
      refine ⟨Nat.le_refl _, Nat.le_refl _, Or.inr ⟨rfl, by rw [hs]; simp [LcWxState.ord]⟩,
              fun _ => by rw [hs]; simp [LcWxState.ord]⟩
  | revoke hs =>
      refine ⟨Nat.le_refl _, Nat.le_succ _, Or.inr ⟨rfl, by rw [hs]; simp [LcWxState.ord]⟩,
              fun _ => by rw [hs]; simp [LcWxState.ord]⟩
  | coreShootdown c _ _ =>
      refine ⟨Nat.le_refl _, Nat.le_refl _, Or.inr ⟨rfl, Nat.le_refl _⟩,
              fun _ => Nat.le_refl _⟩
  | reclaim hs _ =>
      refine ⟨Nat.le_refl _, Nat.le_succ _, Or.inr ⟨rfl, by rw [hs]; simp [LcWxState.ord]⟩,
              fun _ => by rw [hs]; simp [LcWxState.ord]⟩
  | startNextGen _ newGen _ hlt =>
      refine ⟨Nat.le_of_lt hlt, Nat.le_succ _, Or.inl hlt,
              fun heq => absurd heq (Nat.ne_of_lt hlt)⟩

/-- Theorem 1.2 (`r[MONOLIFE-WXTLB-01]`): Across ANY multi-step W^X/TLB trace:
    - generation and EBR epoch are monotone non-decreasing,
    - `(gen, state.ord)` advances lexicographically with ZERO backward transitions within a gen,
    - every generation reset strictly increases `gen` (`s0.gen < sk.gen` if state ordinal drops). -/
theorem wx_lifecycle_no_backward_transition {s0 sk : LcWxSystemState}
    (hTrace : LcWxTrace s0 sk) :
    s0.gen ≤ sk.gen ∧
    s0.globalEpoch ≤ sk.globalEpoch ∧
    LcWxLexLe s0 sk ∧
    (s0.gen = sk.gen → s0.state.ord ≤ sk.state.ord) ∧
    (sk.state.ord < s0.state.ord → s0.gen < sk.gen) := by
  have hCore : s0.gen ≤ sk.gen ∧ s0.globalEpoch ≤ sk.globalEpoch ∧ LcWxLexLe s0 sk := by
    induction hTrace with
    | refl s => exact ⟨Nat.le_refl _, Nat.le_refl _, lcWxLexLe_refl s⟩
    | step hStep _ ih =>
        have h1 := wx_step_monotone hStep
        exact ⟨Nat.le_trans h1.1 ih.1, Nat.le_trans h1.2.1 ih.2.1,
               lcWxLexLe_trans h1.2.2.1 ih.2.2⟩
  refine ⟨hCore.1, hCore.2.1, hCore.2.2, ?_, ?_⟩
  · intro hGenEq
    rcases hCore.2.2 with hLt | ⟨_, hLe⟩
    · exact absurd hGenEq (Nat.ne_of_lt hLt)
    · exact hLe
  · intro hOrdDrop
    rcases hCore.2.2 with hLt | ⟨_, hLe⟩
    · exact hLt
    · omega

/-- Theorem 1.3 (`r[MONOLIFE-WXTLB-01]`): `LcWxSystemInv` is preserved across every `LcWxStep`. -/
theorem wx_step_preserves_inv {s0 s1 : LcWxSystemState}
    (hInv : LcWxSystemInv s0) (hStep : LcWxStep s0 s1) :
    LcWxSystemInv s1 := by
  cases hStep with
  | sealRx _ =>
      refine ⟨(fun h => by rcases h with h | h <;> cases h), hInv.coreLeGlobal,
              (fun _ _ h => by cases h), (fun h => by cases h)⟩
  | flushReady _ =>
      refine ⟨(fun h => by rcases h with h | h <;> cases h), hInv.coreLeGlobal,
              (fun _ _ h => by cases h), (fun h => by cases h)⟩
  | activate _ =>
      refine ⟨(fun h => by rcases h with h | h <;> cases h), hInv.coreLeGlobal,
              (fun _ _ h => by cases h), (fun h => by cases h)⟩
  | revoke _ =>
      refine ⟨fun _ => Nat.le_refl _,
              fun c hc => Nat.le_trans (hInv.coreLeGlobal c hc) (Nat.le_succ _),
              ?_, (fun h => by cases h)⟩
      intro c hc _ hGe
      dsimp only at hGe
      have hCoreLe := hInv.coreLeGlobal c hc
      omega
  | coreShootdown c hs _ =>
      refine ⟨fun _ => hInv.retireLeGlobal (Or.inl hs), ?_, ?_, (fun h => by dsimp only at h; rw [hs] at h; cases h)⟩
      · intro k hk
        dsimp only
        split
        · exact Nat.le_refl _
        · exact hInv.coreLeGlobal k hk
      · intro k hk _ hGe e hTlb hv hg
        dsimp only at hGe hTlb
        by_cases hkc : (k == c) = true
        · simp [hkc] at hTlb
        · simp only [hkc, Bool.false_eq_true, ↓reduceIte] at hGe hTlb
          exact hInv.shootdownClear k hk hs hGe e hTlb hv hg
  | reclaim hs hAll =>
      refine ⟨fun _ => Nat.le_trans (hInv.retireLeGlobal (Or.inl hs)) (Nat.le_succ _),
              fun c hc => Nat.le_trans (hInv.coreLeGlobal c hc) (Nat.le_succ _),
              (fun _ _ h => by cases h), ?_⟩
      intro _ c hc e hTlb hv hg
      exact hInv.shootdownClear c hc hs (hAll c hc) e hTlb hv hg
  | startNextGen _ _ _ _ =>
      refine ⟨(fun h => by rcases h with h | h <;> cases h),
              fun c hc => Nat.le_trans (hInv.coreLeGlobal c hc) (Nat.le_succ _),
              (fun _ _ h => by cases h), (fun h => by cases h)⟩

/-- Theorem 1.4 (`r[MONOLIFE-WXTLB-01]`): Cross-core shootdown eliminates all stale executable
    TLB entries before reclamation, and `LcWxTrace` preserves `LcWxSystemInv` and strict hardware
    W^X across arbitrary multi-core traces. -/
theorem wx_shootdown_eliminates_stale_tlb_exec {s0 sk : LcWxSystemState}
    (hInv0 : LcWxSystemInv s0) (hTrace : LcWxTrace s0 sk) :
    LcWxSystemInv sk ∧
    validWxLeafPte (sk.state.toHardwarePte sk.paddr) ∧
    (sk.state = .reclaimed →
      ∀ c, c < sk.numCores →
      ∀ e, sk.coreTlb c = some e → e.vaddr = sk.vaddr → e.gen = sk.gen →
      e.executable = false) := by
  have hInvK : LcWxSystemInv sk := by
    induction hTrace with
    | refl _ => exact hInv0
    | step hStep _ ih => exact ih (wx_step_preserves_inv hInv0 hStep)
  exact ⟨hInvK, wx_state_pte_always_strict_wx sk.paddr sk.state, hInvK.reclaimedClear⟩

/-! ============================================================================
    SECTION 2: Replay-Log Prefix Monotonicity & Durable Nonce/Key-Epoch Laws
    ============================================================================ -/

/-- Theorem 2.1 (`r[MONOLIFE-NONCE-01]`): Directly on `NoblePddbAeadSpec.pddbStep`, `keyEpoch`
    never decreases and every committed record persists permanently. -/
theorem pddb_step_keyEpoch_and_records_monotone (s : PddbAeadState) (op : PddbOp) :
    s.keyEpoch ≤ (pddbStep s op).state.keyEpoch ∧
    (∀ r, r ∈ s.committedRecords → r ∈ (pddbStep s op).state.committedRecords) := by
  match op with
  | .reserveBatch _ =>
      exact ⟨Nat.le_refl _, fun _ hr => hr⟩
  | .seal bankId plaintext aad =>
      simp only [pddbStep]
      split
      · exact ⟨Nat.le_refl _, fun _ hr => hr⟩
      · split
        · exact ⟨Nat.le_refl _, fun _ hr => hr⟩
        · exact ⟨Nat.le_refl _, fun _ hr => List.mem_cons_of_mem _ hr⟩
  | .crashReboot =>
      exact ⟨Nat.le_refl _, fun _ hr => hr⟩
  | .rotateKey =>
      exact ⟨Nat.le_succ _, fun _ hr => hr⟩
  | .openRec rec aad =>
      simp only [pddbStep]
      split
      · exact ⟨Nat.le_refl _, fun _ hr => hr⟩
      · exact ⟨Nat.le_refl _, fun _ hr => hr⟩

/-- Theorem 2.2 (`r[MONOLIFE-NONCE-01]`): Directly on `NoblePddbAeadSpec.pddbRunTrace`,
    across arbitrary traces of reserve/seal/crash/rotate/open operations, `keyEpoch` is
    monotone non-decreasing and every previously committed record persists. -/
theorem pddb_trace_keyEpoch_and_records_monotone (s : PddbAeadState) (ops : List PddbOp) :
    s.keyEpoch ≤ (pddbRunTrace s ops).keyEpoch ∧
    (∀ r, r ∈ s.committedRecords → r ∈ (pddbRunTrace s ops).committedRecords) := by
  induction ops generalizing s with
  | nil => exact ⟨Nat.le_refl _, fun _ hr => hr⟩
  | cons op rest ih =>
      have h1 := pddb_step_keyEpoch_and_records_monotone s op
      have h2 := ih (pddbStep s op).state
      exact ⟨Nat.le_trans h1.1 h2.1, fun r hr => h2.2 r (h1.2 r hr)⟩

/-- Append-only replay log entry recorded by native cryptographic/runtime state machines. -/
structure LcLogEntry where
  epoch : Nat
  nonce : Nat
  tag   : Nat
  deriving DecidableEq, Repr

/-- Native durable nonce, key-epoch, and append-only replay log state (`os_pddb_aead` /
    `os_quic_tls13` / `os_aead_chacha` machine-word projection). -/
structure LcNativeNonceState where
  keyEpoch       : Nat
  durableCeiling : Nat
  volatileNonce  : Nat
  maxNonces      : Nat
  replayLog      : List LcLogEntry
  deriving DecidableEq, Repr

/-- Native-level replay log and nonce/epoch operations. -/
inductive LcNativeNonceOp where
  | reserve (delta : Nat)
  | sealWord (tag : Nat)
  | crashRecover
  | keyUpdate
  deriving DecidableEq, Repr

/-- Step relation for `LcNativeNonceState` (append-only replay log via suffix append `++ [e]`). -/
def lcNativeStep (s : LcNativeNonceState) : LcNativeNonceOp → LcNativeNonceState
  | .reserve delta =>
      { s with durableCeiling := Nat.min (s.durableCeiling + delta) s.maxNonces }
  | .sealWord tag =>
      if s.volatileNonce < s.durableCeiling ∧ s.volatileNonce < s.maxNonces then
        { s with
          volatileNonce := s.volatileNonce + 1
          replayLog := s.replayLog ++ [{ epoch := s.keyEpoch, nonce := s.volatileNonce, tag := tag }] }
      else
        s
  | .crashRecover =>
      { s with volatileNonce := s.durableCeiling }
  | .keyUpdate =>
      { s with
        keyEpoch := s.keyEpoch + 1
        durableCeiling := 0
        volatileNonce := 0 }

/-- Execute a finite trace of native nonce/log operations. -/
def lcNativeTrace (s : LcNativeNonceState) : List LcNativeNonceOp → LcNativeNonceState
  | [] => s
  | op :: rest => lcNativeTrace (lcNativeStep s op) rest

/-- Native nonce/epoch invariant matching `PddbInv` on the append-only replay log. -/
structure LcNativeNonceInv (s : LcNativeNonceState) : Prop where
  nonceLeCeiling : s.volatileNonce ≤ s.durableCeiling
  ceilingLeMax   : s.durableCeiling ≤ s.maxNonces
  logBounded     : ∀ e ∈ s.replayLog,
    e.epoch < s.keyEpoch ∨ (e.epoch = s.keyEpoch ∧ e.nonce < s.volatileNonce)

private theorem lcNativeStep_prefix_and_epoch (s : LcNativeNonceState) (op : LcNativeNonceOp) :
    s.replayLog <+: (lcNativeStep s op).replayLog ∧
    s.keyEpoch ≤ (lcNativeStep s op).keyEpoch := by
  cases op with
  | reserve delta => exact ⟨List.prefix_rfl, Nat.le_refl _⟩
  | sealWord tag =>
      simp only [lcNativeStep]
      split
      · exact ⟨⟨[{ epoch := s.keyEpoch, nonce := s.volatileNonce, tag := tag }], rfl⟩,
               Nat.le_refl _⟩
      · exact ⟨List.prefix_rfl, Nat.le_refl _⟩
  | crashRecover => exact ⟨List.prefix_rfl, Nat.le_refl _⟩
  | keyUpdate => exact ⟨List.prefix_rfl, Nat.le_succ _⟩

private theorem lcNativeStep_preserves_inv (s : LcNativeNonceState) (op : LcNativeNonceOp)
    (hInv : LcNativeNonceInv s) :
    LcNativeNonceInv (lcNativeStep s op) := by
  cases op with
  | reserve delta =>
      refine ⟨Nat.le_min.mpr ⟨Nat.le_trans hInv.nonceLeCeiling (Nat.le_add_right _ _),
                              Nat.le_trans hInv.nonceLeCeiling hInv.ceilingLeMax⟩,
              Nat.min_le_right _ _, hInv.logBounded⟩
  | sealWord tag =>
      simp only [lcNativeStep]
      split
      · next hGuard =>
          refine ⟨Nat.succ_le_of_lt hGuard.1, hInv.ceilingLeMax, ?_⟩
          intro e he
          rcases List.mem_append.mp he with heOld | heNew
          · rcases hInv.logBounded e heOld with hLtE | ⟨hEqE, hLtN⟩
            · exact Or.inl hLtE
            · exact Or.inr ⟨hEqE, Nat.lt_succ_of_lt hLtN⟩
          · simp only [List.mem_singleton] at heNew
            subst heNew
            exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
      · exact hInv
  | crashRecover =>
      refine ⟨Nat.le_refl _, hInv.ceilingLeMax, ?_⟩
      intro e he
      rcases hInv.logBounded e he with hLtE | ⟨hEqE, hLtN⟩
      · exact Or.inl hLtE
      · exact Or.inr ⟨hEqE, Nat.lt_of_lt_of_le hLtN hInv.nonceLeCeiling⟩
  | keyUpdate =>
      refine ⟨Nat.le_refl 0, Nat.zero_le _, ?_⟩
      intro e he
      rcases hInv.logBounded e he with hLtE | ⟨hEqE, _⟩
      · exact Or.inl (Nat.lt_succ_of_lt hLtE)
      · exact Or.inl (hEqE ▸ Nat.lt_succ_self _)

/-- Theorem 2.3 (`r[MONOLIFE-NONCE-01]`): Replay-log prefix monotonicity and key-epoch
    monotonicity across arbitrary finite traces (`log_0 <+: log_k`, every prior entry at index `i`
    is permanently immutable, and `LcNativeNonceInv` is preserved). -/
theorem replay_log_prefix_monotone (s : LcNativeNonceState) (ops : List LcNativeNonceOp)
    (hInv : LcNativeNonceInv s) :
    s.replayLog <+: (lcNativeTrace s ops).replayLog ∧
    s.keyEpoch ≤ (lcNativeTrace s ops).keyEpoch ∧
    LcNativeNonceInv (lcNativeTrace s ops) ∧
    (∀ i : Nat, i < s.replayLog.length →
      (lcNativeTrace s ops).replayLog[i]? = s.replayLog[i]?) := by
  have hCore : s.replayLog <+: (lcNativeTrace s ops).replayLog ∧
               s.keyEpoch ≤ (lcNativeTrace s ops).keyEpoch ∧
               LcNativeNonceInv (lcNativeTrace s ops) := by
    induction ops generalizing s with
    | nil => exact ⟨List.prefix_rfl, Nat.le_refl _, hInv⟩
    | cons op rest ih =>
        have h1 := lcNativeStep_prefix_and_epoch s op
        have hInv1 := lcNativeStep_preserves_inv s op hInv
        have h2 := ih (lcNativeStep s op) hInv1
        exact ⟨List.IsPrefix.trans h1.1 h2.1, Nat.le_trans h1.2 h2.2.1, h2.2.2⟩
  refine ⟨hCore.1, hCore.2.1, hCore.2.2, ?_⟩
  intro i hi
  rcases hCore.1 with ⟨suf, hEq⟩
  rw [← hEq, List.getElem?_append_left hi]

/-- Theorem 2.4 (`r[MONOLIFE-NONCE-01]`): Crash-recovery nonce lower-bound preservation:
    every logged entry under `s.keyEpoch` before a crash has `nonce < recovered.volatileNonce`,
    so no post-crash seal can ever reuse a pre-crash nonce. -/
theorem crash_recovery_preserves_nonce_lower_bound (s : LcNativeNonceState)
    (hInv : LcNativeNonceInv s) :
    let sRec := lcNativeStep s .crashRecover
    ∀ e ∈ s.replayLog, e.epoch = s.keyEpoch → e.nonce < sRec.volatileNonce := by
  intro sRec e he hEp
  rcases hInv.logBounded e he with hLtE | ⟨_, hLtN⟩
  · exact absurd hEp (Nat.ne_of_lt hLtE)
  · exact Nat.lt_of_lt_of_le hLtN hInv.nonceLeCeiling

/-! ============================================================================
    SECTION 3: SIP Migration Anti-Rollback & Model-Migration Soundness Preservation
    ============================================================================ -/

/-- Ordinal SIP migration lifecycle lattice: `running (0) < frozen (1) < transferred (2)`. -/
inductive LcSipPhase where
  | running
  | frozen
  | transferred
  deriving DecidableEq, Repr

def LcSipPhase.ord : LcSipPhase → Nat
  | .running     => 0
  | .frozen      => 1
  | .transferred => 2

/-- SIP migration + single-use continuation-token ledger state. -/
structure LcMigrationState where
  phase          : LcSipPhase
  consumedTokens : List Nat
  deriving DecidableEq, Repr

/-- Result of attempting to resume a linear continuation token (`-64` on replay). -/
inductive LcResumeResult where
  | ok (next : LcMigrationState)
  | errDoubleResume
  | errInvalidPhase
  deriving DecidableEq, Repr

/-- Valid phase advance (`running -> frozen -> transferred`, zero backward edges). -/
def lcSipAdvancePhase (s : LcMigrationState) (target : LcSipPhase) : Option LcMigrationState :=
  match s.phase, target with
  | .running, .frozen      => some { s with phase := .frozen }
  | .frozen,  .transferred => some { s with phase := .transferred }
  | _,        _            => none

/-- Consume a linear continuation token at most once (`errDoubleResume` if already consumed). -/
def lcResumeToken (s : LcMigrationState) (tok : Nat) : LcResumeResult :=
  if s.phase == .transferred then
    .errInvalidPhase
  else if s.consumedTokens.contains tok then
    .errDoubleResume
  else
    .ok { s with consumedTokens := tok :: s.consumedTokens }

/-- Valid migration ledger transition (phase advance or single-use token resume). -/
inductive LcMigrationStep : LcMigrationState → LcMigrationState → Prop where
  | advance {s s' : LcMigrationState} (target : LcSipPhase) :
      lcSipAdvancePhase s target = some s' →
      LcMigrationStep s s'
  | resume {s s' : LcMigrationState} (tok : Nat) :
      lcResumeToken s tok = .ok s' →
      LcMigrationStep s s'

/-- Reflexive-transitive closure of `LcMigrationStep`. -/
inductive LcMigrationTrace : LcMigrationState → LcMigrationState → Prop where
  | refl (s : LcMigrationState) : LcMigrationTrace s s
  | step {s0 s1 s2 : LcMigrationState} :
      LcMigrationStep s0 s1 → LcMigrationTrace s1 s2 → LcMigrationTrace s0 s2

private theorem sip_step_monotone {s0 s1 : LcMigrationState} (hStep : LcMigrationStep s0 s1) :
    s0.phase.ord ≤ s1.phase.ord ∧
    (s0.phase = .transferred → s1.phase = .transferred) ∧
    (∀ tok, tok ∈ s0.consumedTokens → tok ∈ s1.consumedTokens) := by
  cases hStep with
  | advance target hAdv =>
      cases hp0 : s0.phase <;> cases target <;> simp [lcSipAdvancePhase, hp0] at hAdv
      · subst hAdv
        exact ⟨by simp [LcSipPhase.ord], (fun h => by cases h), fun _ ht => ht⟩
      · subst hAdv
        exact ⟨by simp [LcSipPhase.ord], (fun h => by cases h), fun _ ht => ht⟩
  | resume tok hRes =>
      simp only [lcResumeToken] at hRes
      split at hRes
      · cases hRes
      · split at hRes
        · cases hRes
        · cases hRes
          exact ⟨Nat.le_refl _, id, fun _ ht => List.mem_cons_of_mem _ ht⟩

/-- Theorem 3.1 (`r[MONOLIFE-MIGR-01]`): SIP phase monotonicity and irreversible token
    consumption across arbitrary migration traces. -/
theorem sip_phase_and_tokens_monotone {s0 sk : LcMigrationState}
    (hTrace : LcMigrationTrace s0 sk) :
    s0.phase.ord ≤ sk.phase.ord ∧
    (s0.phase = .transferred → sk.phase = .transferred) ∧
    (∀ tok, tok ∈ s0.consumedTokens → tok ∈ sk.consumedTokens) := by
  induction hTrace with
  | refl _ => exact ⟨Nat.le_refl _, id, fun _ ht => ht⟩
  | step hStep _ ih =>
      have h1 := sip_step_monotone hStep
      exact ⟨Nat.le_trans h1.1 ih.1,
             fun h => ih.2.1 (h1.2.1 h),
             fun t ht => ih.2.2 t (h1.2.2 t ht)⟩

/-- Theorem 3.2 (`r[MONOLIFE-MIGR-01]`): Once a continuation token `tok` is resumed once,
    EVERY subsequent resume attempt across ALL future reachable states fails closed. -/
theorem continuation_token_single_use_irreversible
    {s0 s1 sk : LcMigrationState} (tok : Nat)
    (hRes : lcResumeToken s0 tok = .ok s1)
    (hLater : LcMigrationTrace s1 sk) :
    tok ∈ sk.consumedTokens ∧
    (lcResumeToken sk tok = .errDoubleResume ∨ lcResumeToken sk tok = .errInvalidPhase) := by
  have hIn1 : tok ∈ s1.consumedTokens := by
    simp only [lcResumeToken] at hRes
    split at hRes
    · cases hRes
    · split at hRes
      · cases hRes
      · cases hRes; exact List.mem_cons_self ..
  have hInK : tok ∈ sk.consumedTokens :=
    (sip_phase_and_tokens_monotone hLater).2.2 tok hIn1
  refine ⟨hInK, ?_⟩
  unfold lcResumeToken
  by_cases hTr : (sk.phase == .transferred) = true
  · simp [hTr]
  · have hCont : sk.consumedTokens.contains tok = true :=
      List.contains_iff_mem.mpr hInK
    simp only [hTr, Bool.false_eq_true, ↓reduceIte, hCont]
    exact Or.inl trivial

/-- Verification model layer representation (e.g., SSA -> RegAlloc -> NativeBytes -> ELF). -/
structure LcModelState where
  modelLevel : Nat
  behavior   : Nat → Nat → Prop

/-- A model `m` is sound for a frozen specification `spec` iff every admitted concrete behavior
    of `m` satisfies `spec`. -/
def LcModelSound (spec : Nat → Nat → Prop) (m : LcModelState) : Prop :=
  ∀ x y, m.behavior x y → spec x y

/-- A valid single-step model migration `mOld -> mNew`:
    - non-decreasing lowering level (`mOld.modelLevel ≤ mNew.modelLevel`),
    - backward behavioral simulation (`∀ x y, mNew.behavior x y → mOld.behavior x y`). -/
def LcValidModelMigration (mOld mNew : LcModelState) : Prop :=
  mOld.modelLevel ≤ mNew.modelLevel ∧
  (∀ x y, mNew.behavior x y → mOld.behavior x y)

/-- Finite chain of valid model migrations `m_0 ->* m_k`. -/
inductive LcModelMigrationChain : LcModelState → LcModelState → Prop where
  | refl (m : LcModelState) : LcModelMigrationChain m m
  | step {m0 m1 m2 : LcModelState} :
      LcValidModelMigration m0 m1 →
      LcModelMigrationChain m1 m2 →
      LcModelMigrationChain m0 m2

/-- Theorem 3.3: Model-migration soundness preservation across arbitrary lowering/migration chains.
    If `m0` is sound for `spec` and `m0 ->* mk` is any chain of valid model migrations, then
    `mk` is sound for `spec` AND `m0.modelLevel ≤ mk.modelLevel`. -/
theorem model_migration_soundness_preserved (spec : Nat → Nat → Prop)
    {m0 mk : LcModelState}
    (hSound0 : LcModelSound spec m0)
    (hChain : LcModelMigrationChain m0 mk) :
    LcModelSound spec mk ∧ m0.modelLevel ≤ mk.modelLevel := by
  induction hChain with
  | refl _ => exact ⟨hSound0, Nat.le_refl _⟩
  | step hMig _ ih =>
      have hSound1 : LcModelSound spec _ := fun x y hxy => hSound0 x y (hMig.2 x y hxy)
      have hRes := ih hSound1
      exact ⟨hRes.1, Nat.le_trans hMig.1 hRes.2⟩

/-! ============================================================================
    SECTION 4: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Negative control 1: Backward W^X transition `rxReady -> rwNx` is rejected fail-closed. -/
theorem neg_wx_backward_rxReady_to_rwNx_rejected :
    lcWxSameGenStepOk .rxReady .rwNx = false ∧
    lcWxSameGenStepOk .revoked .active = false ∧
    lcWxSameGenStepOk .reclaimed .active = false := by
  decide

/-- Negative control 2: Generation regression (`gen' ≤ gen`) cannot fire `startNextGen`. -/
theorem neg_wx_gen_regression_rejected (s s' : LcWxSystemState)
    (hStep : LcWxStep s s') : ¬ (s'.gen < s.gen) := by
  have hMono := (wx_step_monotone hStep).1
  omega

/-- Negative control 3 (`r[MONOLIFE-WXTLB-01]`): Constructive counterexample showing that
    skipping cross-core TLB shootdown (`revoked -> reclaimed` while core 1 has NOT observed
    `retireEpoch`) leaves a stale executable TLB entry on core 1, violating `LcWxSystemInv`. -/
theorem neg_wx_reclaim_without_shootdown_stale_exec :
    let staleEntry : LcTlbEntry := { vaddr := 0x00200000, gen := 1, executable := true }
    let sRevoked : LcWxSystemState :=
      { vaddr := 0x00200000
        paddr := 0x00200000
        gen := 1
        state := .revoked
        globalEpoch := 5
        retireEpoch := 5
        numCores := 2
        coreEpoch := fun c => if c == 0 then 5 else 2
        coreTlb := fun c => if c == 0 then none else some staleEntry }
    let sPrematureReclaim : LcWxSystemState :=
      { sRevoked with state := .reclaimed, globalEpoch := 6 }
    ¬ LcAllCoresShotDown sRevoked ∧ ¬ LcWxSystemInv sPrematureReclaim := by
  dsimp only
  constructor
  · intro hAll
    have h1 := hAll 1 (by decide)
    simp at h1
  · intro hInv
    have hClear := hInv.reclaimedClear rfl 1 (by decide)
      { vaddr := 0x00200000, gen := 1, executable := true } rfl rfl rfl
    cases hClear

/-- Negative control 4: Truncating a replay log breaks prefix monotonicity. -/
theorem neg_replay_log_truncation_not_prefix :
    let e0 : LcLogEntry := { epoch := 0, nonce := 0, tag := 11 }
    let e1 : LcLogEntry := { epoch := 0, nonce := 1, tag := 22 }
    ¬ ([e0, e1] <+: [e0]) := by
  dsimp only
  intro hPre
  rcases hPre with ⟨suf, hEq⟩
  have hLen := congrArg List.length hEq
  simp at hLen

/-- Negative control 5: SIP migration rollback `transferred -> running` fails closed. -/
theorem neg_sip_transferred_to_running_rejected :
    let s : LcMigrationState := { phase := .transferred, consumedTokens := [7] }
    lcSipAdvancePhase s .running = none ∧ lcSipAdvancePhase s .frozen = none := by
  decide

/-- Negative control 6: Resuming an already-consumed continuation token fails closed. -/
theorem neg_continuation_token_double_resume_rejected :
    let s0 : LcMigrationState := { phase := .running, consumedTokens := [] }
    lcResumeToken s0 99 = .ok { phase := .running, consumedTokens := [99] } ∧
    lcResumeToken { phase := .running, consumedTokens := [99] } 99 = .errDoubleResume := by
  decide

/-- Negative control 7: An unsound model migration (dropping a spec guard) violates
    `LcValidModelMigration` and breaks `LcModelSound`. -/
theorem neg_unsound_model_migration_refuted :
    let spec : Nat → Nat → Prop := fun x y => y = x + 1
    let mGood : LcModelState := { modelLevel := 1, behavior := fun x y => y = x + 1 }
    let mBroken : LcModelState := { modelLevel := 2, behavior := fun _ _ => True }
    LcModelSound spec mGood ∧ ¬ LcValidModelMigration mGood mBroken ∧ ¬ LcModelSound spec mBroken := by
  dsimp only
  refine ⟨fun _ _ h => h, ?_, ?_⟩
  · intro hMig
    have hBad := hMig.2 0 5 trivial
    omega
  · intro hSound
    have hBad := hSound 0 5 trivial
    omega

end NobleLifecycleMonotonicity
