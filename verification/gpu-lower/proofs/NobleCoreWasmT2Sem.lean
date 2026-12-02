/-!
# Noble Core (`Theories #5 + #6 + Hourglass`) & Lean `T2` WASM 1.0 Validator

Standalone pure Lean 4.35 formalization (`0 sorryAx`, `0` native `bv_decide` axioms —
strictly `["propext", "Classical.choice", "Quot.sound"]`) proving:

1. **Hourglass Top Half (`elaborateCore_sound`)**:
   Mechanical elaboration of the `CoreExpr` `UInt32` expression subset (scalar `UInt32` ops +
   `ite`, rank-1 POD layout queries `sizeofT`/`offsetofT` via explicit `LayoutDict` dictionaries,
   defunctionalized closures `applyClosure` over `ClosureTag`, and statically bounded `for`
   unrolling `boundedFor`) down to the first-order `Noble SSA` waist (`SsaExpr`) preserves
   semantics for ALL `CoreExpr` programs via ONE universal theorem (zero bespoke per-instance
   proofs). Auxiliary `BorrowMode`, `ArenaState`/`Handle`, and `FrameState`/`FrameEvent` types
   model the surrounding POD arena/handle and `step(State, Event)` contracts encoded into
   `CoreExpr` (a borrow-checking type system is not formalized inside `CoreExpr` itself).

2. **OOM Success-Region Contract (`vec_push_success_region_sound` & `always_oom_cheat_refuted`)**:
   For ANY POD layout `T` (`u32`, `u64`, `KvEntry` 16B struct, or any `LayoutDict` with
   `elemSize < 2^32`), whenever `handleGen = arenaGen`, `len < cap`, and `arenaFree ≥ sizeof(T)`,
   `vec_push` MUST return `Ok (0)` and advance `(len, arenaFree)` — mathematically refuting an
   `"always return Err(OOM)"` cheat (`always_oom_cheat_refuted`), while rejecting stale handles
   fail-closed (`vec_push_stale_handle_rejected`).

3. **Bounded `step(State, Event)` & Rejected-Frame Invariance (`frame_step_rejected_invariance`)**:
   Proves `NeedMore (1)` and `Invalid (2)` frames NEVER mutate state, while `Accepted (0)` frames
   advance all 4 state fields deterministically.

4. **Hourglass Bottom Half — Generic `T2` WASM 1.0 Validator (`validateWasmT2_sound`, `validateCoreToWasmT2_sound`)**:
   Real byte-level WebAssembly 1.0 decoder (ULEB128 + canonical SLEB128 + exact WASM 1.0 opcodes),
   explicit import-boundary capability policy, stack-machine semantics, and ONE generic symbolic
   stack validator certifying exact emitted `.wasm` bytecode bodies for 3 distinct `Vec<T>`
   instantiations (`u32`, `u64`, `KvEntry` 16B struct), the portable `frame_step` handler, and
   a defunctionalized closure + bounded `for` loop — plus 6 fail-closed negative controls.

5. **Honest Verification Tier Disclosure**:
   Every certified WASM artifact carries `VerificationTier.T2_WASM_BYTECODE` with
   `hostWasmJitOutsideLeanTcb = true`: Lean 4.35 + `nanoda_bin` (8 MB stack) +
   `leanchecker-paranoid --fresh` certify Core→SSA elaboration and exact WASM 1.0 bytecode
   semantics; the host WASM JIT (Bun/browser/Wasmtime) remains explicitly outside the Lean TCB.
-/

namespace NobleCoreWasmT2Sem

/-! ## 1. Honest Verification Tiers, POD Layouts, Borrows, Arena/Handle & Noble Core AST -/

/-- Pluggable ISA / compute-fabric verification tiers. -/
inductive VerificationTier where
  | T1_NATIVE_BYTES
  | T1_RTL_HARDWARE
  | T2_WASM_BYTECODE
  | T3_ACCEL_IR
  deriving DecidableEq, Repr

/-- Explicit TCB boundary record for `T2` WASM bytecode verification. -/
structure WasmT2TrustBoundary where
  tier : VerificationTier := .T2_WASM_BYTECODE
  wasmBytecodeVerifiedByLean : Bool := true
  hostWasmJitOutsideLeanTcb : Bool := true
  deriving DecidableEq, Repr

/-- Canonical `T2` trust boundary disclosure. -/
def canonicalWasmT2Boundary : WasmT2TrustBoundary :=
  { tier := .T2_WASM_BYTECODE
    wasmBytecodeVerifiedByLean := true
    hostWasmJitOutsideLeanTcb := true }

/-- Second-class borrow modes (`let` immutable, `inout` exclusive mutable, `sink` linear move). -/
inductive BorrowMode where
  | letRo
  | inoutMut
  | sinkMove
  deriving DecidableEq, Repr

/-- POD struct field descriptor (offset and byte width; strictly pointer-free). -/
structure PodField where
  name : String
  offset : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Explicit hash-addressed layout dictionary passed to rank-1 generic `Noble Core` templates. -/
structure LayoutDict where
  layoutId : Nat
  elemSize : Nat
  elemAlign : Nat
  isPod : Bool
  fields : List PodField
  deriving DecidableEq, Repr

/-- Look up a POD field byte offset by field index (`0` if out of range). -/
def LayoutDict.fieldOffset (d : LayoutDict) (idx : Nat) : Nat :=
  match d.fields[idx]? with
  | some f => f.offset
  | none => 0

/-- Canonical `u32` layout dictionary (`sizeof = 4, align = 4`). -/
def layoutU32 : LayoutDict :=
  { layoutId := 1, elemSize := 4, elemAlign := 4, isPod := true, fields := [] }

/-- Canonical `u64` layout dictionary (`sizeof = 8, align = 8`). -/
def layoutU64 : LayoutDict :=
  { layoutId := 2, elemSize := 8, elemAlign := 8, isPod := true, fields := [] }

/-- Canonical 16-byte POD struct `KvEntry { key_hash: u64 @ 0, val_tag: u32 @ 8, val_len: u32 @ 12 }`. -/
def layoutKvEntry : LayoutDict :=
  { layoutId := 3
    elemSize := 16
    elemAlign := 8
    isPod := true
    fields := [
      { name := "key_hash", offset := 0, width := 8 },
      { name := "val_tag",  offset := 8, width := 4 },
      { name := "val_len",  offset := 12, width := 4 }
    ] }

/-- POD-only region arena (`Arena<ρ>`): tracks region ID, generation token, and byte budget. -/
structure ArenaState where
  regionId : UInt32
  gen : UInt32
  capBytes : UInt32
  usedBytes : UInt32
  deriving DecidableEq, Repr

/-- Remaining free bytes in an `Arena<ρ>`. -/
def ArenaState.freeBytes (a : ArenaState) : UInt32 :=
  a.capBytes - a.usedBytes

/-- POD index-based handle (`Handle<T, ρ>`): carries generation + slot index, NEVER a raw pointer. -/
structure Handle where
  regionId : UInt32
  gen : UInt32
  slotIdx : UInt32
  layoutId : Nat
  deriving DecidableEq, Repr

/-- Generational liveness predicate for `Handle<T, ρ>` against `Arena<ρ>`. -/
def Handle.isLive (h : Handle) (a : ArenaState) : Bool :=
  (h.regionId == a.regionId) && (h.gen == a.gen)

/-- Defunctionalized closure tags (first-class closures compile to `(tag, env0, env1)` POD triples). -/
inductive ClosureTag where
  | addBias
  | xorMask
  | xorAdd
  | scaleAdd
  deriving DecidableEq, Repr

/-- Total `UInt32` semantics of applying a defunctionalized closure `(tag, env0, env1)` to `arg`. -/
def applyClosureVal : ClosureTag → UInt32 → UInt32 → UInt32 → UInt32
  | .addBias,  env0, _env1, arg => arg + env0
  | .xorMask,  env0, _env1, arg => arg ^^^ env0
  | .xorAdd,   env0, env1,  arg => (arg ^^^ env0) + env1
  | .scaleAdd, env0, env1,  arg => (arg * env0) + env1

/-- Bounded loop evaluator applying a defunctionalized closure `steps` times. -/
def iterClosureVal : Nat → ClosureTag → UInt32 → UInt32 → UInt32 → UInt32
  | 0, _, _, _, acc => acc
  | n + 1, tag, e0, e1, acc =>
      iterClosureVal n tag e0 e1 (applyClosureVal tag e0 e1 acc)

/-- Structured `Noble Core` expression AST:
    includes rank-1 `sizeofT`/`offsetofT`, defunctionalized `applyClosure`, and bounded `for`. -/
inductive CoreExpr where
  | var (idx : Nat)
  | const32 (v : UInt32)
  | add (a b : CoreExpr)
  | sub (a b : CoreExpr)
  | mul (a b : CoreExpr)
  | xor (a b : CoreExpr)
  | band (a b : CoreExpr)
  | eq (a b : CoreExpr)
  | ltU (a b : CoreExpr)
  | geU (a b : CoreExpr)
  | ite (c t e : CoreExpr)
  | sizeofT (dict : LayoutDict)
  | offsetofT (dict : LayoutDict) (fieldIdx : Nat)
  | applyClosure (tag : ClosureTag) (env0 env1 arg : CoreExpr)
  | boundedFor (steps : Nat) (init : CoreExpr) (tag : ClosureTag) (env0 env1 : CoreExpr)
  deriving DecidableEq, Repr

/-- Portable `spec_id` denotational semantics of `CoreExpr` over local `UInt32` environment. -/
def evalCoreExpr (env : Nat → UInt32) : CoreExpr → UInt32
  | .var i => env i
  | .const32 v => v
  | .add a b => evalCoreExpr env a + evalCoreExpr env b
  | .sub a b => evalCoreExpr env a - evalCoreExpr env b
  | .mul a b => evalCoreExpr env a * evalCoreExpr env b
  | .xor a b => evalCoreExpr env a ^^^ evalCoreExpr env b
  | .band a b => evalCoreExpr env a &&& evalCoreExpr env b
  | .eq a b => if evalCoreExpr env a == evalCoreExpr env b then 1 else 0
  | .ltU a b => if evalCoreExpr env a < evalCoreExpr env b then 1 else 0
  | .geU a b => if evalCoreExpr env a >= evalCoreExpr env b then 1 else 0
  | .ite c t e => if evalCoreExpr env c != 0 then evalCoreExpr env t else evalCoreExpr env e
  | .sizeofT dict => UInt32.ofNat dict.elemSize
  | .offsetofT dict idx => UInt32.ofNat (dict.fieldOffset idx)
  | .applyClosure tag e0 e1 arg =>
      applyClosureVal tag (evalCoreExpr env e0) (evalCoreExpr env e1) (evalCoreExpr env arg)
  | .boundedFor steps init tag e0 e1 =>
      iterClosureVal steps tag (evalCoreExpr env e0) (evalCoreExpr env e1) (evalCoreExpr env init)

/-! ## 2. First-Order `Noble SSA` Waist & Universal `elaborateCore_sound` -/

/-- First-order `Noble SSA` waist AST:
    ZERO generics, ZERO struct layout queries, ZERO closures, ZERO loops. -/
inductive SsaExpr where
  | var (idx : Nat)
  | const32 (v : UInt32)
  | add (a b : SsaExpr)
  | sub (a b : SsaExpr)
  | mul (a b : SsaExpr)
  | xor (a b : SsaExpr)
  | band (a b : SsaExpr)
  | eq (a b : SsaExpr)
  | ltU (a b : SsaExpr)
  | geU (a b : SsaExpr)
  | ite (c t e : SsaExpr)
  deriving DecidableEq, Repr

/-- Denotational semantics of the first-order `Noble SSA` waist. -/
def evalSsaExpr (env : Nat → UInt32) : SsaExpr → UInt32
  | .var i => env i
  | .const32 v => v
  | .add a b => evalSsaExpr env a + evalSsaExpr env b
  | .sub a b => evalSsaExpr env a - evalSsaExpr env b
  | .mul a b => evalSsaExpr env a * evalSsaExpr env b
  | .xor a b => evalSsaExpr env a ^^^ evalSsaExpr env b
  | .band a b => evalSsaExpr env a &&& evalSsaExpr env b
  | .eq a b => if evalSsaExpr env a == evalSsaExpr env b then 1 else 0
  | .ltU a b => if evalSsaExpr env a < evalSsaExpr env b then 1 else 0
  | .geU a b => if evalSsaExpr env a >= evalSsaExpr env b then 1 else 0
  | .ite c t e => if evalSsaExpr env c != 0 then evalSsaExpr env t else evalSsaExpr env e

/-- Defunctionalize a closure call into first-order `Noble SSA`. -/
def elaborateClosureSsa : ClosureTag → SsaExpr → SsaExpr → SsaExpr → SsaExpr
  | .addBias,  e0, _e1, arg => .add arg e0
  | .xorMask,  e0, _e1, arg => .xor arg e0
  | .xorAdd,   e0, e1,  arg => .add (.xor arg e0) e1
  | .scaleAdd, e0, e1,  arg => .add (.mul arg e0) e1

/-- Unroll a statically bounded `for` loop into total first-order `Noble SSA`. -/
def elaborateBoundedForSsa : Nat → ClosureTag → SsaExpr → SsaExpr → SsaExpr → SsaExpr
  | 0, _, _, _, acc => acc
  | n + 1, tag, e0, e1, acc =>
      elaborateBoundedForSsa n tag e0 e1 (elaborateClosureSsa tag e0 e1 acc)

/-- Mechanical `Noble Core -> Noble SSA` elaborator:
    monomorphization + POD layout offset resolution + closure defunctionalization +
    bounded loop unrolling. -/
def elaborateCoreExpr : CoreExpr → SsaExpr
  | .var i => .var i
  | .const32 v => .const32 v
  | .add a b => .add (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .sub a b => .sub (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .mul a b => .mul (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .xor a b => .xor (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .band a b => .band (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .eq a b => .eq (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .ltU a b => .ltU (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .geU a b => .geU (elaborateCoreExpr a) (elaborateCoreExpr b)
  | .ite c t e => .ite (elaborateCoreExpr c) (elaborateCoreExpr t) (elaborateCoreExpr e)
  | .sizeofT dict => .const32 (UInt32.ofNat dict.elemSize)
  | .offsetofT dict idx => .const32 (UInt32.ofNat (dict.fieldOffset idx))
  | .applyClosure tag e0 e1 arg =>
      elaborateClosureSsa tag (elaborateCoreExpr e0) (elaborateCoreExpr e1) (elaborateCoreExpr arg)
  | .boundedFor steps init tag e0 e1 =>
      elaborateBoundedForSsa steps tag (elaborateCoreExpr e0) (elaborateCoreExpr e1)
        (elaborateCoreExpr init)

private theorem elaborateClosureSsa_sound (tag : ClosureTag) (e0 e1 arg : SsaExpr)
    (env : Nat → UInt32) :
    evalSsaExpr env (elaborateClosureSsa tag e0 e1 arg) =
      applyClosureVal tag (evalSsaExpr env e0) (evalSsaExpr env e1) (evalSsaExpr env arg) := by
  cases tag <;> rfl

private theorem elaborateBoundedForSsa_sound (steps : Nat) (tag : ClosureTag)
    (e0 e1 : SsaExpr) (env : Nat → UInt32) :
    ∀ acc : SsaExpr,
      evalSsaExpr env (elaborateBoundedForSsa steps tag e0 e1 acc) =
        iterClosureVal steps tag (evalSsaExpr env e0) (evalSsaExpr env e1) (evalSsaExpr env acc) := by
  induction steps with
  | zero =>
      intro acc
      rfl
  | succ n ih =>
      intro acc
      simp only [elaborateBoundedForSsa, iterClosureVal]
      rw [ih (elaborateClosureSsa tag e0 e1 acc), elaborateClosureSsa_sound]

/-- **Universal Core→SSA Elaboration Soundness Theorem (`elaborateCore_sound`)**:
    For EVERY `CoreExpr` (any rank-1 `LayoutDict`, any struct field offset, any defunctionalized
    closure, any statically bounded `for` loop) and EVERY environment `env`,
    `elaborateCoreExpr` preserves the exact `spec_id` semantics! -/
theorem elaborateCore_sound (e : CoreExpr) (env : Nat → UInt32) :
    evalSsaExpr env (elaborateCoreExpr e) = evalCoreExpr env e := by
  induction e with
  | var i => rfl
  | const32 v => rfl
  | add a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | sub a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | mul a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | xor a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | band a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | eq a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | ltU a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | geU a b iha ihb => simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, iha, ihb]
  | ite c t f ihc iht ihf =>
      simp only [elaborateCoreExpr, evalSsaExpr, evalCoreExpr, ihc, iht, ihf]
  | sizeofT dict => rfl
  | offsetofT dict idx => rfl
  | applyClosure tag e0 e1 arg ih0 ih1 iha =>
      simp only [elaborateCoreExpr, evalCoreExpr]
      rw [elaborateClosureSsa_sound, ih0, ih1, iha]
  | boundedFor steps init tag e0 e1 ihi ih0 ih1 =>
      simp only [elaborateCoreExpr, evalCoreExpr]
      rw [elaborateBoundedForSsa_sound, ihi, ih0, ih1]

/-! ## 3. Rank-1 Parametric `Vec<T, ρ>`, OOM Success-Region Contract & Cheat Refutation -/

/-- Local environment constructor for `vec_push_*`:
    `0 = len`, `1 = cap`, `2 = arena_free`, `3 = arena_gen`, `4 = handle_gen`. -/
def vecPushEnv (len cap arenaFree arenaGen handleGen : UInt32) : Nat → UInt32
  | 0 => len
  | 1 => cap
  | 2 => arenaFree
  | 3 => arenaGen
  | 4 => handleGen
  | _ => 0

/-- Rank-1 generic `vec_push_status<T: Pod, ρ>` template in `Noble Core`:
    `0 = Ok`, `1 = ErrOom`, `2 = ErrFull`, `3 = ErrStaleRegion`. -/
def coreVecPushStatus (dict : LayoutDict) : CoreExpr :=
  .ite (.eq (.var 4) (.var 3))
    (.ite (.ltU (.var 0) (.var 1))
      (.ite (.geU (.var 2) (.sizeofT dict))
        (.const32 0)
        (.const32 1))
      (.const32 2))
    (.const32 3)

/-- Rank-1 generic `vec_push_new_len<T: Pod, ρ>` template. -/
def coreVecPushNewLen (dict : LayoutDict) : CoreExpr :=
  .ite (.eq (.var 4) (.var 3))
    (.ite (.ltU (.var 0) (.var 1))
      (.ite (.geU (.var 2) (.sizeofT dict))
        (.add (.var 0) (.const32 1))
        (.var 0))
      (.var 0))
    (.var 0)

/-- Rank-1 generic `vec_push_new_free<T: Pod, ρ>` template. -/
def coreVecPushNewFree (dict : LayoutDict) : CoreExpr :=
  .ite (.eq (.var 4) (.var 3))
    (.ite (.ltU (.var 0) (.var 1))
      (.ite (.geU (.var 2) (.sizeofT dict))
        (.sub (.var 2) (.sizeofT dict))
        (.var 2))
      (.var 2))
    (.var 2)

/-- Rank-1 generic element byte offset `idx * sizeof(T)`. -/
def coreVecPushElemOffset (dict : LayoutDict) : CoreExpr :=
  .mul (.var 0) (.sizeofT dict)

/-- POD struct field offset expression `(idx * sizeof(KvEntry)) + offsetof(KvEntry, val_len)`. -/
def coreKvEntryValLenOffset : CoreExpr :=
  .add (.mul (.var 0) (.sizeofT layoutKvEntry)) (.offsetofT layoutKvEntry 2)

/-- **OOM Success-Region Contract Theorem (`vec_push_success_region_sound`)**:
    For ANY POD layout dictionary `dict` (`elemSize < 2^32`), whenever the handle is live
    (`handleGen = arenaGen`), `len < cap`, and `arenaFree ≥ sizeof(T)`, BOTH `Noble Core` and the
    elaborated `Noble SSA` MUST return `Ok (0)`, advance `len → len + 1`, and consume exactly
    `sizeof(T)` bytes from `arenaFree`. -/
theorem vec_push_success_region_sound
    (dict : LayoutDict) (hSize : dict.elemSize < 4294967296)
    (len cap arenaFree gen : UInt32)
    (hCap : len.toNat < cap.toNat)
    (hFree : dict.elemSize ≤ arenaFree.toNat) :
    let env := vecPushEnv len cap arenaFree gen gen
    evalCoreExpr env (coreVecPushStatus dict) = 0 ∧
    evalSsaExpr env (elaborateCoreExpr (coreVecPushStatus dict)) = 0 ∧
    evalCoreExpr env (coreVecPushNewLen dict) = len + 1 ∧
    evalCoreExpr env (coreVecPushNewFree dict) = arenaFree - UInt32.ofNat dict.elemSize := by
  have hLt : len < cap := by
    exact UInt32.lt_iff_toNat_lt.mpr hCap
  have hOfNat : (UInt32.ofNat dict.elemSize).toNat = dict.elemSize := by
    simp [Nat.mod_eq_of_lt hSize]
  have hGe : UInt32.ofNat dict.elemSize ≤ arenaFree := by
    exact UInt32.le_iff_toNat_le.mpr (by rw [hOfNat]; exact hFree)
  have hCoreStatus : evalCoreExpr (vecPushEnv len cap arenaFree gen gen) (coreVecPushStatus dict) = 0 := by
    simp [coreVecPushStatus, evalCoreExpr, vecPushEnv, hLt, hGe]
  have hSsaStatus : evalSsaExpr (vecPushEnv len cap arenaFree gen gen)
      (elaborateCoreExpr (coreVecPushStatus dict)) = 0 := by
    rw [elaborateCore_sound]
    exact hCoreStatus
  have hNewLen : evalCoreExpr (vecPushEnv len cap arenaFree gen gen) (coreVecPushNewLen dict) = len + 1 := by
    simp [coreVecPushNewLen, evalCoreExpr, vecPushEnv, hLt, hGe]
  have hNewFree : evalCoreExpr (vecPushEnv len cap arenaFree gen gen) (coreVecPushNewFree dict) =
      arenaFree - UInt32.ofNat dict.elemSize := by
    simp [coreVecPushNewFree, evalCoreExpr, vecPushEnv, hLt, hGe]
  exact ⟨hCoreStatus, hSsaStatus, hNewLen, hNewFree⟩

/-- **Stale-Handle Fail-Closed Theorem (`vec_push_stale_handle_rejected`)**:
    Whenever `handleGen ≠ arenaGen`, `vec_push` returns `ErrStaleRegion (3)` and leaves
    `len` and `arenaFree` strictly unmodified. -/
theorem vec_push_stale_handle_rejected
    (dict : LayoutDict) (len cap arenaFree arenaGen handleGen : UInt32)
    (hStale : handleGen ≠ arenaGen) :
    let env := vecPushEnv len cap arenaFree arenaGen handleGen
    evalCoreExpr env (coreVecPushStatus dict) = 3 ∧
    evalCoreExpr env (coreVecPushNewLen dict) = len ∧
    evalCoreExpr env (coreVecPushNewFree dict) = arenaFree := by
  have hBeq : (handleGen == arenaGen) = false := beq_false_of_ne hStale
  simp [coreVecPushStatus, coreVecPushNewLen, coreVecPushNewFree, evalCoreExpr, vecPushEnv, hBeq]

/-- Malicious `"always return Err(OOM)"` cheat implementation (`const32 1`). -/
def alwaysOomCheat : CoreExpr := .const32 1

/-- OOM Success-Region contract predicate: an implementation `impl` satisfies the success region
    for layout `dict` iff every valid `(len < cap ∧ arenaFree ≥ sizeof(T))` call returns `Ok (0)`. -/
def satisfiesOomSuccessRegion (dict : LayoutDict) (impl : CoreExpr) : Prop :=
  ∀ (len cap arenaFree gen : UInt32),
    len.toNat < cap.toNat →
    dict.elemSize ≤ arenaFree.toNat →
    evalCoreExpr (vecPushEnv len cap arenaFree gen gen) impl = 0

/-- **Refutation of `"always return Err(OOM)"` Cheat (`always_oom_cheat_refuted`)**:
    For ANY POD layout with `elemSize ≤ 1024` (including `u32`, `u64`, and 16B `KvEntry`),
    `alwaysOomCheat` mathematically CANNOT satisfy `satisfiesOomSuccessRegion`. -/
theorem always_oom_cheat_refuted (dict : LayoutDict) (hSmall : dict.elemSize ≤ 1024) :
    ¬ satisfiesOomSuccessRegion dict alwaysOomCheat := by
  intro hSat
  have h0 : evalCoreExpr (vecPushEnv 0 4 1024 1 1) alwaysOomCheat = 0 :=
    hSat 0 4 1024 1 (by decide) (by simpa using hSmall)
  have h1 : evalCoreExpr (vecPushEnv 0 4 1024 1 1) alwaysOomCheat = 1 := rfl
  rw [h1] at h0
  exact absurd h0 (by decide)

/-! ## 4. Portable Bounded Frame-Transition `step(State, Event)` & Rejected-Frame Invariance -/

/-- Canonical frame magic constant `"NB"` (`0x4E42 = 20034`). -/
def FRAME_MAGIC : UInt32 := 0x4E42

/-- Local environment constructor for `frame_step_*`:
    `0 = frameLen`, `1 = magic`, `2 = payload`, `3 = expectedCksum`, `4 = stateField`. -/
def frameStepEnv (frameLen magic payload expectedCksum stateField : UInt32) : Nat → UInt32
  | 0 => frameLen
  | 1 => magic
  | 2 => payload
  | 3 => expectedCksum
  | 4 => stateField
  | _ => 0

/-- Validity condition `(magic == 0x4E42) & (((payload ^ magic) & 0xFFFF) == expectedCksum)`. -/
def coreFrameValidCond : CoreExpr :=
  .band
    (.eq (.var 1) (.const32 FRAME_MAGIC))
    (.eq (.band (.xor (.var 2) (.var 1)) (.const32 0xFFFF)) (.var 3))

/-- `frame_step_status`: `0 = Accepted`, `1 = NeedMore`, `2 = Invalid`. -/
def coreFrameStepStatus : CoreExpr :=
  .ite (.ltU (.var 0) (.const32 8))
    (.const32 1)
    (.ite coreFrameValidCond (.const32 0) (.const32 2))

/-- `frame_step_next_acc_hash`: advances `(accHash ^ payload) + magic` iff `Accepted`. -/
def coreFrameStepNextAccHash : CoreExpr :=
  .ite (.ltU (.var 0) (.const32 8))
    (.var 4)
    (.ite coreFrameValidCond (.add (.xor (.var 4) (.var 2)) (.var 1)) (.var 4))

/-- `frame_step_next_count`: advances `count + 1` iff `Accepted`. -/
def coreFrameStepNextCount : CoreExpr :=
  .ite (.ltU (.var 0) (.const32 8))
    (.var 4)
    (.ite coreFrameValidCond (.add (.var 4) (.const32 1)) (.var 4))

/-- `frame_step_next_kv_val`: writes `payload` iff `Accepted`. -/
def coreFrameStepNextKvVal : CoreExpr :=
  .ite (.ltU (.var 0) (.const32 8))
    (.var 4)
    (.ite coreFrameValidCond (.var 2) (.var 4))

/-- `frame_step_next_seq`: advances `seq + 1` iff `Accepted`. -/
def coreFrameStepNextSeq : CoreExpr :=
  .ite (.ltU (.var 0) (.const32 8))
    (.var 4)
    (.ite coreFrameValidCond (.add (.var 4) (.const32 1)) (.var 4))

/-- Structured 4-field state for `step(State, Event)`. -/
structure FrameState where
  accHash : UInt32
  count : UInt32
  kvVal : UInt32
  seq : UInt32
  deriving DecidableEq, Repr

/-- Structured event for `step(State, Event)`. -/
structure FrameEvent where
  frameLen : UInt32
  magic : UInt32
  payload : UInt32
  expectedCksum : UInt32
  deriving DecidableEq, Repr

/-- Pure `Noble Core` execution of `step(State, Event) -> (status, nextState)`. -/
def evalFrameStep (st : FrameState) (ev : FrameEvent) : UInt32 × FrameState :=
  let status := evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum 0)
    coreFrameStepStatus
  let nextAcc := evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.accHash)
    coreFrameStepNextAccHash
  let nextCnt := evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.count)
    coreFrameStepNextCount
  let nextKv  := evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.kvVal)
    coreFrameStepNextKvVal
  let nextSeq := evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.seq)
    coreFrameStepNextSeq
  (status, { accHash := nextAcc, count := nextCnt, kvVal := nextKv, seq := nextSeq })

/-- **`NeedMore` State Invariance**: truncated frames (`frameLen < 8`) return `1` and leave state unchanged. -/
theorem frame_step_need_more_invariant (st : FrameState) (ev : FrameEvent)
    (hShort : ev.frameLen < 8) :
    evalFrameStep st ev = (1, st) := by
  cases st with
  | mk acc cnt kv seq =>
      simp [evalFrameStep, coreFrameStepStatus, coreFrameStepNextAccHash, coreFrameStepNextCount,
        coreFrameStepNextKvVal, coreFrameStepNextSeq, evalCoreExpr, frameStepEnv, hShort]

/-- **`Rejected-Frame State Invariance` (`frame_step_rejected_invariance`)**:
    Whenever `step(State, Event)` returns any non-`Accepted` status (`NeedMore (1)` OR `Invalid (2)`),
    the ENTIRE `FrameState` is strictly unchanged! -/
theorem frame_step_rejected_invariance (st : FrameState) (ev : FrameEvent)
    (hRej : (evalFrameStep st ev).1 ≠ 0) :
    (evalFrameStep st ev).2 = st := by
  cases st with
  | mk acc cnt kv seq =>
      by_cases hShort : ev.frameLen < 8
      · simp [evalFrameStep, coreFrameStepStatus, coreFrameStepNextAccHash, coreFrameStepNextCount,
          coreFrameStepNextKvVal, coreFrameStepNextSeq, evalCoreExpr, frameStepEnv, hShort]
      · by_cases hMagic : ev.magic = FRAME_MAGIC
        · by_cases hCk : ((ev.payload ^^^ FRAME_MAGIC) &&& 0xFFFF) = ev.expectedCksum
          · exfalso
            apply hRej
            simp [evalFrameStep, coreFrameStepStatus, coreFrameValidCond, evalCoreExpr,
              frameStepEnv, hShort, hMagic, hCk]
          · simp [evalFrameStep, coreFrameStepNextAccHash, coreFrameStepNextCount,
              coreFrameStepNextKvVal, coreFrameStepNextSeq, coreFrameValidCond,
              evalCoreExpr, frameStepEnv, hShort, hMagic, hCk]
        · have hMagicF : (ev.magic == FRAME_MAGIC) = false := beq_false_of_ne hMagic
          simp [evalFrameStep, coreFrameStepNextAccHash, coreFrameStepNextCount,
            coreFrameStepNextKvVal, coreFrameStepNextSeq, coreFrameValidCond,
            evalCoreExpr, frameStepEnv, hShort, hMagicF]

/-- **`Accepted` Transition Exactness**: valid frames return `0` and advance all 4 state fields. -/
theorem frame_step_accepted_transition (st : FrameState) (ev : FrameEvent)
    (hLen : ¬ ev.frameLen < 8)
    (hMagic : ev.magic = FRAME_MAGIC)
    (hCk : ((ev.payload ^^^ ev.magic) &&& 0xFFFF) = ev.expectedCksum) :
    evalFrameStep st ev =
      (0, { accHash := (st.accHash ^^^ ev.payload) + ev.magic
            count := st.count + 1
            kvVal := ev.payload
            seq := st.seq + 1 }) := by
  rw [hMagic] at hCk
  cases st with
  | mk acc cnt kv seq =>
      simp [evalFrameStep, coreFrameStepStatus, coreFrameStepNextAccHash, coreFrameStepNextCount,
        coreFrameStepNextKvVal, coreFrameStepNextSeq, coreFrameValidCond, evalCoreExpr,
        frameStepEnv, hLen, hMagic, hCk]

/-- Defunctionalized closure + statically bounded `for` loop (`for 4 init seed with closure(xor_add, key, salt)`). -/
def coreBoundedForMix : CoreExpr :=
  .boundedFor 4 (.var 0) .xorAdd (.var 1) (.var 2)

/-! ## 5. WebAssembly 1.0 Subset (`T2`) Decoder, Stack Semantics & Generic Validator -/

/-- Explicit host import declaration in a `T2` WASM module (`kind: 0=func, 2=memory`). -/
structure WasmImportDecl where
  modName : String
  fieldName : String
  kind : UInt8
  deriving DecidableEq, Repr

/-- Explicit import-boundary capability policy. -/
structure WasmCapabilityPolicy where
  allowedImports : List WasmImportDecl
  deriving DecidableEq, Repr

/-- Pure capability-free policy (ZERO host imports permitted). -/
def pureNoImportPolicy : WasmCapabilityPolicy :=
  { allowedImports := [] }

/-- Check that every import declared by a WASM module is explicitly permitted by `policy`. -/
def importsAllowed (policy : WasmCapabilityPolicy) : List WasmImportDecl → Bool
  | [] => true
  | imp :: rest => policy.allowedImports.contains imp && importsAllowed policy rest

/-- A `T2` WASM module unit: explicit import declarations + raw WASM 1.0 function body bytes. -/
structure WasmModuleT2 where
  imports : List WasmImportDecl
  funcBodyBytes : List UInt8
  deriving DecidableEq, Repr

/-- WebAssembly 1.0 subset instructions (`wasm32` `i32` total core + `select` + `end`). -/
inductive WasmInstr where
  | localGet (idx : Nat)
  | i32Const (v : UInt32)
  | add
  | sub
  | mul
  | band
  | xor
  | eq
  | ltU
  | geU
  | select
  | endOp
  deriving DecidableEq, Repr

/-- Decode canonical unsigned 32-bit LEB128 (`u32`, up to 5 bytes, WASM 1.0 spec §5.2.2).
    Rejects > 5 bytes, rejects any 5th byte (`fuel == 0`, `shift == 28`) with non-zero unused
    upper bits (`(b.toNat &&& 0xF0) != 0`, equivalently `b.toNat ≥ 16`), and enforces exact
    32-bit unsigned range (`val < 2^32`). -/
def decodeUleb128Aux : Nat → Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, acc, shift, b :: rest =>
      let low := b.toNat &&& 0x7F
      let acc' := acc ||| (low <<< shift)
      if (b.toNat &&& 0x80) == 0 then
        if fuel == 0 && (b.toNat &&& 0xF0) != 0 then
          none
        else if acc' < 4294967296 then
          some (acc', rest)
        else
          none
      else
        decodeUleb128Aux fuel acc' (shift + 7) rest

def decodeUleb128 (bs : List UInt8) : Option (Nat × List UInt8) :=
  decodeUleb128Aux 5 0 0 bs

private theorem decodeUleb128Aux_lt_u32 :
    ∀ fuel acc shift bs v rest,
      decodeUleb128Aux fuel acc shift bs = some (v, rest) → v < 4294967296 := by
  intro fuel
  induction fuel with
  | zero =>
      intro acc shift bs v rest h
      simp [decodeUleb128Aux] at h
  | succ f ih =>
      intro acc shift bs v rest h
      cases bs with
      | nil => simp [decodeUleb128Aux] at h
      | cons b bs' =>
          unfold decodeUleb128Aux at h
          dsimp only at h
          split at h
          · split at h
            · cases h
            · split at h
              · cases h
                assumption
              · cases h
          · exact ih _ _ _ _ _ h

/-- Every unsigned 32-bit LEB128 value accepted by `decodeUleb128` lies strictly in `[0, 2^32)`. -/
theorem decodeUleb128_lt_u32 (bs : List UInt8) (v : Nat) (rest : List UInt8)
    (h : decodeUleb128 bs = some (v, rest)) : v < 4294967296 :=
  decodeUleb128Aux_lt_u32 5 0 0 bs v rest h

/-- Decode canonical signed 32-bit LEB128 (`s32`, up to 5 bytes, WASM 1.0 spec §5.2.2). -/
def decodeSleb128Aux : Nat → Nat → Nat → List UInt8 → Option (UInt32 × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, acc, shift, b :: rest =>
      let low := b.toNat &&& 0x7F
      let acc' := acc ||| (low <<< shift)
      let shift' := shift + 7
      if (b.toNat &&& 0x80) == 0 then
        if fuel == 0 then
          -- 5th byte: top 4 bits (bits 3..6) must be all 0 (non-negative) or all 1 (negative)
          let signTop := b.toNat &&& 0x78
          if signTop == 0x00 || signTop == 0x78 then
            some (UInt32.ofNat (acc' % 4294967296), rest)
          else
            none
        else
          let finalNat :=
            if shift' < 32 && (b.toNat &&& 0x40) != 0 then
              acc' ||| (((1 <<< (32 - shift')) - 1) <<< shift')
            else
              acc'
          some (UInt32.ofNat (finalNat % 4294967296), rest)
      else
        decodeSleb128Aux fuel acc' shift' rest

def decodeSleb128_i32 (bs : List UInt8) : Option (UInt32 × List UInt8) :=
  decodeSleb128Aux 5 0 0 bs

/-- Fuel-bounded byte-level WebAssembly 1.0 function-body decoder (fail-closed on any
    unknown opcode, truncated LEB128, missing `0x0B` `end`, or trailing bytes after `0x0B`). -/
def decodeWasmBytesAux : Nat → List UInt8 → Option (List WasmInstr)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, op :: rest =>
      if op == 0x20 then
        match decodeUleb128 rest with
        | some (idx, rest') =>
            match decodeWasmBytesAux fuel rest' with
            | some ins => some (.localGet idx :: ins)
            | none => none
        | none => none
      else if op == 0x41 then
        match decodeSleb128_i32 rest with
        | some (v, rest') =>
            match decodeWasmBytesAux fuel rest' with
            | some ins => some (.i32Const v :: ins)
            | none => none
        | none => none
      else if op == 0x6A then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.add :: ins)
        | none => none
      else if op == 0x6B then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.sub :: ins)
        | none => none
      else if op == 0x6C then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.mul :: ins)
        | none => none
      else if op == 0x71 then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.band :: ins)
        | none => none
      else if op == 0x73 then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.xor :: ins)
        | none => none
      else if op == 0x46 then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.eq :: ins)
        | none => none
      else if op == 0x49 then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.ltU :: ins)
        | none => none
      else if op == 0x4F then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.geU :: ins)
        | none => none
      else if op == 0x1B then
        match decodeWasmBytesAux fuel rest with
        | some ins => some (.select :: ins)
        | none => none
      else if op == 0x0B then
        match rest with
        | [] => some [.endOp]
        | _ => none
      else
        none

def decodeWasmBytes (bs : List UInt8) : Option (List WasmInstr) :=
  decodeWasmBytesAux (bs.length + 1) bs

/-- Concrete WebAssembly 1.0 stack-machine single-step execution (fail-closed on underflow). -/
def execWasmInstr (locals : Nat → UInt32) (stk : List UInt32) : WasmInstr → Option (List UInt32)
  | .localGet i => some (locals i :: stk)
  | .i32Const v => some (v :: stk)
  | .add => match stk with | b :: a :: r => some ((a + b) :: r) | _ => none
  | .sub => match stk with | b :: a :: r => some ((a - b) :: r) | _ => none
  | .mul => match stk with | b :: a :: r => some ((a * b) :: r) | _ => none
  | .band => match stk with | b :: a :: r => some ((a &&& b) :: r) | _ => none
  | .xor => match stk with | b :: a :: r => some ((a ^^^ b) :: r) | _ => none
  | .eq => match stk with | b :: a :: r => some ((if a == b then 1 else 0) :: r) | _ => none
  | .ltU => match stk with | b :: a :: r => some ((if a < b then 1 else 0) :: r) | _ => none
  | .geU => match stk with | b :: a :: r => some ((if a >= b then 1 else 0) :: r) | _ => none
  | .select =>
      match stk with
      | c :: f :: t :: r => some ((if c != 0 then t else f) :: r)
      | _ => none
  | .endOp => some stk

/-- Execute a decoded WASM 1.0 instruction stream on the operand stack. -/
def execWasmInstrs (locals : Nat → UInt32) : List UInt32 → List WasmInstr → Option (List UInt32)
  | stk, [] => some stk
  | stk, ins :: rest =>
      match execWasmInstr locals stk ins with
      | some stk' => execWasmInstrs locals stk' rest
      | none => none

/-- Full byte-level WebAssembly 1.0 function body execution:
    decodes raw bytes, executes from empty stack, requires a single `UInt32` return value. -/
def execWasmBody (locals : Nat → UInt32) (bs : List UInt8) : Option UInt32 :=
  match decodeWasmBytes bs with
  | none => none
  | some instrs =>
      match execWasmInstrs locals [] instrs with
      | some [res] => some res
      | _ => none

/-- Generic symbolic stack-machine abstract interpreter over `SsaExpr`. -/
def symExecWasmInstr (stk : List SsaExpr) : WasmInstr → Option (List SsaExpr)
  | .localGet i => some (.var i :: stk)
  | .i32Const v => some (.const32 v :: stk)
  | .add => match stk with | b :: a :: r => some (.add a b :: r) | _ => none
  | .sub => match stk with | b :: a :: r => some (.sub a b :: r) | _ => none
  | .mul => match stk with | b :: a :: r => some (.mul a b :: r) | _ => none
  | .band => match stk with | b :: a :: r => some (.band a b :: r) | _ => none
  | .xor => match stk with | b :: a :: r => some (.xor a b :: r) | _ => none
  | .eq => match stk with | b :: a :: r => some (.eq a b :: r) | _ => none
  | .ltU => match stk with | b :: a :: r => some (.ltU a b :: r) | _ => none
  | .geU => match stk with | b :: a :: r => some (.geU a b :: r) | _ => none
  | .select => match stk with | c :: f :: t :: r => some (.ite c t f :: r) | _ => none
  | .endOp => some stk

def symExecWasm : List SsaExpr → List WasmInstr → Option (List SsaExpr)
  | stk, [] => some stk
  | stk, ins :: rest =>
      match symExecWasmInstr stk ins with
      | some stk' => symExecWasm stk' rest
      | none => none

/-- **Generic `T2` WASM 1.0 Validator (`validateWasmT2`)**:
    1. Checks every module import against the capability policy.
    2. Decodes exact raw WASM 1.0 bytecode.
    3. Symbolically validates stack discipline & exact refinement of `targetSsa`. -/
def validateWasmT2 (policy : WasmCapabilityPolicy) (m : WasmModuleT2) (targetSsa : SsaExpr) : Bool :=
  if !importsAllowed policy m.imports then
    false
  else
    match decodeWasmBytes m.funcBodyBytes with
    | none => false
    | some instrs =>
        match symExecWasm [] instrs with
        | some [e] => e == targetSsa
        | _ => false

private theorem symExecWasmInstr_sound (locals : Nat → UInt32) (ins : WasmInstr)
    (stk stk' : List SsaExpr) (h : symExecWasmInstr stk ins = some stk') :
    execWasmInstr locals (stk.map (evalSsaExpr locals)) ins =
      some (stk'.map (evalSsaExpr locals)) := by
  cases ins with
  | localGet i =>
      simp only [symExecWasmInstr, Option.some.injEq] at h
      subst h; rfl
  | i32Const v =>
      simp only [symExecWasmInstr, Option.some.injEq] at h
      subst h; rfl
  | add =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | sub =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | mul =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | band =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | xor =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | eq =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | ltU =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | geU =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons b rest =>
          cases rest with
          | nil => simp [symExecWasmInstr] at h
          | cons a r =>
              simp only [symExecWasmInstr, Option.some.injEq] at h
              subst h; rfl
  | select =>
      cases stk with
      | nil => simp [symExecWasmInstr] at h
      | cons c rest1 =>
          cases rest1 with
          | nil => simp [symExecWasmInstr] at h
          | cons f rest2 =>
              cases rest2 with
              | nil => simp [symExecWasmInstr] at h
              | cons t r =>
                  simp only [symExecWasmInstr, Option.some.injEq] at h
                  subst h; rfl
  | endOp =>
      simp only [symExecWasmInstr, Option.some.injEq] at h
      subst h; rfl

private theorem symExecWasm_sound (locals : Nat → UInt32) :
    ∀ (instrs : List WasmInstr) (stk stkOut : List SsaExpr),
      symExecWasm stk instrs = some stkOut →
      execWasmInstrs locals (stk.map (evalSsaExpr locals)) instrs =
        some (stkOut.map (evalSsaExpr locals)) := by
  intro instrs
  induction instrs with
  | nil =>
      intro stk stkOut h
      simp only [symExecWasm, Option.some.injEq] at h
      subst h; rfl
  | cons ins rest ih =>
      intro stk stkOut h
      simp only [symExecWasm] at h
      cases hStep : symExecWasmInstr stk ins with
      | none => simp [hStep] at h
      | some stkMid =>
          simp only [hStep] at h
          simp only [execWasmInstrs, symExecWasmInstr_sound locals ins stk stkMid hStep]
          exact ih stkMid stkOut h

/-- **Generic `T2` WASM Validator Soundness Theorem (`validateWasmT2_sound`)**:
    ONE reusable theorem proving that whenever `validateWasmT2 policy m ssa = true`,
    (1) all imports respect `policy`, AND
    (2) executing the exact raw WASM 1.0 bytes `m.funcBodyBytes` on ANY `locals`
        terminates cleanly with `some (evalSsaExpr locals ssa)`. -/
theorem validateWasmT2_sound
    (policy : WasmCapabilityPolicy) (m : WasmModuleT2) (ssa : SsaExpr)
    (hValid : validateWasmT2 policy m ssa = true)
    (locals : Nat → UInt32) :
    importsAllowed policy m.imports = true ∧
    execWasmBody locals m.funcBodyBytes = some (evalSsaExpr locals ssa) := by
  unfold validateWasmT2 at hValid
  cases hImp : importsAllowed policy m.imports with
  | false => simp [hImp] at hValid
  | true =>
      simp only [hImp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hValid
      cases hDec : decodeWasmBytes m.funcBodyBytes with
      | none => simp [hDec] at hValid
      | some instrs =>
          simp only [hDec] at hValid
          cases hSym : symExecWasm [] instrs with
          | none => simp [hSym] at hValid
          | some outStk =>
              simp only [hSym] at hValid
              cases outStk with
              | nil => simp at hValid
              | cons e rest =>
                  cases rest with
                  | cons _ _ => simp at hValid
                  | nil =>
                      have hEq : e = ssa := beq_iff_eq.mp hValid
                      subst hEq
                      refine ⟨rfl, ?_⟩
                      unfold execWasmBody
                      have hExec := symExecWasm_sound locals instrs [] [e] hSym
                      simp only [List.map_nil, List.map_cons] at hExec
                      simp only [hDec, hExec]

/-- **Full Hourglass End-to-End Theorem (`validateCoreToWasmT2_sound`)**:
    Composes `validateWasmT2_sound` + `elaborateCore_sound`: exact emitted `.wasm` bytecode
    refines the original structured `Noble Core` `spec_id` semantics! -/
theorem validateCoreToWasmT2_sound
    (policy : WasmCapabilityPolicy) (m : WasmModuleT2) (core : CoreExpr)
    (hValid : validateWasmT2 policy m (elaborateCoreExpr core) = true)
    (locals : Nat → UInt32) :
    importsAllowed policy m.imports = true ∧
    execWasmBody locals m.funcBodyBytes = some (evalCoreExpr locals core) := by
  have ⟨hImp, hExec⟩ := validateWasmT2_sound policy m (elaborateCoreExpr core) hValid locals
  rw [elaborateCore_sound] at hExec
  exact ⟨hImp, hExec⟩

/-! ## 6. Certified Emitted `.wasm` Modules (0 Bespoke Per-Instance Proofs!) -/

-- Exact WASM 1.0 function body bytes emitted by `tools/noble-core/noble-core.mjs`!

def wasmMod_vec_push_status_u32 : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x41, 0x00, 0x41, 0x01, 0x20, 0x02, 0x41, 0x04, 0x4f, 0x1b,
      0x41, 0x02, 0x20, 0x00, 0x20, 0x01, 0x49, 0x1b, 0x41, 0x03,
      0x20, 0x04, 0x20, 0x03, 0x46, 0x1b, 0x0b
    ] }

def wasmMod_vec_push_status_u64 : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x41, 0x00, 0x41, 0x01, 0x20, 0x02, 0x41, 0x08, 0x4f, 0x1b,
      0x41, 0x02, 0x20, 0x00, 0x20, 0x01, 0x49, 0x1b, 0x41, 0x03,
      0x20, 0x04, 0x20, 0x03, 0x46, 0x1b, 0x0b
    ] }

def wasmMod_vec_push_status_kv_entry : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x41, 0x00, 0x41, 0x01, 0x20, 0x02, 0x41, 0x10, 0x4f, 0x1b,
      0x41, 0x02, 0x20, 0x00, 0x20, 0x01, 0x49, 0x1b, 0x41, 0x03,
      0x20, 0x04, 0x20, 0x03, 0x46, 0x1b, 0x0b
    ] }

def wasmMod_vec_push_new_len_kv_entry : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x20, 0x00, 0x41, 0x01, 0x6a, 0x20, 0x00, 0x20, 0x02, 0x41,
      0x10, 0x4f, 0x1b, 0x20, 0x00, 0x20, 0x00, 0x20, 0x01, 0x49,
      0x1b, 0x20, 0x00, 0x20, 0x04, 0x20, 0x03, 0x46, 0x1b, 0x0b
    ] }

def wasmMod_vec_push_new_free_kv_entry : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x20, 0x02, 0x41, 0x10, 0x6b, 0x20, 0x02, 0x20, 0x02, 0x41,
      0x10, 0x4f, 0x1b, 0x20, 0x02, 0x20, 0x00, 0x20, 0x01, 0x49,
      0x1b, 0x20, 0x02, 0x20, 0x04, 0x20, 0x03, 0x46, 0x1b, 0x0b
    ] }

def wasmMod_vec_push_elem_offset_kv_entry : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [0x20, 0x00, 0x41, 0x10, 0x6c, 0x0b] }

def wasmMod_kv_entry_val_len_offset : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [0x20, 0x00, 0x41, 0x10, 0x6c, 0x41, 0x0c, 0x6a, 0x0b] }

def wasmMod_frame_step_status : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x41, 0x01, 0x41, 0x00, 0x41, 0x02, 0x20, 0x01, 0x41, 0xc2,
      0x9c, 0x01, 0x46, 0x20, 0x02, 0x20, 0x01, 0x73, 0x41, 0xff,
      0xff, 0x03, 0x71, 0x20, 0x03, 0x46, 0x71, 0x1b, 0x20, 0x00,
      0x41, 0x08, 0x49, 0x1b, 0x0b
    ] }

def wasmMod_frame_step_next_acc_hash : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x20, 0x04, 0x20, 0x04, 0x20, 0x02, 0x73, 0x20, 0x01, 0x6a,
      0x20, 0x04, 0x20, 0x01, 0x41, 0xc2, 0x9c, 0x01, 0x46, 0x20,
      0x02, 0x20, 0x01, 0x73, 0x41, 0xff, 0xff, 0x03, 0x71, 0x20,
      0x03, 0x46, 0x71, 0x1b, 0x20, 0x00, 0x41, 0x08, 0x49, 0x1b, 0x0b
    ] }

def wasmMod_frame_step_next_count : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x20, 0x04, 0x20, 0x04, 0x41, 0x01, 0x6a, 0x20, 0x04, 0x20,
      0x01, 0x41, 0xc2, 0x9c, 0x01, 0x46, 0x20, 0x02, 0x20, 0x01,
      0x73, 0x41, 0xff, 0xff, 0x03, 0x71, 0x20, 0x03, 0x46, 0x71,
      0x1b, 0x20, 0x00, 0x41, 0x08, 0x49, 0x1b, 0x0b
    ] }

def wasmMod_frame_step_next_kv_val : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x20, 0x04, 0x20, 0x02, 0x20, 0x04, 0x20, 0x01, 0x41, 0xc2,
      0x9c, 0x01, 0x46, 0x20, 0x02, 0x20, 0x01, 0x73, 0x41, 0xff,
      0xff, 0x03, 0x71, 0x20, 0x03, 0x46, 0x71, 0x1b, 0x20, 0x00,
      0x41, 0x08, 0x49, 0x1b, 0x0b
    ] }

def wasmMod_frame_step_next_seq : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x20, 0x04, 0x20, 0x04, 0x41, 0x01, 0x6a, 0x20, 0x04, 0x20,
      0x01, 0x41, 0xc2, 0x9c, 0x01, 0x46, 0x20, 0x02, 0x20, 0x01,
      0x73, 0x41, 0xff, 0xff, 0x03, 0x71, 0x20, 0x03, 0x46, 0x71,
      0x1b, 0x20, 0x00, 0x41, 0x08, 0x49, 0x1b, 0x0b
    ] }

def wasmMod_bounded_for_mix : WasmModuleT2 :=
  { imports := []
    funcBodyBytes := [
      0x20, 0x00, 0x20, 0x01, 0x73, 0x20, 0x02, 0x6a, 0x20, 0x01,
      0x73, 0x20, 0x02, 0x6a, 0x20, 0x01, 0x73, 0x20, 0x02, 0x6a,
      0x20, 0x01, 0x73, 0x20, 0x02, 0x6a, 0x0b
    ] }

-- All 3 `Vec<T>` instantiations (`u32`, `u64`, `KvEntry` 16B struct), `frame_step`, and
-- `bounded_for_mix` certified by the SINGLE generic `validateCoreToWasmT2_sound` theorem!

theorem cert_vec_push_status_u32 (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_vec_push_status_u32.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushStatus layoutU32)) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_vec_push_status_u32
    (coreVecPushStatus layoutU32) (by decide) locals).2

theorem cert_vec_push_status_u64 (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_vec_push_status_u64.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushStatus layoutU64)) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_vec_push_status_u64
    (coreVecPushStatus layoutU64) (by decide) locals).2

theorem cert_vec_push_status_kv_entry (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_vec_push_status_kv_entry.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushStatus layoutKvEntry)) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_vec_push_status_kv_entry
    (coreVecPushStatus layoutKvEntry) (by decide) locals).2

theorem cert_vec_push_new_len_kv_entry (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_vec_push_new_len_kv_entry.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushNewLen layoutKvEntry)) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_vec_push_new_len_kv_entry
    (coreVecPushNewLen layoutKvEntry) (by decide) locals).2

theorem cert_vec_push_new_free_kv_entry (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_vec_push_new_free_kv_entry.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushNewFree layoutKvEntry)) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_vec_push_new_free_kv_entry
    (coreVecPushNewFree layoutKvEntry) (by decide) locals).2

theorem cert_vec_push_elem_offset_kv_entry (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_vec_push_elem_offset_kv_entry.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushElemOffset layoutKvEntry)) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_vec_push_elem_offset_kv_entry
    (coreVecPushElemOffset layoutKvEntry) (by decide) locals).2

theorem cert_kv_entry_val_len_offset (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_kv_entry_val_len_offset.funcBodyBytes =
      some (evalCoreExpr locals coreKvEntryValLenOffset) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_kv_entry_val_len_offset
    coreKvEntryValLenOffset (by decide) locals).2

theorem cert_frame_step_status (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_frame_step_status.funcBodyBytes =
      some (evalCoreExpr locals coreFrameStepStatus) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_frame_step_status
    coreFrameStepStatus (by decide) locals).2

theorem cert_frame_step_next_acc_hash (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_frame_step_next_acc_hash.funcBodyBytes =
      some (evalCoreExpr locals coreFrameStepNextAccHash) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_frame_step_next_acc_hash
    coreFrameStepNextAccHash (by decide) locals).2

theorem cert_frame_step_next_count (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_frame_step_next_count.funcBodyBytes =
      some (evalCoreExpr locals coreFrameStepNextCount) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_frame_step_next_count
    coreFrameStepNextCount (by decide) locals).2

theorem cert_frame_step_next_kv_val (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_frame_step_next_kv_val.funcBodyBytes =
      some (evalCoreExpr locals coreFrameStepNextKvVal) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_frame_step_next_kv_val
    coreFrameStepNextKvVal (by decide) locals).2

theorem cert_frame_step_next_seq (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_frame_step_next_seq.funcBodyBytes =
      some (evalCoreExpr locals coreFrameStepNextSeq) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_frame_step_next_seq
    coreFrameStepNextSeq (by decide) locals).2

theorem cert_bounded_for_mix (locals : Nat → UInt32) :
    execWasmBody locals wasmMod_bounded_for_mix.funcBodyBytes =
      some (evalCoreExpr locals coreBoundedForMix) :=
  (validateCoreToWasmT2_sound pureNoImportPolicy wasmMod_bounded_for_mix
    coreBoundedForMix (by decide) locals).2

/-- **End-to-End WASM Bytecode OOM Success-Region Corollary for `Vec<KvEntry>` (16B POD struct)**:
    Executing the exact emitted `.wasm` bytecode on any live handle with `len < cap` and
    `arenaFree ≥ 16` MUST return `some 0` (`Ok`)! -/
theorem cert_wasm_vec_kv_entry_oom_success
    (len cap arenaFree gen : UInt32)
    (hCap : len.toNat < cap.toNat)
    (hFree : 16 ≤ arenaFree.toNat) :
    execWasmBody (vecPushEnv len cap arenaFree gen gen)
      wasmMod_vec_push_status_kv_entry.funcBodyBytes = some 0 := by
  rw [cert_vec_push_status_kv_entry]
  have h := (vec_push_success_region_sound layoutKvEntry (by decide) len cap arenaFree gen hCap hFree).1
  rw [h]

/-- **End-to-End WASM Bytecode Rejected-Frame Invariance Corollary**:
    Whenever the exact emitted `frame_step_status` WASM bytes return a non-`Accepted` status,
    all 4 emitted state-update WASM functions leave `FrameState` strictly invariant! -/
theorem cert_wasm_frame_step_rejected_invariance (st : FrameState) (ev : FrameEvent)
    (hRej : (evalFrameStep st ev).1 ≠ 0) :
    execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.accHash)
      wasmMod_frame_step_next_acc_hash.funcBodyBytes = some st.accHash ∧
    execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.count)
      wasmMod_frame_step_next_count.funcBodyBytes = some st.count ∧
    execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.kvVal)
      wasmMod_frame_step_next_kv_val.funcBodyBytes = some st.kvVal ∧
    execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.seq)
      wasmMod_frame_step_next_seq.funcBodyBytes = some st.seq := by
  have hInv := frame_step_rejected_invariance st ev hRej
  rw [cert_frame_step_next_acc_hash, cert_frame_step_next_count,
    cert_frame_step_next_kv_val, cert_frame_step_next_seq]
  have hAcc : evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.accHash)
      coreFrameStepNextAccHash = st.accHash := congrArg FrameState.accHash hInv
  have hCnt : evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.count)
      coreFrameStepNextCount = st.count := congrArg FrameState.count hInv
  have hKv  : evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.kvVal)
      coreFrameStepNextKvVal = st.kvVal := congrArg FrameState.kvVal hInv
  have hSeq : evalCoreExpr (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.seq)
      coreFrameStepNextSeq = st.seq := congrArg FrameState.seq hInv
  exact ⟨congrArg some hAcc, congrArg some hCnt, congrArg some hKv, congrArg some hSeq⟩

/-! ## 7. Fail-Closed Negative Controls (6 Independent Rejection Proofs) -/

/-- Negative Control 1: Invalid WASM opcode `0xFF` rejected fail-closed. -/
def badMod_invalidOpcode : WasmModuleT2 :=
  { imports := [], funcBodyBytes := [0x20, 0x00, 0xFF, 0x0B] }

theorem neg_bad_wasm_opcode_rejected :
    validateWasmT2 pureNoImportPolicy badMod_invalidOpcode
      (elaborateCoreExpr (coreVecPushStatus layoutU32)) = false := by
  decide

/-- Negative Control 2: WASM stack underflow (`i32.add` with only 1 operand) rejected fail-closed. -/
def badMod_stackUnderflow : WasmModuleT2 :=
  { imports := [], funcBodyBytes := [0x20, 0x00, 0x6A, 0x0B] }

theorem neg_stack_underflow_rejected :
    validateWasmT2 pureNoImportPolicy badMod_stackUnderflow
      (elaborateCoreExpr (coreVecPushStatus layoutU32)) = false := by
  decide

/-- Negative Control 3: Unauthorized host import (`env.host_exec_shell`) rejected fail-closed
    even when the function body bytes themselves are valid! -/
def badMod_unauthorizedImport : WasmModuleT2 :=
  { imports := [{ modName := "env", fieldName := "host_exec_shell", kind := 0 }]
    funcBodyBytes := wasmMod_vec_push_status_u32.funcBodyBytes }

theorem neg_unauthorized_import_rejected :
    validateWasmT2 pureNoImportPolicy badMod_unauthorizedImport
      (elaborateCoreExpr (coreVecPushStatus layoutU32)) = false := by
  decide

/-- Negative Control 4: `"always return Err(OOM)"` WASM bytecode (`i32.const 1; end`) rejected
    fail-closed against `coreVecPushStatus` (in addition to `always_oom_cheat_refuted`). -/
def badMod_alwaysOomWasm : WasmModuleT2 :=
  { imports := [], funcBodyBytes := [0x41, 0x01, 0x0B] }

theorem neg_always_oom_wasm_rejected :
    validateWasmT2 pureNoImportPolicy badMod_alwaysOomWasm
      (elaborateCoreExpr (coreVecPushStatus layoutKvEntry)) = false ∧
    ¬ satisfiesOomSuccessRegion layoutKvEntry alwaysOomCheat :=
  ⟨by decide, always_oom_cheat_refuted layoutKvEntry (by decide)⟩

/-- Negative Control 5: Layout size mismatch (`Vec<u32>` 4B bytecode checked against
    `Vec<KvEntry>` 16B struct spec) rejected fail-closed! -/
theorem neg_wrong_layout_size_rejected :
    validateWasmT2 pureNoImportPolicy wasmMod_vec_push_status_u32
      (elaborateCoreExpr (coreVecPushStatus layoutKvEntry)) = false := by
  decide

/-- Negative Control 6: Malformed unsigned 32-bit LEB128 5th byte with non-zero unused upper bits
    (`0x10`, bit 4 set → WASM 1.0 `extra bits in varint` / 33-bit overflow) rejected fail-closed! -/
def badMod_malformedLeb128_5thByte : WasmModuleT2 :=
  { imports := [], funcBodyBytes := [0x20, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0B] }

theorem neg_malformed_leb128_5th_byte_rejected :
    decodeWasmBytes [0x20, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0B] = none ∧
    validateWasmT2 pureNoImportPolicy badMod_malformedLeb128_5thByte (.var 0) = false :=
  ⟨rfl, rfl⟩

/-! ## 8. Master Certificate Closure (for Single-Shot `leanexport` + `nanoda_bin` 8 MB Audit) -/

/-- Master certificate bundling the entire Hourglass + `T2` WASM theorem closure so
    `leanexport` + `nanoda_bin` (strict 8 MB stack) audits every theorem in one closure. -/
theorem noble_core_wasm_t2_master_certificate :
    canonicalWasmT2Boundary.tier = .T2_WASM_BYTECODE ∧
    canonicalWasmT2Boundary.hostWasmJitOutsideLeanTcb = true ∧
    (∀ e env, evalSsaExpr env (elaborateCoreExpr e) = evalCoreExpr env e) ∧
    (∀ bs v rest, decodeUleb128 bs = some (v, rest) → v < 4294967296) ∧
    (∀ locals, execWasmBody locals wasmMod_vec_push_status_u32.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushStatus layoutU32))) ∧
    (∀ locals, execWasmBody locals wasmMod_vec_push_status_u64.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushStatus layoutU64))) ∧
    (∀ locals, execWasmBody locals wasmMod_vec_push_status_kv_entry.funcBodyBytes =
      some (evalCoreExpr locals (coreVecPushStatus layoutKvEntry))) ∧
    (∀ locals, execWasmBody locals wasmMod_kv_entry_val_len_offset.funcBodyBytes =
      some (evalCoreExpr locals coreKvEntryValLenOffset)) ∧
    (∀ locals, execWasmBody locals wasmMod_frame_step_status.funcBodyBytes =
      some (evalCoreExpr locals coreFrameStepStatus)) ∧
    (∀ locals, execWasmBody locals wasmMod_bounded_for_mix.funcBodyBytes =
      some (evalCoreExpr locals coreBoundedForMix)) ∧
    (∀ len cap arenaFree gen, len.toNat < cap.toNat → 16 ≤ arenaFree.toNat →
      execWasmBody (vecPushEnv len cap arenaFree gen gen)
        wasmMod_vec_push_status_kv_entry.funcBodyBytes = some 0) ∧
    (∀ st ev, (evalFrameStep st ev).1 ≠ 0 →
      execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.accHash)
        wasmMod_frame_step_next_acc_hash.funcBodyBytes = some st.accHash ∧
      execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.count)
        wasmMod_frame_step_next_count.funcBodyBytes = some st.count ∧
      execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.kvVal)
        wasmMod_frame_step_next_kv_val.funcBodyBytes = some st.kvVal ∧
      execWasmBody (frameStepEnv ev.frameLen ev.magic ev.payload ev.expectedCksum st.seq)
        wasmMod_frame_step_next_seq.funcBodyBytes = some st.seq) ∧
    (¬ satisfiesOomSuccessRegion layoutU32 alwaysOomCheat) ∧
    (¬ satisfiesOomSuccessRegion layoutU64 alwaysOomCheat) ∧
    (¬ satisfiesOomSuccessRegion layoutKvEntry alwaysOomCheat) ∧
    (validateWasmT2 pureNoImportPolicy badMod_invalidOpcode
      (elaborateCoreExpr (coreVecPushStatus layoutU32)) = false) ∧
    (validateWasmT2 pureNoImportPolicy badMod_stackUnderflow
      (elaborateCoreExpr (coreVecPushStatus layoutU32)) = false) ∧
    (validateWasmT2 pureNoImportPolicy badMod_unauthorizedImport
      (elaborateCoreExpr (coreVecPushStatus layoutU32)) = false) ∧
    (validateWasmT2 pureNoImportPolicy badMod_alwaysOomWasm
      (elaborateCoreExpr (coreVecPushStatus layoutKvEntry)) = false) ∧
    (validateWasmT2 pureNoImportPolicy wasmMod_vec_push_status_u32
      (elaborateCoreExpr (coreVecPushStatus layoutKvEntry)) = false) ∧
    (decodeWasmBytes [0x20, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0B] = none ∧
      validateWasmT2 pureNoImportPolicy badMod_malformedLeb128_5thByte (.var 0) = false) :=
  ⟨rfl, rfl,
   elaborateCore_sound,
   decodeUleb128_lt_u32,
   cert_vec_push_status_u32,
   cert_vec_push_status_u64,
   cert_vec_push_status_kv_entry,
   cert_kv_entry_val_len_offset,
   cert_frame_step_status,
   cert_bounded_for_mix,
   cert_wasm_vec_kv_entry_oom_success,
   cert_wasm_frame_step_rejected_invariance,
   always_oom_cheat_refuted layoutU32 (by decide),
   always_oom_cheat_refuted layoutU64 (by decide),
   always_oom_cheat_refuted layoutKvEntry (by decide),
   neg_bad_wasm_opcode_rejected,
   neg_stack_underflow_rejected,
   neg_unauthorized_import_rejected,
   neg_always_oom_wasm_rejected.1,
   neg_wrong_layout_size_rejected,
   neg_malformed_leb128_5th_byte_rejected⟩

end NobleCoreWasmT2Sem
