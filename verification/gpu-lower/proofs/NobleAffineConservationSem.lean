/-
  NobleAffineConservationSem.lean
  ===============================
  Track 4 (`[P1-26b]`): Formal Linear Conservation & No-Double-Free / No-UAF Soundness
  of Noble's Hardened `affine_check` Type System (`crates/noble-ssa/src/affine_check.rs`).

  Core Deliverables:
  1. Formalization of the hardened `affine_check` static stack/root type system:
     - `TyVal` (copyable `data` vs move-only `linearBuf rootId`),
     - `RootState` (`live` vs `moved`),
     - `ifBranch` / `caseBranch` enforcing **EXACT stack-type equality** (`thenStack == elseStack`,
       `leftStack == rightStack`) and conservative root join,
     - `iterateLoop` enforcing **zero root moves** AND **invariant `LinearBuf` positions**
       (`linearBufPositions`),
     - explicit `LinearBuf` ban on `dup`, `over`, `pair`, `unpair`, `inl`, `inr`, `unaryArith`,
       `binaryArith`, and control-flow scrutinees/counts.
  2. Concrete operational semantics (`ConcMachine`, `evalAfStmt`) with ground-truth heap
     allocation table (`AllocStatus.live | .freed`) detecting `.useAfterFree`, `.doubleFree`,
     and `.aliasViolation` dynamically.
  3. Main soundness theorems:
     - **`affine_check_preserves_linear_conservation`**: for every well-typed program and
       every concrete execution step, each live `LinearBuf(id)` occurs **at most once**
       across the operand stack + live root table (`LinearConservation`), and no buffer is
       ever double-freed or used after free (`evalAfStmt prog m = .ok m'`).
     - **`affine_check_init_linear_conservation`**: end-to-end corollary from clean entry
       state with `numBuffers` live buffers and `numInputs` copyable `Data` inputs.
  4. Constructive refutations of all 3 pre-fix bypasses:
     - **`neg_branch_discard_duplicates_handle`**: old `if` discarding `elseStack` allows
       `dup` on a laundered `LinearBuf`, violating `LinearConservation` and hitting `.doubleFree`.
     - **`neg_iterate_stack_double_free`**: old `iterate` ignoring stack `LinearBuf` positions
       accepts freeing a stack-resident `LinearBuf` inside a multi-trip loop (failing at
       runtime and causing `.doubleFree` on loop backedge).
     - **`neg_inl_laundering_duplicates_handle`**: old `inl` accepting `LinearBuf` launders a
       linear handle into `Data`, letting `dup` create two live references to buffer `0`.

  Verification Discipline:
  - Pure Lean 4.35 (`Init` only — zero local imports), ZERO `sorry`, ZERO `admit`,
    ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack),
    `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
-/

set_option autoImplicit false

namespace NobleAffineConservationSem

/-! ============================================================================
    SECTION 1: Static Types (`TyVal`, `RootState`) & Program AST (`AfStmt`)
    ============================================================================ -/

/-- Structured AST for Noble's affine stack language (`affine_check.rs`),
including first-class quotations (`pushQuote`) and the `dip` combinator (`[R2-P2-10]`). -/
inductive AfStmt where
  | nop
  | seq              (s1 s2 : AfStmt)
  | pushData         (val : Nat)
  | pushQuote        (q : AfStmt)
  | bufLoad          (id : Nat)
  | bufStore         (id : Nat)
  | bufHandle        (id : Nat)
  | bufFreeRoot      (id : Nat)
  | stackBufLoad
  | stackBufFree
  | stackBufPairCall
  | dup
  | over
  | drop
  | swap
  | rot
  | dip              (body : AfStmt)
  | pair
  | unpair
  | inl
  | inr
  | unaryArith
  | binaryArith
  | ifBranch         (thenBody elseBody : AfStmt)
  | caseBranch       (leftBody rightBody : AfStmt)
  | iterateLoop      (body : AfStmt)
  deriving DecidableEq, Repr

/-- Static stack value type matching `TyVal` in `crates/noble-ssa/src/affine_check.rs`
(`Data`, move-only `LinearBuf`, and copyable first-class `Quote`). -/
inductive TyVal where
  | data
  | linearBuf (rootId : Nat)
  | quote     (q : AfStmt)
  deriving DecidableEq, Repr

/-- Buffer parameter root lifecycle state matching `RootState` in `affine_check.rs`. -/
inductive RootState where
  | live
  | moved
  deriving DecidableEq, Repr

/-- Static type stack (head = top of operand stack). -/
abbrev TyStack := List TyVal

/-- Static root table indexed by `0 .. numBuffers - 1`. -/
abbrev RootTable := List RootState

/-- Pure recursive `getRoot` (out-of-bounds defaults to `.moved`). -/
def getRoot : RootTable → Nat → RootState
  | [], _ => .moved
  | r :: _, 0 => r
  | _ :: rs, n + 1 => getRoot rs n

/-- Pure recursive `setRoot` (no-op if out-of-bounds). -/
def setRoot : RootTable → Nat → RootState → RootTable
  | [], _, _ => []
  | _ :: rs, 0, v => v :: rs
  | r :: rs, n + 1, v => r :: setRoot rs n v

/-- Conservative root join: moved in EITHER branch -> `.moved` after join. -/
def joinRoots : RootTable → RootTable → RootTable
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    (match a, b with
     | .live, .live => .live
     | _, _ => .moved) :: joinRoots as bs

/-- Extract `(posFromBottom, rootId)` for every `LinearBuf` on a stack (head = top),
matching `before_linear_slots` / `after_linear_slots` in `affine_check.rs`. -/
def linearBufPositions : TyStack → List (Nat × Nat)
  | [] => []
  | .data :: rest => linearBufPositions rest
  | .quote _ :: rest => linearBufPositions rest
  | .linearBuf id :: rest => (rest.length, id) :: linearBufPositions rest

/-! ============================================================================
    SECTION 2: Hardened Static Checker (`checkAfStmt`)
    ============================================================================ -/

/-- Check that root `id` is in-bounds and `.live`. -/
def isLiveRoot (rs : RootTable) (id : Nat) : Bool :=
  match getRoot rs id with
  | .live => true
  | .moved => false

/-- Hardened `affine_check` static type & ownership checker. -/
def checkAfStmt (s : AfStmt) (rs : RootTable) (st : TyStack) : Option (RootTable × TyStack) :=
  match s with
  | .nop => some (rs, st)
  | .seq s1 s2 =>
    match checkAfStmt s1 rs st with
    | none => none
    | some (rs1, st1) => checkAfStmt s2 rs1 st1
  | .pushData _ => some (rs, .data :: st)
  | .pushQuote q => some (rs, .quote q :: st)
  | .bufLoad id =>
    if !isLiveRoot rs id then none
    else
      match st with
      | .data :: rest => some (rs, .data :: rest)
      | _ => none
  | .bufStore id =>
    if !isLiveRoot rs id then none
    else
      match st with
      | .data :: .data :: rest => some (rs, rest)
      | _ => none
  | .bufHandle id =>
    if !isLiveRoot rs id then none
    else some (setRoot rs id .moved, .linearBuf id :: st)
  | .bufFreeRoot id =>
    if !isLiveRoot rs id then none
    else some (setRoot rs id .moved, st)
  | .stackBufLoad =>
    match st with
    | .data :: .linearBuf id :: rest => some (rs, .data :: .linearBuf id :: rest)
    | _ => none
  | .stackBufFree =>
    match st with
    | .linearBuf _ :: rest => some (rs, rest)
    | _ => none
  | .stackBufPairCall =>
    match st with
    | .linearBuf r2 :: .linearBuf r1 :: rest =>
      if r1 == r2 then none else some (rs, .data :: rest)
    | _ => none
  | .dup =>
    match st with
    | .data :: rest => some (rs, .data :: .data :: rest)
    | .quote q :: rest => some (rs, .quote q :: .quote q :: rest)
    | _ => none
  | .over =>
    match st with
    | top :: .data :: rest => some (rs, .data :: top :: .data :: rest)
    | top :: .quote q :: rest => some (rs, .quote q :: top :: .quote q :: rest)
    | _ => none
  | .drop =>
    match st with
    | _ :: rest => some (rs, rest)
    | [] => none
  | .swap =>
    match st with
    | b :: a :: rest => some (rs, a :: b :: rest)
    | _ => none
  | .rot =>
    match st with
    | c :: b :: a :: rest => some (rs, a :: c :: b :: rest)
    | _ => none
  | .dip body =>
    match st with
    | saved :: rest =>
      match checkAfStmt body rs rest with
      | none => none
      | some (rs1, st1) => some (rs1, saved :: st1)
    | [] => none
  | .pair =>
    match st with
    | .data :: .data :: rest => some (rs, .data :: rest)
    | _ => none
  | .unpair =>
    match st with
    | .data :: rest => some (rs, .data :: .data :: rest)
    | _ => none
  | .inl =>
    match st with
    | .data :: rest => some (rs, .data :: rest)
    | _ => none
  | .inr =>
    match st with
    | .data :: rest => some (rs, .data :: rest)
    | _ => none
  | .unaryArith =>
    match st with
    | .data :: rest => some (rs, .data :: rest)
    | _ => none
  | .binaryArith =>
    match st with
    | .data :: .data :: rest => some (rs, .data :: rest)
    | _ => none
  | .ifBranch thenBody elseBody =>
    match st with
    | .data :: rest =>
      match checkAfStmt thenBody rs rest, checkAfStmt elseBody rs rest with
      | some (tRs, tSt), some (eRs, eSt) =>
        if tSt == eSt then
          some (joinRoots tRs eRs, tSt)
        else none
      | _, _ => none
    | _ => none
  | .caseBranch leftBody rightBody =>
    match st with
    | .data :: rest =>
      match checkAfStmt leftBody rs (.data :: rest), checkAfStmt rightBody rs (.data :: rest) with
      | some (lRs, lSt), some (rRs, rSt) =>
        if lSt == rSt then
          some (joinRoots lRs rRs, lSt)
        else none
      | _, _ => none
    | _ => none
  | .iterateLoop body =>
    match st with
    | .data :: rest =>
      match checkAfStmt body rs rest with
      | none => none
      | some (bodyRs, bodySt) =>
        if bodyRs == rs &&
           linearBufPositions rest == linearBufPositions bodySt &&
           bodySt == rest then
          some (rs, rest)
        else none
    | _ => none

/-! ============================================================================
    SECTION 3: Concrete Runtime Semantics & Linear Conservation Invariant
    ============================================================================ -/

/-- Ground-truth heap allocator status for each buffer ID. -/
inductive AllocStatus where
  | live
  | freed
  deriving DecidableEq, Repr

/-- Heap allocation table indexed by `0 .. numBuffers - 1`. -/
abbrev AllocTable := List AllocStatus

/-- Pure recursive `getAlloc` (out-of-bounds defaults to `.freed`). -/
def getAlloc : AllocTable → Nat → AllocStatus
  | [], _ => .freed
  | a :: _, 0 => a
  | _ :: as, n + 1 => getAlloc as n

/-- Pure recursive `setAlloc` (no-op if out-of-bounds). -/
def setAlloc : AllocTable → Nat → AllocStatus → AllocTable
  | [], _, _ => []
  | _ :: as, 0, v => v :: as
  | a :: as, n + 1, v => a :: setAlloc as n v

/-- Runtime operand values, including sum/pair constructors so `neg_inl_laundering`
can construct an authentic runtime value holding a laundered buffer handle. -/
inductive ConcVal where
  | data     (v : Nat)
  | buf      (id : Nat)
  | quoteVal (q : AfStmt)
  | inlVal   (inner : ConcVal)
  | inrVal   (inner : ConcVal)
  | pairVal  (a b : ConcVal)
  deriving DecidableEq, Repr

/-- Extract a non-buffer scalar tag (`none` iff the value is a raw `.buf` or `.quoteVal`). -/
def ConcVal.scalarTag : ConcVal → Option Nat
  | .data v => some v
  | .inlVal _ => some 0
  | .inrVal _ => some 1
  | .pairVal _ _ => some 2
  | .buf _ => none
  | .quoteVal _ => none

/-- Extract all buffer IDs occurring anywhere inside a runtime `ConcVal`. -/
def valBufIds : ConcVal → List Nat
  | .data _ => []
  | .buf id => [id]
  | .quoteVal _ => []
  | .inlVal x => valBufIds x
  | .inrVal x => valBufIds x
  | .pairVal a b => valBufIds a ++ valBufIds b

/-- Extract all buffer IDs occurring across the entire operand stack. -/
def stackBufIds : List ConcVal → List Nat
  | [] => []
  | v :: vs => valBufIds v ++ stackBufIds vs

/-- Extract all currently `.live` root buffer IDs from a `RootTable` starting at index `base`. -/
def liveRootIdsAux (base : Nat) : RootTable → List Nat
  | [] => []
  | .live :: rs => base :: liveRootIdsAux (base + 1) rs
  | .moved :: rs => liveRootIdsAux (base + 1) rs

/-- All currently `.live` root buffer IDs in `rs`. -/
def liveRootIds (rs : RootTable) : List Nat :=
  liveRootIdsAux 0 rs

/-- Concrete machine state: operand stack + root ownership table + ground-truth heap table. -/
structure ConcMachine where
  stack : List ConcVal
  roots : RootTable
  heap  : AllocTable
  deriving DecidableEq, Repr

/-- All live-owned buffer IDs across operand stack + live root table. -/
def allOwnedIds (m : ConcMachine) : List Nat :=
  stackBufIds m.stack ++ liveRootIds m.roots

/-- Standalone `Nodup` predicate (zero Mathlib dependency, shallow for `nanoda_bin`). -/
inductive Nodup : List Nat → Prop where
  | nil : Nodup []
  | cons {a : Nat} {l : List Nat} : a ∉ l → Nodup l → Nodup (a :: l)

/-- **Linear Conservation Invariant (`LinearConservation`)**:
1. Each buffer ID occurs **at most once** across `stackBufIds m.stack ++ liveRootIds m.roots`
   (`Nodup (allOwnedIds m)`), AND
2. Every buffer ID held in the operand stack or live root table is genuinely `.live` in `m.heap`
   (making double-free and use-after-free mathematically impossible!), AND
3. `m.roots.length = m.heap.length`. -/
def LinearConservation (m : ConcMachine) : Prop :=
  Nodup (allOwnedIds m) ∧
  (∀ id : Nat, id ∈ allOwnedIds m → getAlloc m.heap id = .live) ∧
  m.roots.length = m.heap.length

/-- Concrete value matches its static `TyVal`:
- `.data` contains ZERO buffer handles (`valBufIds v = []`) and is a pure non-quote data value
  (so `unpair` / `caseBranch` / `scalarTag` never encounter `.quoteVal`),
- `.linearBuf id` is literally `.buf id`,
- `.quote q` is literally `.quoteVal q`. -/
def ConcVal.isPureData : ConcVal → Prop
  | .data _ => True
  | .buf _ => False
  | .quoteVal _ => False
  | .inlVal x => x.isPureData
  | .inrVal x => x.isPureData
  | .pairVal a b => a.isPureData ∧ b.isPureData

def ValMatches : TyVal → ConcVal → Prop
  | .data, v => v.isPureData
  | .linearBuf id, v => v = .buf id
  | .quote q, v => v = .quoteVal q

/-- Concrete operand stack matches static `TyStack` element-by-element. -/
inductive StackMatches : TyStack → List ConcVal → Prop where
  | nil : StackMatches [] []
  | cons {t : TyVal} {v : ConcVal} {ts : TyStack} {vs : List ConcVal} :
      ValMatches t v → StackMatches ts vs → StackMatches (t :: ts) (v :: vs)

/-- Static root table `tyRs` conservatively over-approximates concrete `m.roots`:
whenever `tyRs` says `.live`, concrete `m.roots` MUST be `.live`. -/
def RootsConserv (tyRs concRs : RootTable) : Prop :=
  tyRs.length = concRs.length ∧
  ∀ id : Nat, getRoot tyRs id = .live → getRoot concRs id = .live

/-- Full static-to-concrete simulation relation. -/
def StateMatches (tyRs : RootTable) (tySt : TyStack) (m : ConcMachine) : Prop :=
  RootsConserv tyRs m.roots ∧ StackMatches tySt m.stack

/-- Dynamic runtime fault taxonomy. -/
inductive ExecFault where
  | stackUnderflow
  | typeError
  | useAfterFree   (id : Nat)
  | doubleFree     (id : Nat)
  | aliasViolation (id : Nat)
  deriving DecidableEq, Repr

/-- Runtime execution outcome. -/
inductive ExecResult where
  | ok    (m : ConcMachine)
  | fault (f : ExecFault)
  deriving DecidableEq, Repr

/-- Execute `body` for `rem` iterations (concrete semantics of `iterateLoop`). -/
def evalIterate (evalFn : ConcMachine → ExecResult) : Nat → ConcMachine → ExecResult
  | 0, m => .ok m
  | rem + 1, m =>
    match evalFn m with
    | .fault f => .fault f
    | .ok m' => evalIterate evalFn rem m'

/-- Concrete operational semantics for `AfStmt` with explicit UAF / double-free / alias faults. -/
def evalAfStmt (s : AfStmt) (m : ConcMachine) : ExecResult :=
  match s with
  | .nop => .ok m
  | .seq s1 s2 =>
    match evalAfStmt s1 m with
    | .fault f => .fault f
    | .ok m1 => evalAfStmt s2 m1
  | .pushData v => .ok { m with stack := .data v :: m.stack }
  | .pushQuote q => .ok { m with stack := .quoteVal q :: m.stack }
  | .bufLoad id =>
    match getRoot m.roots id with
    | .moved => .fault (.useAfterFree id)
    | .live =>
      match getAlloc m.heap id with
      | .freed => .fault (.useAfterFree id)
      | .live =>
        match m.stack with
        | v :: rest =>
          match v.scalarTag with
          | some idx => .ok { m with stack := .data (idx + id) :: rest }
          | none => .fault .typeError
        | [] => .fault .stackUnderflow
  | .bufStore id =>
    match getRoot m.roots id with
    | .moved => .fault (.useAfterFree id)
    | .live =>
      match getAlloc m.heap id with
      | .freed => .fault (.useAfterFree id)
      | .live =>
        match m.stack with
        | v1 :: v2 :: rest =>
          match v1.scalarTag, v2.scalarTag with
          | some _, some _ => .ok { m with stack := rest }
          | _, _ => .fault .typeError
        | _ => .fault .stackUnderflow
  | .bufHandle id =>
    match getRoot m.roots id with
    | .moved => .fault (.useAfterFree id)
    | .live =>
      match getAlloc m.heap id with
      | .freed => .fault (.useAfterFree id)
      | .live =>
        .ok { m with
          roots := setRoot m.roots id .moved,
          stack := .buf id :: m.stack }
  | .bufFreeRoot id =>
    match getRoot m.roots id with
    | .moved => .fault (.doubleFree id)
    | .live =>
      match getAlloc m.heap id with
      | .freed => .fault (.doubleFree id)
      | .live =>
        .ok { m with
          roots := setRoot m.roots id .moved,
          heap := setAlloc m.heap id .freed }
  | .stackBufLoad =>
    match m.stack with
    | vIdx :: .buf id :: rest =>
      match vIdx.scalarTag with
      | some idx =>
        match getAlloc m.heap id with
        | .freed => .fault (.useAfterFree id)
        | .live => .ok { m with stack := .data (idx + id) :: .buf id :: rest }
      | none => .fault .typeError
    | [] | [_] => .fault .stackUnderflow
    | _ => .fault .typeError
  | .stackBufFree =>
    match m.stack with
    | .buf id :: rest =>
      match getAlloc m.heap id with
      | .freed => .fault (.doubleFree id)
      | .live => .ok { m with stack := rest, heap := setAlloc m.heap id .freed }
    | [] => .fault .stackUnderflow
    | _ => .fault .typeError
  | .stackBufPairCall =>
    match m.stack with
    | .buf r2 :: .buf r1 :: rest =>
      if r1 == r2 then .fault (.aliasViolation r1)
      else
        match getAlloc m.heap r1, getAlloc m.heap r2 with
        | .live, .live =>
          .ok { m with
            stack := .data 0 :: rest,
            heap := setAlloc (setAlloc m.heap r1 .freed) r2 .freed }
        | .freed, _ => .fault (.useAfterFree r1)
        | _, .freed => .fault (.useAfterFree r2)
    | [] | [_] => .fault .stackUnderflow
    | _ => .fault .typeError
  | .dup =>
    match m.stack with
    | v :: rest => .ok { m with stack := v :: v :: rest }
    | [] => .fault .stackUnderflow
  | .over =>
    match m.stack with
    | top :: second :: rest => .ok { m with stack := second :: top :: second :: rest }
    | _ => .fault .stackUnderflow
  | .drop =>
    match m.stack with
    | _ :: rest => .ok { m with stack := rest }
    | [] => .fault .stackUnderflow
  | .swap =>
    match m.stack with
    | b :: a :: rest => .ok { m with stack := a :: b :: rest }
    | _ => .fault .stackUnderflow
  | .rot =>
    match m.stack with
    | c :: b :: a :: rest => .ok { m with stack := a :: c :: b :: rest }
    | _ => .fault .stackUnderflow
  | .dip body =>
    match m.stack with
    | saved :: rest =>
      match evalAfStmt body { m with stack := rest } with
      | .fault f => .fault f
      | .ok m1 => .ok { m1 with stack := saved :: m1.stack }
    | [] => .fault .stackUnderflow
  | .pair =>
    match m.stack with
    | b :: a :: rest => .ok { m with stack := .pairVal a b :: rest }
    | _ => .fault .stackUnderflow
  | .unpair =>
    match m.stack with
    | .pairVal a b :: rest => .ok { m with stack := b :: a :: rest }
    | .data v :: rest => .ok { m with stack := .data v :: .data v :: rest }
    | .inlVal x :: rest => .ok { m with stack := x :: x :: rest }
    | .inrVal x :: rest => .ok { m with stack := x :: x :: rest }
    | [] => .fault .stackUnderflow
    | .buf _ :: _ => .fault .typeError
    | .quoteVal _ :: _ => .fault .typeError
  | .inl =>
    match m.stack with
    | v :: rest => .ok { m with stack := .inlVal v :: rest }
    | [] => .fault .stackUnderflow
  | .inr =>
    match m.stack with
    | v :: rest => .ok { m with stack := .inrVal v :: rest }
    | [] => .fault .stackUnderflow
  | .unaryArith =>
    match m.stack with
    | v :: rest =>
      match v.scalarTag with
      | some n => .ok { m with stack := .data (n + 1) :: rest }
      | none => .fault .typeError
    | [] => .fault .stackUnderflow
  | .binaryArith =>
    match m.stack with
    | v2 :: v1 :: rest =>
      match v1.scalarTag, v2.scalarTag with
      | some a, some b => .ok { m with stack := .data (a * b + a + b) :: rest }
      | _, _ => .fault .typeError
    | _ => .fault .stackUnderflow
  | .ifBranch thenBody elseBody =>
    match m.stack with
    | v :: rest =>
      match v.scalarTag with
      | some c =>
        if c != 0 then evalAfStmt thenBody { m with stack := rest }
        else evalAfStmt elseBody { m with stack := rest }
      | none => .fault .typeError
    | [] => .fault .stackUnderflow
  | .caseBranch leftBody rightBody =>
    match m.stack with
    | .inlVal x :: rest => evalAfStmt leftBody { m with stack := x :: rest }
    | .inrVal x :: rest => evalAfStmt rightBody { m with stack := x :: rest }
    | .data v :: rest =>
      if v == 0 then evalAfStmt leftBody { m with stack := .data v :: rest }
      else evalAfStmt rightBody { m with stack := .data v :: rest }
    | .pairVal a _ :: rest => evalAfStmt leftBody { m with stack := a :: rest }
    | [] => .fault .stackUnderflow
    | .buf _ :: _ => .fault .typeError
    | .quoteVal _ :: _ => .fault .typeError
  | .iterateLoop body =>
    match m.stack with
    | v :: rest =>
      match v.scalarTag with
      | some count => evalIterate (evalAfStmt body) count { m with stack := rest }
      | none => .fault .typeError
    | [] => .fault .stackUnderflow

/-! ============================================================================
    SECTION 4: Shallow Structural Lemmas (Zero `omega`, Fast 8 MiB `nanoda_bin`)
    ============================================================================ -/

private theorem nodup_of_append_left {l1 l2 : List Nat} (h : Nodup (l1 ++ l2)) : Nodup l1 := by
  induction l1 with
  | nil => exact .nil
  | cons a as ih =>
    cases h with
    | cons hnot hnd =>
      exact .cons (fun hm => hnot (List.mem_append_left l2 hm)) (ih hnd)

private theorem nodup_of_append_right {l1 l2 : List Nat} (h : Nodup (l1 ++ l2)) : Nodup l2 := by
  induction l1 with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | cons _ hnd => exact ih hnd

private theorem nodup_append_disjoint {l1 l2 : List Nat} (h : Nodup (l1 ++ l2)) :
    ∀ x, x ∈ l1 → x ∉ l2 := by
  induction l1 with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
    cases h with
    | cons hnot hnd =>
      intro x hx h2
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hnot (List.mem_append_right as h2)
      · exact ih hnd x hm h2

private theorem nodup_append_intro {l1 l2 : List Nat}
    (h1 : Nodup l1) (h2 : Nodup l2) (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    Nodup (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | @cons a as hnot _ ih =>
    refine .cons ?_ (ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx)))
    intro hm
    rcases List.mem_append.mp hm with hL | hR
    · exact hnot hL
    · exact hdisj a (List.mem_cons_self ..) hR

private theorem nodup_swap_append {a b c : List Nat}
    (h : Nodup ((a ++ b) ++ c)) : Nodup ((b ++ a) ++ c) := by
  have hab : Nodup (a ++ b) := nodup_of_append_left h
  have hc : Nodup c := nodup_of_append_right h
  have hdisjC := nodup_append_disjoint h
  have ha : Nodup a := nodup_of_append_left hab
  have hb : Nodup b := nodup_of_append_right hab
  have hdisjAB := nodup_append_disjoint hab
  have hba : Nodup (b ++ a) :=
    nodup_append_intro hb ha (fun x hxb hxa => hdisjAB x hxa hxb)
  refine nodup_append_intro hba hc (fun x hx => ?_)
  rcases List.mem_append.mp hx with hxb | hxa
  · exact hdisjC x (List.mem_append_right a hxb)
  · exact hdisjC x (List.mem_append_left b hxa)

private theorem nodup_rot_append {a b c d : List Nat}
    (h : Nodup ((a ++ (b ++ c)) ++ d)) : Nodup ((c ++ (a ++ b)) ++ d) := by
  have habc : Nodup (a ++ (b ++ c)) := nodup_of_append_left h
  have hd : Nodup d := nodup_of_append_right h
  have hdisjD := nodup_append_disjoint h
  have ha : Nodup a := nodup_of_append_left habc
  have hbc : Nodup (b ++ c) := nodup_of_append_right habc
  have hdisjA := nodup_append_disjoint habc
  have hb : Nodup b := nodup_of_append_left hbc
  have hc : Nodup c := nodup_of_append_right hbc
  have hdisjBC := nodup_append_disjoint hbc
  have hab : Nodup (a ++ b) :=
    nodup_append_intro ha hb (fun x hxa hxb => hdisjA x hxa (List.mem_append_left c hxb))
  have hcab : Nodup (c ++ (a ++ b)) := by
    refine nodup_append_intro hc hab (fun x hxc hxab => ?_)
    rcases List.mem_append.mp hxab with hxa | hxb
    · exact hdisjA x hxa (List.mem_append_right b hxc)
    · exact hdisjBC x hxb hxc
  refine nodup_append_intro hcab hd (fun x hx => ?_)
  rcases List.mem_append.mp hx with hxc | hxab
  · exact hdisjD x (List.mem_append_right a (List.mem_append_right b hxc))
  · rcases List.mem_append.mp hxab with hxa | hxb
    · exact hdisjD x (List.mem_append_left (b ++ c) hxa)
    · exact hdisjD x (List.mem_append_right a (List.mem_append_left c hxb))

private theorem setRoot_length (rs : RootTable) (id : Nat) (v : RootState) :
    (setRoot rs id v).length = rs.length := by
  induction rs generalizing id with
  | nil => rfl
  | cons r rest ih =>
    cases id with
    | zero => rfl
    | succ k =>
      simp only [setRoot, List.length_cons]
      exact congrArg Nat.succ (ih k)

private theorem setAlloc_length (hs : AllocTable) (id : Nat) (v : AllocStatus) :
    (setAlloc hs id v).length = hs.length := by
  induction hs generalizing id with
  | nil => rfl
  | cons a rest ih =>
    cases id with
    | zero => rfl
    | succ k =>
      simp only [setAlloc, List.length_cons]
      exact congrArg Nat.succ (ih k)

private theorem getRoot_set_eq (rs : RootTable) (id : Nat) (v : RootState) (h : id < rs.length) :
    getRoot (setRoot rs id v) id = v := by
  induction rs generalizing id with
  | nil => cases h
  | cons r rest ih =>
    cases id with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ h)

private theorem getRoot_set_ne (rs : RootTable) (id j : Nat) (v : RootState) (hne : j ≠ id) :
    getRoot (setRoot rs id v) j = getRoot rs j := by
  induction rs generalizing id j with
  | nil => rfl
  | cons r rest ih =>
    cases id with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k => exact ih m k (fun h => hne (congrArg Nat.succ h))

private theorem getAlloc_set_ne (hs : AllocTable) (id j : Nat) (v : AllocStatus) (hne : j ≠ id) :
    getAlloc (setAlloc hs id v) j = getAlloc hs j := by
  induction hs generalizing id j with
  | nil => rfl
  | cons a rest ih =>
    cases id with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k => exact ih m k (fun h => hne (congrArg Nat.succ h))

private theorem liveRootIdsAux_ge (base : Nat) (rs : RootTable) :
    ∀ x, x ∈ liveRootIdsAux base rs → base ≤ x := by
  induction rs generalizing base with
  | nil => intro _ hx; cases hx
  | cons r rest ih =>
    cases r with
    | live =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ base) (ih (base + 1) x hm)
    | moved =>
      intro x hx
      exact Nat.le_trans (Nat.le_succ base) (ih (base + 1) x hx)

private theorem liveRootIdsAux_mem_iff (base : Nat) (rs : RootTable) (x : Nat) :
    x ∈ liveRootIdsAux base rs ↔ base ≤ x ∧ getRoot rs (x - base) = .live := by
  induction rs generalizing base with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨_, h⟩; cases h
  | cons r rest ih =>
    cases r with
    | live =>
      simp only [liveRootIdsAux, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | hm
        · rw [Nat.sub_self]; exact ⟨Nat.le_refl _, rfl⟩
        · have ⟨hle, hr⟩ := (ih (base + 1)).mp hm
          have hsub : x - base = (x - (base + 1)) + 1 := by
            cases hdiff : x - base with
            | zero =>
              have : x ≤ base := Nat.sub_eq_zero_iff_le.mp hdiff
              exact absurd (Nat.le_trans hle this) (Nat.not_succ_le_self base)
            | succ d =>
              have h1 : x - (base + 1) = d := by rw [Nat.sub_add_eq, hdiff]; rfl
              rw [h1]
          rw [hsub]
          exact ⟨Nat.le_trans (Nat.le_succ base) hle, hr⟩
      · intro ⟨hle, hr⟩
        by_cases heq : x = base
        · exact Or.inl heq
        · right
          have hlt : base < x := Nat.lt_of_le_of_ne hle (fun h => heq h.symm)
          apply (ih (base + 1)).mpr
          refine ⟨hlt, ?_⟩
          cases hdiff : x - base with
          | zero =>
            have : x ≤ base := Nat.sub_eq_zero_iff_le.mp hdiff
            exact absurd (Nat.le_trans hlt this) (Nat.not_succ_le_self base)
          | succ d =>
            rw [hdiff] at hr
            have h1 : x - (base + 1) = d := by rw [Nat.sub_add_eq, hdiff]; rfl
            rw [h1]
            exact hr
    | moved =>
      simp only [liveRootIdsAux]
      constructor
      · intro hm
        have ⟨hle, hr⟩ := (ih (base + 1)).mp hm
        have hsub : x - base = (x - (base + 1)) + 1 := by
          cases hdiff : x - base with
          | zero =>
            have : x ≤ base := Nat.sub_eq_zero_iff_le.mp hdiff
            exact absurd (Nat.le_trans hle this) (Nat.not_succ_le_self base)
          | succ d =>
            have h1 : x - (base + 1) = d := by rw [Nat.sub_add_eq, hdiff]; rfl
            rw [h1]
        rw [hsub]
        exact ⟨Nat.le_trans (Nat.le_succ base) hle, hr⟩
      · intro ⟨hle, hr⟩
        by_cases heq : x = base
        · subst heq; rw [Nat.sub_self] at hr; cases hr
        · have hlt : base < x := Nat.lt_of_le_of_ne hle (fun h => heq h.symm)
          apply (ih (base + 1)).mpr
          refine ⟨hlt, ?_⟩
          cases hdiff : x - base with
          | zero =>
            have : x ≤ base := Nat.sub_eq_zero_iff_le.mp hdiff
            exact absurd (Nat.le_trans hlt this) (Nat.not_succ_le_self base)
          | succ d =>
            rw [hdiff] at hr
            have h1 : x - (base + 1) = d := by rw [Nat.sub_add_eq, hdiff]; rfl
            rw [h1]
            exact hr

private theorem mem_liveRootIds_iff (rs : RootTable) (id : Nat) :
    id ∈ liveRootIds rs ↔ getRoot rs id = .live := by
  unfold liveRootIds
  rw [liveRootIdsAux_mem_iff]
  simp only [Nat.sub_zero]
  exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩

private theorem nodup_liveRootIdsAux (base : Nat) (rs : RootTable) :
    Nodup (liveRootIdsAux base rs) := by
  induction rs generalizing base with
  | nil => exact .nil
  | cons r rest ih =>
    cases r with
    | live =>
      refine .cons ?_ (ih (base + 1))
      intro hm
      exact Nat.not_succ_le_self base (liveRootIdsAux_ge (base + 1) rest base hm)
    | moved => exact ih (base + 1)

private theorem nodup_liveRootIds (rs : RootTable) : Nodup (liveRootIds rs) :=
  nodup_liveRootIdsAux 0 rs

private theorem liveRootIds_setMoved_mem (rs : RootTable) (id x : Nat) :
    x ∈ liveRootIds (setRoot rs id .moved) ↔ x ≠ id ∧ x ∈ liveRootIds rs := by
  rw [mem_liveRootIds_iff, mem_liveRootIds_iff]
  by_cases hxi : x = id
  · subst hxi
    constructor
    · intro hl
      by_cases hlt : x < rs.length
      · rw [getRoot_set_eq rs x .moved hlt] at hl; cases hl
      · have go : ∀ (l : RootTable) (k : Nat), l.length ≤ k → getRoot l k = .moved := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons _ _ ih =>
            intro k hk
            cases k with
            | zero => exact absurd hk (Nat.not_le_of_lt (Nat.succ_pos _))
            | succ m => exact ih m (Nat.le_of_succ_le_succ hk)
        have hnone := go (setRoot rs x .moved) x (by rw [setRoot_length]; exact Nat.le_of_not_lt hlt)
        rw [hnone] at hl; cases hl
    · intro ⟨hne, _⟩; exact absurd rfl hne
  · rw [getRoot_set_ne rs id x .moved hxi]
    exact ⟨fun h => ⟨hxi, h⟩, fun h => h.2⟩

private theorem joinRoots_length (a b : RootTable) (h : a.length = b.length) :
    (joinRoots a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [joinRoots, List.length_cons]
      exact congrArg Nat.succ (ih ys (Nat.succ.inj h))

private theorem getRoot_join_live_left (a b : RootTable) (id : Nat) :
    getRoot (joinRoots a b) id = .live → getRoot a id = .live := by
  induction a generalizing b id with
  | nil => intro h; cases h
  | cons x xs ih =>
    cases b with
    | nil => intro h; cases h
    | cons y ys =>
      cases id with
      | zero =>
        simp only [joinRoots, getRoot]
        cases x <;> cases y <;> intro h <;> first | rfl | cases h
      | succ k => exact ih ys k

private theorem getRoot_join_live_right (a b : RootTable) (id : Nat) :
    getRoot (joinRoots a b) id = .live → getRoot b id = .live := by
  induction a generalizing b id with
  | nil => intro h; cases h
  | cons x xs ih =>
    cases b with
    | nil => intro h; cases h
    | cons y ys =>
      cases id with
      | zero =>
        simp only [joinRoots, getRoot]
        cases x <;> cases y <;> intro h <;> first | rfl | cases h
      | succ k => exact ih ys k

private theorem rootsConserv_setMoved {tyRs concRs : RootTable} {id : Nat}
    (hc : RootsConserv tyRs concRs) :
    RootsConserv (setRoot tyRs id .moved) (setRoot concRs id .moved) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [setRoot_length, setRoot_length]; exact hc.1
  · by_cases hji : j = id
    · subst hji
      have : j ∈ liveRootIds (setRoot tyRs j .moved) := (mem_liveRootIds_iff _ _).mpr hj
      exact absurd rfl ((liveRootIds_setMoved_mem tyRs j j).mp this).1
    · rw [getRoot_set_ne tyRs id j .moved hji] at hj
      rw [getRoot_set_ne concRs id j .moved hji]
      exact hc.2 j hj

private theorem isPureData_valBufIds {v : ConcVal} (h : v.isPureData) : valBufIds v = [] := by
  induction v with
  | data _ => rfl
  | buf _ => cases h
  | quoteVal _ => cases h
  | inlVal x ih => exact ih h
  | inrVal x ih => exact ih h
  | pairVal a b iha ihb =>
      simp only [valBufIds, iha h.1, ihb h.2, List.append_nil]

private theorem scalarTag_of_empty_bufs {v : ConcVal} (h : v.isPureData) :
    ∃ n : Nat, v.scalarTag = some n := by
  cases v with
  | data n => exact ⟨n, rfl⟩
  | inlVal _ => exact ⟨0, rfl⟩
  | inrVal _ => exact ⟨1, rfl⟩
  | pairVal _ _ => exact ⟨2, rfl⟩
  | buf _ => cases h
  | quoteVal _ => cases h

private theorem evalIterate_frame (evalFn : ConcMachine → ExecResult)
    (hstep : ∀ m m', evalFn m = .ok m' →
      (∀ id, id ∈ allOwnedIds m' → id ∈ allOwnedIds m) ∧
      (∀ id, id ∉ allOwnedIds m → getAlloc m'.heap id = getAlloc m.heap id)) :
    ∀ (n : Nat) (m m' : ConcMachine),
      evalIterate evalFn n m = .ok m' →
      (∀ id, id ∈ allOwnedIds m' → id ∈ allOwnedIds m) ∧
      (∀ id, id ∉ allOwnedIds m → getAlloc m'.heap id = getAlloc m.heap id) := by
  intro n
  induction n with
  | zero => intro m m' h; cases h; exact ⟨fun _ hx => hx, fun _ _ => rfl⟩
  | succ k ih =>
      intro m m' h
      unfold evalIterate at h
      cases h1 : evalFn m with
      | fault _ => rw [h1] at h; cases h
      | ok m1 =>
          rw [h1] at h
          have ⟨hsub1, hheap1⟩ := hstep m m1 h1
          have ⟨hsub2, hheap2⟩ := ih m1 m' h
          refine ⟨fun id hid => hsub1 id (hsub2 id hid), fun id hnot => ?_⟩
          have hnot1 : id ∉ allOwnedIds m1 := fun hm1 => hnot (hsub1 id hm1)
          exact (hheap2 id hnot1).trans (hheap1 id hnot)

/-- **Standalone Ownership & Heap Frame Lemma (`evalAfStmt_frame`, `[R2-P2-10]`)**:
Every successful `evalAfStmt` execution:
1. NEVER invents new owned buffer IDs (`allOwnedIds m' ⊆ allOwnedIds m`), AND
2. NEVER modifies `m.heap` at any buffer ID outside `allOwnedIds m`!
This makes `dip` over a stack-resident `LinearBuf id` sound without needing to expose
the dipped handle to the `dip` body. -/
private theorem evalAfStmt_frame (prog : AfStmt) :
    ∀ (m m' : ConcMachine),
      evalAfStmt prog m = .ok m' →
      (∀ id, id ∈ allOwnedIds m' → id ∈ allOwnedIds m) ∧
      (∀ id, id ∉ allOwnedIds m → getAlloc m'.heap id = getAlloc m.heap id) := by
  induction prog with
  | nop => intro m m' h; cases h; exact ⟨fun _ hx => hx, fun _ _ => rfl⟩
  | seq s1 s2 ih1 ih2 =>
      intro m m' h
      unfold evalAfStmt at h
      cases h1 : evalAfStmt s1 m with
      | fault _ => rw [h1] at h; cases h
      | ok m1 =>
          rw [h1] at h
          have ⟨hs1, hh1⟩ := ih1 m m1 h1
          have ⟨hs2, hh2⟩ := ih2 m1 m' h
          exact ⟨fun id hid => hs1 id (hs2 id hid),
                 fun id hnot => (hh2 id (fun hm1 => hnot (hs1 id hm1))).trans (hh1 id hnot)⟩
  | pushData v =>
      intro m m' h; cases h
      exact ⟨fun id hid => by simpa [allOwnedIds, stackBufIds, valBufIds] using hid, fun _ _ => rfl⟩
  | pushQuote q =>
      intro m m' h; cases h
      exact ⟨fun id hid => by simpa [allOwnedIds, stackBufIds, valBufIds] using hid, fun _ _ => rfl⟩
  | bufLoad id =>
      intro m m' h; unfold evalAfStmt at h
      cases h1 : getRoot m.roots id with
      | moved => rw [h1] at h; cases h
      | live =>
          cases h2 : getAlloc m.heap id with
          | freed => simp only [h1, h2] at h; cases h
          | live =>
              cases hst : m.stack with
              | nil => simp only [h1, h2, hst] at h; cases h
              | cons v vs =>
                  cases ht : v.scalarTag with
                  | none => simp only [h1, h2, hst, ht] at h; cases h
                  | some idx =>
                      simp only [h1, h2, hst, ht] at h; cases h
                      refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
                      unfold allOwnedIds at hx ⊢; rw [hst]
                      simp only [stackBufIds, valBufIds, List.nil_append] at hx ⊢
                      rcases List.mem_append.mp hx with hs | hr
                      · exact List.mem_append_left _ (List.mem_append_right _ hs)
                      · exact List.mem_append_right _ hr
  | bufStore id =>
      intro m m' h; unfold evalAfStmt at h
      cases h1 : getRoot m.roots id with
      | moved => rw [h1] at h; cases h
      | live =>
          cases h2 : getAlloc m.heap id with
          | freed => simp only [h1, h2] at h; cases h
          | live =>
              cases hst : m.stack with
              | nil => simp only [h1, h2, hst] at h; cases h
              | cons v1 rest1 =>
                  cases rest1 with
                  | nil => simp only [h1, h2, hst] at h; cases h
                  | cons v2 vs =>
                      cases ht1 : v1.scalarTag <;> cases ht2 : v2.scalarTag <;>
                        simp only [h1, h2, hst, ht1, ht2] at h <;> try (cases h; done)
                      cases h
                      refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
                      unfold allOwnedIds at hx ⊢; rw [hst]
                      simp only [stackBufIds]
                      rcases List.mem_append.mp hx with hs | hr
                      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hs))
                      · exact List.mem_append_right _ hr
  | bufHandle id =>
      intro m m' h; unfold evalAfStmt at h
      cases h1 : getRoot m.roots id with
      | moved => rw [h1] at h; cases h
      | live =>
          cases h2 : getAlloc m.heap id with
          | freed => simp only [h1, h2] at h; cases h
          | live =>
              simp only [h1, h2] at h; cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢
              simp only [stackBufIds, valBufIds, List.cons_append, List.nil_append] at hx
              rcases List.mem_cons.mp hx with rfl | hrest
              · exact List.mem_append_right _ ((mem_liveRootIds_iff m.roots x).mpr h1)
              · rcases List.mem_append.mp hrest with hs | hr
                · exact List.mem_append_left _ hs
                · exact List.mem_append_right _ ((liveRootIds_setMoved_mem m.roots id x).mp hr).2
  | bufFreeRoot id =>
      intro m m' h; unfold evalAfStmt at h
      cases h1 : getRoot m.roots id with
      | moved => rw [h1] at h; cases h
      | live =>
          cases h2 : getAlloc m.heap id with
          | freed => simp only [h1, h2] at h; cases h
          | live =>
              simp only [h1, h2] at h; cases h
              have hidMem : id ∈ allOwnedIds m :=
                List.mem_append_right _ ((mem_liveRootIds_iff m.roots id).mpr h1)
              refine ⟨fun x hx => ?_, fun x hnot => ?_⟩
              · rcases List.mem_append.mp hx with hs | hr
                · exact List.mem_append_left _ hs
                · exact List.mem_append_right _ ((liveRootIds_setMoved_mem m.roots id x).mp hr).2
              · have hne : x ≠ id := fun heq => hnot (heq ▸ hidMem)
                exact getAlloc_set_ne m.heap id x .freed hne
  | stackBufLoad =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v1 rest1 =>
          cases rest1 with
          | nil => simp only [hst] at h; cases h
          | cons v2 vs =>
              cases v2 with
              | data _ | quoteVal _ | inlVal _ | inrVal _ | pairVal _ _ => simp only [hst] at h; cases h
              | buf id =>
                  cases ht : v1.scalarTag with
                  | none => simp only [hst, ht] at h; cases h
                  | some idx =>
                      cases ha : getAlloc m.heap id with
                      | freed => simp only [hst, ht, ha] at h; cases h
                      | live =>
                          simp only [hst, ht, ha] at h; cases h
                          refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
                          unfold allOwnedIds at hx ⊢; rw [hst]
                          simp only [stackBufIds, valBufIds, List.nil_append] at hx ⊢
                          rcases List.mem_append.mp hx with hs | hr
                          · exact List.mem_append_left _ (List.mem_append_right _ hs)
                          · exact List.mem_append_right _ hr
  | stackBufFree =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          cases v with
          | data _ | quoteVal _ | inlVal _ | inrVal _ | pairVal _ _ => simp only [hst] at h; cases h
          | buf id =>
              cases ha : getAlloc m.heap id with
              | freed => simp only [hst, ha] at h; cases h
              | live =>
                  simp only [hst, ha] at h; cases h
                  have hidMem : id ∈ allOwnedIds m := by
                    unfold allOwnedIds; rw [hst]
                    exact List.mem_append_left _ (by simp [stackBufIds, valBufIds])
                  refine ⟨fun x hx => ?_, fun x hnot => ?_⟩
                  · unfold allOwnedIds at hx ⊢; rw [hst]
                    rcases List.mem_append.mp hx with hs | hr
                    · exact List.mem_append_left _ (List.mem_append_right _ hs)
                    · exact List.mem_append_right _ hr
                  · exact getAlloc_set_ne m.heap id x .freed (fun heq => hnot (heq ▸ hidMem))
  | stackBufPairCall =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v2 rest1 =>
          cases rest1 with
          | nil => simp only [hst] at h; cases h
          | cons v1 vs =>
              cases v2 <;> try (simp only [hst] at h; cases h; done)
              cases v1 <;> try (simp only [hst] at h; cases h; done)
              rename_i r2 r1
              simp only [hst] at h
              split at h
              · cases h
              · cases ha1 : getAlloc m.heap r1 <;> cases ha2 : getAlloc m.heap r2 <;>
                  simp only [ha1, ha2] at h <;> try (cases h; done)
                cases h
                have hr2Mem : r2 ∈ allOwnedIds m := by
                  unfold allOwnedIds; rw [hst]; simp [stackBufIds, valBufIds]
                have hr1Mem : r1 ∈ allOwnedIds m := by
                  unfold allOwnedIds; rw [hst]; simp [stackBufIds, valBufIds]
                refine ⟨fun x hx => ?_, fun x hnot => ?_⟩
                · unfold allOwnedIds at hx ⊢; rw [hst]
                  simp only [stackBufIds, valBufIds, List.nil_append] at hx ⊢
                  rcases List.mem_append.mp hx with hs | hr
                  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hs))
                  · exact List.mem_append_right _ hr
                · have hne2 : x ≠ r2 := fun heq => hnot (heq ▸ hr2Mem)
                  have hne1 : x ≠ r1 := fun heq => hnot (heq ▸ hr1Mem)
                  rw [getAlloc_set_ne _ r2 x .freed hne2, getAlloc_set_ne _ r1 x .freed hne1]
  | dup =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          simp only [hst] at h; cases h
          refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
          unfold allOwnedIds at hx ⊢; rw [hst]
          simp only [stackBufIds] at hx ⊢
          rcases List.mem_append.mp hx with hs | hr
          · rcases List.mem_append.mp hs with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact List.mem_append_left _ h2
          · exact List.mem_append_right _ hr
  | over =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v1 rest1 =>
          cases rest1 with
          | nil => simp only [hst] at h; cases h
          | cons v2 vs =>
              simp only [hst] at h; cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · rcases List.mem_append.mp hs with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h1))
                · exact List.mem_append_left _ h2
              · exact List.mem_append_right _ hr
  | drop =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          simp only [hst] at h; cases h
          refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
          unfold allOwnedIds at hx ⊢; rw [hst]
          rcases List.mem_append.mp hx with hs | hr
          · exact List.mem_append_left _ (List.mem_append_right _ hs)
          · exact List.mem_append_right _ hr
  | swap =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons vb rest1 =>
          cases rest1 with
          | nil => simp only [hst] at h; cases h
          | cons va vs =>
              simp only [hst] at h; cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · rcases List.mem_append.mp hs with ha | hbs
                · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ha))
                · rcases List.mem_append.mp hbs with hb | hvs
                  · exact List.mem_append_left _ (List.mem_append_left _ hb)
                  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hvs))
              · exact List.mem_append_right _ hr
  | rot =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons vc rest1 =>
          cases rest1 with
          | nil => simp only [hst] at h; cases h
          | cons vb rest2 =>
              cases rest2 with
              | nil => simp only [hst] at h; cases h
              | cons va vs =>
                  simp only [hst] at h; cases h
                  refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
                  unfold allOwnedIds at hx ⊢; rw [hst]
                  simp only [stackBufIds] at hx ⊢
                  rcases List.mem_append.mp hx with hs | hr
                  · rcases List.mem_append.mp hs with ha | hcbvs
                    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ha)))
                    · rcases List.mem_append.mp hcbvs with hc | hbvs
                      · exact List.mem_append_left _ (List.mem_append_left _ hc)
                      · rcases List.mem_append.mp hbvs with hb | hvs
                        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb))
                        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hvs)))
                  · exact List.mem_append_right _ hr
  | dip body ihB =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons saved rest =>
          simp only [hst] at h
          cases hb : evalAfStmt body { m with stack := rest } with
          | fault _ => rw [hb] at h; cases h
          | ok m1 =>
              rw [hb] at h; cases h
              have ⟨hsub1, hheap1⟩ := ihB { m with stack := rest } m1 hb
              have hAllM : allOwnedIds m = valBufIds saved ++ allOwnedIds { m with stack := rest } := by
                unfold allOwnedIds; rw [hst]; simp only [stackBufIds, List.append_assoc]
              refine ⟨fun x hx => ?_, fun x hnot => ?_⟩
              · have hAllM' : allOwnedIds { m1 with stack := saved :: m1.stack } =
                    valBufIds saved ++ allOwnedIds m1 := by
                  unfold allOwnedIds; simp only [stackBufIds, List.append_assoc]
                rw [hAllM'] at hx
                rw [hAllM]
                rcases List.mem_append.mp hx with hs | hm1
                · exact List.mem_append_left _ hs
                · exact List.mem_append_right _ (hsub1 x hm1)
              · rw [hAllM] at hnot
                have hnot0 : x ∉ allOwnedIds { m with stack := rest } :=
                  fun h0 => hnot (List.mem_append_right _ h0)
                exact hheap1 x hnot0
  | pair =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons vb rest1 =>
          cases rest1 with
          | nil => simp only [hst] at h; cases h
          | cons va vs =>
              simp only [hst] at h; cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds, valBufIds] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · rcases List.mem_append.mp hs with hab | hvs
                · rcases List.mem_append.mp hab with ha | hb
                  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ha))
                  · exact List.mem_append_left _ (List.mem_append_left _ hb)
                · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hvs))
              · exact List.mem_append_right _ hr
  | unpair =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          simp only [hst] at h
          cases v with
          | buf _ | quoteVal _ => cases h
          | data n =>
              cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]; simpa [stackBufIds, valBufIds] using hx
          | inlVal y =>
              cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds, valBufIds] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · rcases List.mem_append.mp hs with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_left _ h2
              · exact List.mem_append_right _ hr
          | inrVal y =>
              cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds, valBufIds] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · rcases List.mem_append.mp hs with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_left _ h2
              · exact List.mem_append_right _ hr
          | pairVal a b =>
              cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds, valBufIds] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · rcases List.mem_append.mp hs with hb | havs
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
                · rcases List.mem_append.mp havs with ha | hvs
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))
                  · exact List.mem_append_left _ (List.mem_append_right _ hvs)
              · exact List.mem_append_right _ hr
  | inl =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          simp only [hst] at h; cases h
          exact ⟨fun x hx => by unfold allOwnedIds at hx ⊢; rw [hst]; simpa [stackBufIds, valBufIds] using hx,
                 fun _ _ => rfl⟩
  | inr =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          simp only [hst] at h; cases h
          exact ⟨fun x hx => by unfold allOwnedIds at hx ⊢; rw [hst]; simpa [stackBufIds, valBufIds] using hx,
                 fun _ _ => rfl⟩
  | unaryArith =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          cases ht : v.scalarTag with
          | none => simp only [hst, ht] at h; cases h
          | some n =>
              simp only [hst, ht] at h; cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds, valBufIds, List.nil_append] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · exact List.mem_append_left _ (List.mem_append_right _ hs)
              · exact List.mem_append_right _ hr
  | binaryArith =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v2 rest1 =>
          cases rest1 with
          | nil => simp only [hst] at h; cases h
          | cons v1 vs =>
              cases ht1 : v1.scalarTag <;> cases ht2 : v2.scalarTag <;>
                simp only [hst, ht1, ht2] at h <;> try (cases h; done)
              cases h
              refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
              unfold allOwnedIds at hx ⊢; rw [hst]
              simp only [stackBufIds, valBufIds, List.nil_append] at hx ⊢
              rcases List.mem_append.mp hx with hs | hr
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hs))
              · exact List.mem_append_right _ hr
  | ifBranch tB eB ihT ihE =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          cases ht : v.scalarTag with
          | none => simp only [hst, ht] at h; cases h
          | some c =>
              simp only [hst, ht] at h
              have hAllM : allOwnedIds m = valBufIds v ++ allOwnedIds { m with stack := vs } := by
                unfold allOwnedIds; rw [hst]; simp only [stackBufIds, List.append_assoc]
              split at h
              · have ⟨hs, hh⟩ := ihT { m with stack := vs } m' h
                exact ⟨fun x hx => by rw [hAllM]; exact List.mem_append_right _ (hs x hx),
                       fun x hnot => hh x (fun h0 => hnot (by rw [hAllM]; exact List.mem_append_right _ h0))⟩
              · have ⟨hs, hh⟩ := ihE { m with stack := vs } m' h
                exact ⟨fun x hx => by rw [hAllM]; exact List.mem_append_right _ (hs x hx),
                       fun x hnot => hh x (fun h0 => hnot (by rw [hAllM]; exact List.mem_append_right _ h0))⟩
  | caseBranch lB rB ihL ihR =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          simp only [hst] at h
          cases v with
          | buf _ | quoteVal _ => cases h
          | inlVal x =>
              have ⟨hs, hh⟩ := ihL { m with stack := x :: vs } m' h
              have hEq : allOwnedIds { m with stack := x :: vs } = allOwnedIds m := by
                unfold allOwnedIds; rw [hst]; simp [stackBufIds, valBufIds]
              exact ⟨fun z hz => hEq ▸ hs z hz, fun z hnot => hh z (hEq ▸ hnot)⟩
          | inrVal x =>
              have ⟨hs, hh⟩ := ihR { m with stack := x :: vs } m' h
              have hEq : allOwnedIds { m with stack := x :: vs } = allOwnedIds m := by
                unfold allOwnedIds; rw [hst]; simp [stackBufIds, valBufIds]
              exact ⟨fun z hz => hEq ▸ hs z hz, fun z hnot => hh z (hEq ▸ hnot)⟩
          | data n =>
              have hEq : allOwnedIds { m with stack := .data n :: vs } = allOwnedIds m := by
                unfold allOwnedIds; rw [hst]
              by_cases hn : n = 0
              · simp only [hn, beq_self_eq_true, ↓reduceIte] at h
                have ⟨hs, hh⟩ := ihL { m with stack := .data 0 :: vs } m' h
                rw [hn] at hEq
                exact ⟨fun z hz => hEq ▸ hs z hz, fun z hnot => hh z (hEq ▸ hnot)⟩
              · simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte] at h
                have ⟨hs, hh⟩ := ihR { m with stack := .data n :: vs } m' h
                exact ⟨fun z hz => hEq ▸ hs z hz, fun z hnot => hh z (hEq ▸ hnot)⟩
          | pairVal a b =>
              have ⟨hs, hh⟩ := ihL { m with stack := a :: vs } m' h
              have hSub : ∀ z, z ∈ allOwnedIds { m with stack := a :: vs } → z ∈ allOwnedIds m := by
                intro z hz; unfold allOwnedIds at hz ⊢; rw [hst]; simp only [stackBufIds, valBufIds] at hz ⊢
                rcases List.mem_append.mp hz with h1 | h2
                · rcases List.mem_append.mp h1 with ha | hvs
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))
                  · exact List.mem_append_left _ (List.mem_append_right _ hvs)
                · exact List.mem_append_right _ h2
              exact ⟨fun z hz => hSub z (hs z hz), fun z hnot => hh z (fun h0 => hnot (hSub z h0))⟩
  | iterateLoop body ihB =>
      intro m m' h; unfold evalAfStmt at h
      cases hst : m.stack with
      | nil => simp only [hst] at h; cases h
      | cons v vs =>
          cases ht : v.scalarTag with
          | none => simp only [hst, ht] at h; cases h
          | some count =>
              simp only [hst, ht] at h
              have hAllM : allOwnedIds m = valBufIds v ++ allOwnedIds { m with stack := vs } := by
                unfold allOwnedIds; rw [hst]; simp only [stackBufIds, List.append_assoc]
              have ⟨hs, hh⟩ := evalIterate_frame (evalAfStmt body) ihB count { m with stack := vs } m' h
              exact ⟨fun x hx => by rw [hAllM]; exact List.mem_append_right _ (hs x hx),
                     fun x hnot => hh x (fun h0 => hnot (by rw [hAllM]; exact List.mem_append_right _ h0))⟩

private theorem append_eq_nil_iff {a b : List Nat} (h : a ++ b = []) : a = [] ∧ b = [] := by
  cases a with
  | nil => exact ⟨rfl, h⟩
  | cons _ _ => cases h

private theorem checkAfStmt_preserves_rootsLen (s : AfStmt) :
    ∀ rs st rs' st', checkAfStmt s rs st = some (rs', st') → rs'.length = rs.length := by
  induction s with
  | nop => intro _ _ _ _ h; cases h; rfl
  | seq s1 s2 ih1 ih2 =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases h1 : checkAfStmt s1 rs st with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨rs1, st1⟩
      rw [h1] at h
      exact (ih2 rs1 st1 rs' st' h).trans (ih1 rs st rs1 st1 h1)
  | pushData _ => intro _ _ _ _ h; cases h; rfl
  | pushQuote _ => intro _ _ _ _ h; cases h; rfl
  | bufLoad id =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    split at h
    · cases h
    · cases st with
      | nil => cases h
      | cons t rest => cases t <;> cases h <;> rfl
  | bufStore id =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    split at h
    · cases h
    · cases st with
      | nil => cases h
      | cons t1 rest1 =>
        cases t1 with
        | linearBuf _ | quote _ => cases h
        | data =>
          cases rest1 with
          | nil => cases h
          | cons t2 rest2 => cases t2 <;> cases h <;> rfl
  | bufHandle id =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    split at h
    · cases h
    · cases h; exact setRoot_length rs id .moved
  | bufFreeRoot id =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    split at h
    · cases h
    · cases h; exact setRoot_length rs id .moved
  | stackBufLoad =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t1 rest1 =>
      cases t1 with
      | linearBuf _ | quote _ => cases h
      | data =>
        cases rest1 with
        | nil => cases h
        | cons t2 rest2 => cases t2 <;> cases h <;> rfl
  | stackBufFree =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest => cases t <;> cases h <;> rfl
  | stackBufPairCall =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t1 rest1 =>
      cases t1 with
      | data | quote _ => cases h
      | linearBuf r2 =>
        cases rest1 with
        | nil => cases h
        | cons t2 rest2 =>
          cases t2 with
          | data | quote _ => cases h
          | linearBuf r1 =>
            dsimp only at h
            split at h
            · cases h
            · cases h; rfl
  | dup =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest => cases t <;> cases h <;> rfl
  | over =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons top rest1 =>
      cases rest1 with
      | nil => cases h
      | cons t2 rest2 => cases t2 <;> cases h <;> rfl
  | drop =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st <;> cases h <;> rfl
  | swap =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons b rest1 => cases rest1 <;> cases h <;> rfl
  | rot =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons c rest1 =>
      cases rest1 with
      | nil => cases h
      | cons b rest2 => cases rest2 <;> cases h <;> rfl
  | dip body ihB =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons saved rest =>
      dsimp only at h
      cases hB : checkAfStmt body rs rest with
      | none => rw [hB] at h; cases h
      | some p =>
        rcases p with ⟨rs1, st1⟩
        rw [hB] at h; cases h
        exact ihB rs rest rs' st1 hB
  | pair =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t1 rest1 =>
      cases t1 with
      | linearBuf _ | quote _ => cases h
      | data =>
        cases rest1 with
        | nil => cases h
        | cons t2 rest2 => cases t2 <;> cases h <;> rfl
  | unpair =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest => cases t <;> cases h <;> rfl
  | inl =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest => cases t <;> cases h <;> rfl
  | inr =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest => cases t <;> cases h <;> rfl
  | unaryArith =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest => cases t <;> cases h <;> rfl
  | binaryArith =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t1 rest1 =>
      cases t1 with
      | linearBuf _ | quote _ => cases h
      | data =>
        cases rest1 with
        | nil => cases h
        | cons t2 rest2 => cases t2 <;> cases h <;> rfl
  | ifBranch tB eB ihT ihE =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases h
      | data =>
        dsimp only at h
        cases hT : checkAfStmt tB rs rest with
        | none => rw [hT] at h; cases h
        | some pT =>
          rcases pT with ⟨tRs, tSt⟩
          rw [hT] at h
          cases hE : checkAfStmt eB rs rest with
          | none => rw [hE] at h; cases h
          | some pE =>
            rcases pE with ⟨eRs, eSt⟩
            rw [hE] at h
            dsimp only at h
            split at h
            · injection h with hp
              injection hp with hrs _
              subst hrs
              have hlT := ihT rs rest tRs tSt hT
              have hlE := ihE rs rest eRs eSt hE
              exact (joinRoots_length tRs eRs (hlT.trans hlE.symm)).trans hlT
            · cases h
  | caseBranch lB rB ihL ihR =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases h
      | data =>
        dsimp only at h
        cases hL : checkAfStmt lB rs (.data :: rest) with
        | none => rw [hL] at h; cases h
        | some pL =>
          rcases pL with ⟨lRs, lSt⟩
          rw [hL] at h
          cases hR : checkAfStmt rB rs (.data :: rest) with
          | none => rw [hR] at h; cases h
          | some pR =>
            rcases pR with ⟨rRs, rSt⟩
            rw [hR] at h
            dsimp only at h
            split at h
            · injection h with hp
              injection hp with hrs _
              subst hrs
              have hlL := ihL rs (.data :: rest) lRs lSt hL
              have hlR := ihR rs (.data :: rest) rRs rSt hR
              exact (joinRoots_length lRs rRs (hlL.trans hlR.symm)).trans hlL
            · cases h
  | iterateLoop body _ =>
    intro rs st rs' st' h
    unfold checkAfStmt at h
    cases st with
    | nil => cases h
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases h
      | data =>
        dsimp only at h
        cases hB : checkAfStmt body rs rest with
        | none => rw [hB] at h; cases h
        | some pB =>
          rcases pB with ⟨bRs, bSt⟩
          rw [hB] at h
          dsimp only at h
          split at h
          · cases h; rfl
          · cases h

private theorem evalIterate_preserves
    (body : AfStmt) (rs : RootTable) (st : TyStack)
    (hstep : ∀ m : ConcMachine,
      LinearConservation m → StateMatches rs st m →
      ∃ m', evalAfStmt body m = .ok m' ∧ LinearConservation m' ∧ StateMatches rs st m') :
    ∀ (k : Nat) (m : ConcMachine),
      LinearConservation m → StateMatches rs st m →
      ∃ m', evalIterate (evalAfStmt body) k m = .ok m' ∧
            LinearConservation m' ∧ StateMatches rs st m' := by
  intro k
  induction k with
  | zero => intro m hlc hsm; exact ⟨m, rfl, hlc, hsm⟩
  | succ r ih =>
    intro m hlc hsm
    rcases hstep m hlc hsm with ⟨m1, hev1, hlc1, hsm1⟩
    unfold evalIterate
    rw [hev1]
    exact ih m1 hlc1 hsm1

private theorem isLiveRoot_eq_true_imp {rs : RootTable} {id : Nat}
    (h : isLiveRoot rs id = true) : getRoot rs id = .live := by
  unfold isLiveRoot at h
  cases hr : getRoot rs id with
  | live => rfl
  | moved => rw [hr] at h; cases h

private theorem lc_replace_empty_top {m : ConcMachine} {v v' : ConcVal} {vs : List ConcVal}
    (hst : m.stack = v :: vs) (hv : valBufIds v = []) (hv' : valBufIds v' = [])
    (hlc : LinearConservation m) :
    LinearConservation { m with stack := v' :: vs } := by
  have heq : allOwnedIds { m with stack := v' :: vs } = allOwnedIds m := by
    unfold allOwnedIds
    rw [hst]
    simp only [stackBufIds, hv, hv', List.nil_append]
  refine ⟨?_, ?_, hlc.2.2⟩
  · rw [heq]; exact hlc.1
  · intro x hx; rw [heq] at hx; exact hlc.2.1 x hx

private theorem lc_pop_empty_top {m : ConcMachine} {v : ConcVal} {vs : List ConcVal}
    (hst : m.stack = v :: vs) (hv : valBufIds v = [])
    (hlc : LinearConservation m) :
    LinearConservation { m with stack := vs } := by
  have heq : allOwnedIds { m with stack := vs } = allOwnedIds m := by
    unfold allOwnedIds
    rw [hst]
    simp only [stackBufIds, hv, List.nil_append]
  refine ⟨?_, ?_, hlc.2.2⟩
  · rw [heq]; exact hlc.1
  · intro x hx; rw [heq] at hx; exact hlc.2.1 x hx

private theorem lc_push_empty {m : ConcMachine} {v : ConcVal} (hv : valBufIds v = [])
    (hlc : LinearConservation m) :
    LinearConservation { m with stack := v :: m.stack } := by
  have heq : allOwnedIds { m with stack := v :: m.stack } = allOwnedIds m := by
    unfold allOwnedIds
    simp only [stackBufIds, hv, List.nil_append]
  refine ⟨?_, ?_, hlc.2.2⟩
  · rw [heq]; exact hlc.1
  · intro x hx; rw [heq] at hx; exact hlc.2.1 x hx

private theorem stackMatches_cons_inv {t : TyVal} {ts : TyStack} {stk : List ConcVal}
    (h : StackMatches (t :: ts) stk) :
    ∃ v vs, stk = v :: vs ∧ ValMatches t v ∧ StackMatches ts vs := by
  cases h with
  | cons hv hrest => exact ⟨_, _, rfl, hv, hrest⟩

/-! ============================================================================
    SECTION 5: Main Theorems (`affine_check_preserves_linear_conservation`,
               `affine_check_init_linear_conservation`)
    ============================================================================ -/

/-- **Main Soundness Theorem (`affine_check_preserves_linear_conservation`)**:
For EVERY program `prog` accepted by the hardened `affine_check` (`checkAfStmt prog tyRs tySt =
some (tyRs', tySt')`) and EVERY concrete machine state `m` satisfying `LinearConservation m` and
`StateMatches tyRs tySt m`:
1. Concrete execution succeeds cleanly (`evalAfStmt prog m = .ok m'`) — NEVER hitting
   `.doubleFree`, `.useAfterFree`, `.aliasViolation`, `.typeError`, or `.stackUnderflow`!
2. `LinearConservation m'` holds: each live `LinearBuf(id)` occurs **at most once** across
   `m'.stack` + live `m'.roots`, AND every owned buffer ID is genuinely `.live` in `m'.heap`!
3. `StateMatches tyRs' tySt' m'` holds inductively! -/
theorem affine_check_preserves_linear_conservation (prog : AfStmt) :
    ∀ (tyRs tyRs' : RootTable) (tySt tySt' : TyStack) (m : ConcMachine),
      checkAfStmt prog tyRs tySt = some (tyRs', tySt') →
      LinearConservation m →
      StateMatches tyRs tySt m →
      ∃ m' : ConcMachine,
        evalAfStmt prog m = .ok m' ∧
        LinearConservation m' ∧
        StateMatches tyRs' tySt' m' := by
  induction prog with
  | nop =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    cases hchk
    exact ⟨m, rfl, hlc, hsm⟩
  | seq s1 s2 ih1 ih2 =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases h1 : checkAfStmt s1 tyRs tySt with
    | none => rw [h1] at hchk; cases hchk
    | some p1 =>
      rcases p1 with ⟨rs1, st1⟩
      rw [h1] at hchk
      rcases ih1 tyRs rs1 tySt st1 m h1 hlc hsm with ⟨m1, hev1, hlc1, hsm1⟩
      rcases ih2 rs1 tyRs' st1 tySt' m1 hchk hlc1 hsm1 with ⟨m2, hev2, hlc2, hsm2⟩
      refine ⟨m2, ?_, hlc2, hsm2⟩
      unfold evalAfStmt; rw [hev1]; exact hev2
  | pushData v =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    cases hchk
    exact ⟨{ m with stack := .data v :: m.stack }, rfl,
      lc_push_empty rfl hlc, ⟨hsm.1, .cons trivial hsm.2⟩⟩
  | pushQuote q =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    cases hchk
    exact ⟨{ m with stack := .quoteVal q :: m.stack }, rfl,
      lc_push_empty rfl hlc, ⟨hsm.1, .cons rfl hsm.2⟩⟩
  | bufLoad id =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases hlive : isLiveRoot tyRs id with
    | false => rw [hlive] at hchk; cases hchk
    | true =>
      rw [hlive] at hchk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hConcLive := hsm.1.2 id (isLiveRoot_eq_true_imp hlive)
      have hHeapLive := hlc.2.1 id
        (List.mem_append_right _ ((mem_liveRootIds_iff m.roots id).mpr hConcLive))
      cases tySt with
      | nil => cases hchk
      | cons t rest =>
        cases t with
        | linearBuf _ | quote _ => cases hchk
        | data =>
          cases hchk
          rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
          rcases scalarTag_of_empty_bufs hv with ⟨idx, htag⟩
          refine ⟨{ m with stack := .data (idx + id) :: vs }, ?_,
            lc_replace_empty_top hst (isPureData_valBufIds hv) rfl hlc, ⟨hsm.1, .cons trivial hrest⟩⟩
          simp only [evalAfStmt, hConcLive, hHeapLive, hst, htag]
  | bufStore id =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases hlive : isLiveRoot tyRs id with
    | false => rw [hlive] at hchk; cases hchk
    | true =>
      rw [hlive] at hchk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hConcLive := hsm.1.2 id (isLiveRoot_eq_true_imp hlive)
      have hHeapLive := hlc.2.1 id
        (List.mem_append_right _ ((mem_liveRootIds_iff m.roots id).mpr hConcLive))
      cases tySt with
      | nil => cases hchk
      | cons t1 rest1 =>
        cases t1 with
        | linearBuf _ | quote _ => cases hchk
        | data =>
          cases rest1 with
          | nil => cases hchk
          | cons t2 rest2 =>
            cases t2 with
            | linearBuf _ | quote _ => cases hchk
            | data =>
              cases hchk
              rcases stackMatches_cons_inv hsm.2 with ⟨v1, vs1, hst1, hv1, hrest1⟩
              rcases stackMatches_cons_inv hrest1 with ⟨v2, vs2, hst2, hv2, hrest2⟩
              subst hst2
              rcases scalarTag_of_empty_bufs hv1 with ⟨_, htag1⟩
              rcases scalarTag_of_empty_bufs hv2 with ⟨_, htag2⟩
              have hlc1 := lc_pop_empty_top hst1 (isPureData_valBufIds hv1) hlc
              have hlc2 := lc_pop_empty_top (m := { m with stack := v2 :: vs2 }) rfl (isPureData_valBufIds hv2) hlc1
              refine ⟨{ m with stack := vs2 }, ?_, hlc2, ⟨hsm.1, hrest2⟩⟩
              simp only [evalAfStmt, hConcLive, hHeapLive, hst1, htag1, htag2]
  | bufHandle id =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases hlive : isLiveRoot tyRs id with
    | false => rw [hlive] at hchk; cases hchk
    | true =>
      rw [hlive] at hchk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hchk
      have hConcLive := hsm.1.2 id (isLiveRoot_eq_true_imp hlive)
      have hIdRoot : id ∈ liveRootIds m.roots := (mem_liveRootIds_iff m.roots id).mpr hConcLive
      have hHeapLive := hlc.2.1 id (List.mem_append_right _ hIdRoot)
      have hStNd : Nodup (stackBufIds m.stack) := nodup_of_append_left hlc.1
      have hDisj := nodup_append_disjoint hlc.1
      have hIdNotSt : id ∉ stackBufIds m.stack := fun hm => hDisj id hm hIdRoot
      let m' : ConcMachine := { m with roots := setRoot m.roots id .moved, stack := .buf id :: m.stack }
      refine ⟨m', ?_, ?_, ?_⟩
      · unfold evalAfStmt; rw [hConcLive, hHeapLive]
      · refine ⟨?_, ?_, ?_⟩
        · unfold allOwnedIds
          dsimp only [m', stackBufIds, valBufIds]
          simp only [List.cons_append, List.nil_append]
          refine .cons ?_ ?_
          · intro hm
            rcases List.mem_append.mp hm with hInSt | hInRt
            · exact hIdNotSt hInSt
            · exact ((liveRootIds_setMoved_mem m.roots id id).mp hInRt).1 rfl
          · refine nodup_append_intro hStNd (nodup_liveRootIds _) (fun x hxs hxr => ?_)
            exact hDisj x hxs ((liveRootIds_setMoved_mem m.roots id x).mp hxr).2
        · intro x hx
          unfold allOwnedIds at hx
          dsimp only [m', stackBufIds, valBufIds] at hx
          rcases List.mem_append.mp hx with hInSt | hInRt
          · rcases List.mem_cons.mp hInSt with rfl | hInOldSt
            · exact hHeapLive
            · exact hlc.2.1 x (List.mem_append_left _ hInOldSt)
          · exact hlc.2.1 x (List.mem_append_right _ ((liveRootIds_setMoved_mem m.roots id x).mp hInRt).2)
        · dsimp only [m']; rw [setRoot_length]; exact hlc.2.2
      · exact ⟨rootsConserv_setMoved hsm.1, .cons rfl hsm.2⟩
  | bufFreeRoot id =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases hlive : isLiveRoot tyRs id with
    | false => rw [hlive] at hchk; cases hchk
    | true =>
      rw [hlive] at hchk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hchk
      have hConcLive := hsm.1.2 id (isLiveRoot_eq_true_imp hlive)
      have hIdRoot : id ∈ liveRootIds m.roots := (mem_liveRootIds_iff m.roots id).mpr hConcLive
      have hHeapLive := hlc.2.1 id (List.mem_append_right _ hIdRoot)
      have hStNd : Nodup (stackBufIds m.stack) := nodup_of_append_left hlc.1
      have hDisj := nodup_append_disjoint hlc.1
      let m' : ConcMachine := { m with roots := setRoot m.roots id .moved, heap := setAlloc m.heap id .freed }
      refine ⟨m', ?_, ?_, ?_⟩
      · unfold evalAfStmt; rw [hConcLive, hHeapLive]
      · refine ⟨?_, ?_, ?_⟩
        · refine nodup_append_intro hStNd (nodup_liveRootIds _) (fun x hxs hxr => ?_)
          exact hDisj x hxs ((liveRootIds_setMoved_mem m.roots id x).mp hxr).2
        · intro x hx
          rcases List.mem_append.mp hx with hInSt | hInRt
          · have hne : x ≠ id := fun heq => by subst heq; exact hDisj x hInSt hIdRoot
            dsimp only [m']; rw [getAlloc_set_ne m.heap id x .freed hne]
            exact hlc.2.1 x (List.mem_append_left _ hInSt)
          · have ⟨hne, hold⟩ := (liveRootIds_setMoved_mem m.roots id x).mp hInRt
            dsimp only [m']; rw [getAlloc_set_ne m.heap id x .freed hne]
            exact hlc.2.1 x (List.mem_append_right _ hold)
        · dsimp only [m']; rw [setRoot_length, setAlloc_length]; exact hlc.2.2
      · exact ⟨rootsConserv_setMoved hsm.1, hsm.2⟩
  | stackBufLoad =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t1 rest1 =>
      cases t1 with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        cases rest1 with
        | nil => cases hchk
        | cons t2 rest2 =>
          cases t2 with
          | data | quote _ => cases hchk
          | linearBuf id =>
            cases hchk
            rcases stackMatches_cons_inv hsm.2 with ⟨v1, vs1, hst1, hv1, hrest1⟩
            rcases stackMatches_cons_inv hrest1 with ⟨v2, vs2, hst2, hv2, hrest2⟩
            subst hst2
            cases hv2
            rcases scalarTag_of_empty_bufs hv1 with ⟨idx, htag⟩
            have hIdMem : id ∈ allOwnedIds m := by
              unfold allOwnedIds; rw [hst1]
              have hv1' : valBufIds v1 = [] := isPureData_valBufIds hv1
              simp only [stackBufIds, hv1', valBufIds, List.nil_append, List.cons_append]
              exact List.mem_cons_self ..
            have hHeapLive := hlc.2.1 id hIdMem
            refine ⟨{ m with stack := .data (idx + id) :: .buf id :: vs2 }, ?_,
              lc_replace_empty_top hst1 (isPureData_valBufIds hv1) rfl hlc,
              ⟨hsm.1, .cons trivial (.cons rfl hrest2)⟩⟩
            simp only [evalAfStmt, hst1, htag, hHeapLive]
  | stackBufFree =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | data | quote _ => cases hchk
      | linearBuf id =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
        cases hv
        have hAllEq : allOwnedIds m = id :: (stackBufIds vs ++ liveRootIds m.roots) := by
          unfold allOwnedIds; rw [hst]; rfl
        have hndAll : Nodup (id :: (stackBufIds vs ++ liveRootIds m.roots)) := by
          rw [← hAllEq]; exact hlc.1
        cases hndAll with
        | cons hIdNotRest hndRest =>
          have hHeapLive : getAlloc m.heap id = .live := by
            apply hlc.2.1 id; rw [hAllEq]; exact List.mem_cons_self ..
          let m' : ConcMachine := { m with stack := vs, heap := setAlloc m.heap id .freed }
          refine ⟨m', ?_, ?_, ⟨hsm.1, hrest⟩⟩
          · simp only [evalAfStmt, hst, hHeapLive]; rfl
          · refine ⟨hndRest, ?_, ?_⟩
            · intro x hx
              have hne : x ≠ id := fun heq => by subst heq; exact hIdNotRest hx
              dsimp only [m']; rw [getAlloc_set_ne m.heap id x .freed hne]
              apply hlc.2.1 x; rw [hAllEq]; exact List.mem_cons_of_mem id hx
            · dsimp only [m']; rw [setAlloc_length]; exact hlc.2.2
  | stackBufPairCall =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t1 rest1 =>
      cases t1 with
      | data | quote _ => cases hchk
      | linearBuf r2 =>
        cases rest1 with
        | nil => cases hchk
        | cons t2 rest2 =>
          cases t2 with
          | data | quote _ => cases hchk
          | linearBuf r1 =>
            dsimp only at hchk
            by_cases heq : r1 = r2
            · simp only [beq_iff_eq.mpr heq, ↓reduceIte] at hchk; cases hchk
            · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hchk
              cases hchk
              rcases stackMatches_cons_inv hsm.2 with ⟨v1, vs1, hst1, hv1, hrest1⟩
              rcases stackMatches_cons_inv hrest1 with ⟨v2, vs2, hst2, hv2, hrest2⟩
              subst hst2; cases hv1; cases hv2
              have hAllEq : allOwnedIds m = r2 :: r1 :: (stackBufIds vs2 ++ liveRootIds m.roots) := by
                unfold allOwnedIds; rw [hst1]; rfl
              have hndAll : Nodup (r2 :: r1 :: (stackBufIds vs2 ++ liveRootIds m.roots)) := by
                rw [← hAllEq]; exact hlc.1
              cases hndAll with
              | cons hR2Not hnd1 =>
                cases hnd1 with
                | cons hR1Not hndRest =>
                  have hLive2 : getAlloc m.heap r2 = .live := by
                    apply hlc.2.1 r2; rw [hAllEq]; exact List.mem_cons_self ..
                  have hLive1 : getAlloc m.heap r1 = .live := by
                    apply hlc.2.1 r1; rw [hAllEq]; exact List.mem_cons_of_mem r2 (List.mem_cons_self ..)
                  let m' : ConcMachine := { m with
                    stack := .data 0 :: vs2,
                    heap := setAlloc (setAlloc m.heap r1 .freed) r2 .freed }
                  refine ⟨m', ?_, ?_, ⟨hsm.1, .cons trivial hrest2⟩⟩
                  · simp only [evalAfStmt, hst1, beq_eq_false_iff_ne.mpr heq,
                      Bool.false_eq_true, ↓reduceIte, hLive1, hLive2]; rfl
                  · refine ⟨hndRest, ?_, ?_⟩
                    · intro x hx
                      have hne2 : x ≠ r2 := fun h => by
                        subst h; exact hR2Not (List.mem_cons_of_mem r1 hx)
                      have hne1 : x ≠ r1 := fun h => by
                        subst h; exact hR1Not hx
                      dsimp only [m']
                      rw [getAlloc_set_ne _ r2 x .freed hne2, getAlloc_set_ne _ r1 x .freed hne1]
                      apply hlc.2.1 x; rw [hAllEq]
                      exact List.mem_cons_of_mem r2 (List.mem_cons_of_mem r1 hx)
                    · dsimp only [m']; rw [setAlloc_length, setAlloc_length]; exact hlc.2.2
  | dup =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ => cases hchk
      | data =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
        refine ⟨{ m with stack := v :: v :: vs }, ?_, ?_, ⟨hsm.1, .cons hv (.cons hv hrest)⟩⟩
        · unfold evalAfStmt; rw [hst]
        · have hlc' := lc_push_empty (isPureData_valBufIds hv) hlc
          rw [hst] at hlc'
          exact hlc'
      | quote q =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
        subst hv
        refine ⟨{ m with stack := .quoteVal q :: .quoteVal q :: vs }, ?_, ?_, ⟨hsm.1, .cons rfl (.cons rfl hrest)⟩⟩
        · unfold evalAfStmt; rw [hst]
        · have hlc' := lc_push_empty (v := .quoteVal q) rfl hlc
          rw [hst] at hlc'
          exact hlc'
  | over =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons top rest1 =>
      cases rest1 with
      | nil => cases hchk
      | cons t2 rest2 =>
        cases t2 with
        | linearBuf _ => cases hchk
        | data =>
          cases hchk
          rcases stackMatches_cons_inv hsm.2 with ⟨v1, vs1, hst1, hv1, hrest1⟩
          rcases stackMatches_cons_inv hrest1 with ⟨v2, vs2, hst2, hv2, hrest2⟩
          subst hst2
          refine ⟨{ m with stack := v2 :: v1 :: v2 :: vs2 }, ?_, ?_,
            ⟨hsm.1, .cons hv2 (.cons hv1 (.cons hv2 hrest2))⟩⟩
          · unfold evalAfStmt; rw [hst1]
          · have hlc' := lc_push_empty (isPureData_valBufIds hv2) hlc
            rw [hst1] at hlc'
            exact hlc'
        | quote q =>
          cases hchk
          rcases stackMatches_cons_inv hsm.2 with ⟨v1, vs1, hst1, hv1, hrest1⟩
          rcases stackMatches_cons_inv hrest1 with ⟨v2, vs2, hst2, hv2, hrest2⟩
          subst hst2; subst hv2
          refine ⟨{ m with stack := .quoteVal q :: v1 :: .quoteVal q :: vs2 }, ?_, ?_,
            ⟨hsm.1, .cons rfl (.cons hv1 (.cons rfl hrest2))⟩⟩
          · unfold evalAfStmt; rw [hst1]
          · have hlc' := lc_push_empty (v := .quoteVal q) rfl hlc
            rw [hst1] at hlc'
            exact hlc'
  | drop =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases hchk
      rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, _, hrest⟩
      refine ⟨{ m with stack := vs }, ?_, ?_, ⟨hsm.1, hrest⟩⟩
      · unfold evalAfStmt; rw [hst]
      · have hAll : allOwnedIds m = valBufIds v ++ allOwnedIds { m with stack := vs } := by
          unfold allOwnedIds; rw [hst]; simp only [stackBufIds, List.append_assoc]
        refine ⟨?_, ?_, hlc.2.2⟩
        · have hnd := hlc.1; rw [hAll] at hnd; exact nodup_of_append_right hnd
        · intro x hx; apply hlc.2.1 x; rw [hAll]; exact List.mem_append_right _ hx
  | swap =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons b rest1 =>
      cases rest1 with
      | nil => cases hchk
      | cons a rest2 =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨vb, vs1, hst1, hvb, hrest1⟩
        rcases stackMatches_cons_inv hrest1 with ⟨va, vs2, hst2, hva, hrest2⟩
        subst hst2
        refine ⟨{ m with stack := va :: vb :: vs2 }, ?_, ?_,
          ⟨hsm.1, .cons hva (.cons hvb hrest2)⟩⟩
        · unfold evalAfStmt; rw [hst1]
        · have hOld : allOwnedIds m = (valBufIds vb ++ valBufIds va) ++ (stackBufIds vs2 ++ liveRootIds m.roots) := by
            unfold allOwnedIds; rw [hst1]; simp only [stackBufIds, List.append_assoc]
          have hNew : allOwnedIds { m with stack := va :: vb :: vs2 } =
              (valBufIds va ++ valBufIds vb) ++ (stackBufIds vs2 ++ liveRootIds m.roots) := by
            unfold allOwnedIds; simp only [stackBufIds, List.append_assoc]
          refine ⟨?_, ?_, hlc.2.2⟩
          · rw [hNew]; apply nodup_swap_append; rw [← hOld]; exact hlc.1
          · intro x hx
            rw [hNew] at hx
            apply hlc.2.1 x; rw [hOld]
            rcases List.mem_append.mp hx with hAB | hR
            · rcases List.mem_append.mp hAB with hA | hB
              · exact List.mem_append_left _ (List.mem_append_right _ hA)
              · exact List.mem_append_left _ (List.mem_append_left _ hB)
            · exact List.mem_append_right _ hR
  | rot =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons c rest1 =>
      cases rest1 with
      | nil => cases hchk
      | cons b rest2 =>
        cases rest2 with
        | nil => cases hchk
        | cons a rest3 =>
          cases hchk
          rcases stackMatches_cons_inv hsm.2 with ⟨vc, vs1, hst1, hvc, hrest1⟩
          rcases stackMatches_cons_inv hrest1 with ⟨vb, vs2, hst2, hvb, hrest2⟩
          subst hst2
          rcases stackMatches_cons_inv hrest2 with ⟨va, vs3, hst3, hva, hrest3⟩
          subst hst3
          refine ⟨{ m with stack := va :: vc :: vb :: vs3 }, ?_, ?_,
            ⟨hsm.1, .cons hva (.cons hvc (.cons hvb hrest3))⟩⟩
          · unfold evalAfStmt; rw [hst1]
          · have hOld : allOwnedIds m =
                (valBufIds vc ++ (valBufIds vb ++ valBufIds va)) ++ (stackBufIds vs3 ++ liveRootIds m.roots) := by
              unfold allOwnedIds; rw [hst1]; simp only [stackBufIds, List.append_assoc]
            have hNew : allOwnedIds { m with stack := va :: vc :: vb :: vs3 } =
                (valBufIds va ++ (valBufIds vc ++ valBufIds vb)) ++ (stackBufIds vs3 ++ liveRootIds m.roots) := by
              unfold allOwnedIds; simp only [stackBufIds, List.append_assoc]
            refine ⟨?_, ?_, hlc.2.2⟩
            · rw [hNew]; apply nodup_rot_append; rw [← hOld]; exact hlc.1
            · intro x hx
              rw [hNew] at hx
              apply hlc.2.1 x; rw [hOld]
              rcases List.mem_append.mp hx with hACB | hR
              · rcases List.mem_append.mp hACB with hA | hCB
                · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hA))
                · rcases List.mem_append.mp hCB with hC | hB
                  · exact List.mem_append_left _ (List.mem_append_left _ hC)
                  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hB))
              · exact List.mem_append_right _ hR
  | dip body ihB =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons savedTy restTy =>
      dsimp only at hchk
      cases hB : checkAfStmt body tyRs restTy with
      | none => rw [hB] at hchk; cases hchk
      | some pB =>
        rcases pB with ⟨rs1, st1⟩
        rw [hB] at hchk; cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨savedV, restV, hst, hsavedM, hrestM⟩
        let m0 : ConcMachine := { m with stack := restV }
        have hAllM : allOwnedIds m = valBufIds savedV ++ allOwnedIds m0 := by
          unfold allOwnedIds; rw [hst]; simp only [stackBufIds, List.append_assoc, m0]
        have hndSplit := hlc.1
        rw [hAllM] at hndSplit
        have hndSaved : Nodup (valBufIds savedV) := nodup_of_append_left hndSplit
        have hndM0 : Nodup (allOwnedIds m0) := nodup_of_append_right hndSplit
        have hdisj0 : ∀ x, x ∈ valBufIds savedV → x ∉ allOwnedIds m0 := nodup_append_disjoint hndSplit
        have hlc0 : LinearConservation m0 := by
          refine ⟨hndM0, fun x hx => hlc.2.1 x (by rw [hAllM]; exact List.mem_append_right _ hx), hlc.2.2⟩
        rcases ihB tyRs tyRs' restTy st1 m0 hB hlc0 ⟨hsm.1, hrestM⟩ with ⟨m1, hev1, hlc1, hsm1⟩
        have ⟨hsub1, hheap1⟩ := evalAfStmt_frame body m0 m1 hev1
        let m' : ConcMachine := { m1 with stack := savedV :: m1.stack }
        have hAllM' : allOwnedIds m' = valBufIds savedV ++ allOwnedIds m1 := by
          unfold allOwnedIds; simp only [stackBufIds, List.append_assoc, m']
        refine ⟨m', ?_, ?_, ⟨hsm1.1, .cons hsavedM hsm1.2⟩⟩
        · unfold evalAfStmt; rw [hst]; dsimp only; rw [hev1]
        · refine ⟨?_, ?_, hlc1.2.2⟩
          · rw [hAllM']
            exact nodup_append_intro hndSaved hlc1.1 (fun x hxS hx1 => hdisj0 x hxS (hsub1 x hx1))
          · intro x hx
            rw [hAllM'] at hx
            rcases List.mem_append.mp hx with hxS | hx1
            · have hnot0 : x ∉ allOwnedIds m0 := hdisj0 x hxS
              have hheapEq : getAlloc m1.heap x = getAlloc m0.heap x := hheap1 x hnot0
              change getAlloc m1.heap x = .live
              rw [hheapEq]
              exact hlc.2.1 x (by rw [hAllM]; exact List.mem_append_left _ hxS)
            · exact hlc1.2.1 x hx1
  | pair =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t1 rest1 =>
      cases t1 with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        cases rest1 with
        | nil => cases hchk
        | cons t2 rest2 =>
          cases t2 with
          | linearBuf _ | quote _ => cases hchk
          | data =>
            cases hchk
            rcases stackMatches_cons_inv hsm.2 with ⟨vb, vs1, hst1, hvb, hrest1⟩
            rcases stackMatches_cons_inv hrest1 with ⟨va, vs2, hst2, hva, hrest2⟩
            subst hst2
            have hp : valBufIds (.pairVal va vb) = [] := by
              have ha' : valBufIds va = [] := isPureData_valBufIds hva
              have hb' : valBufIds vb = [] := isPureData_valBufIds hvb
              simp only [valBufIds, ha', hb', List.append_nil]
            have hlc1 := lc_pop_empty_top hst1 (isPureData_valBufIds hvb) hlc
            have hlc2 := lc_replace_empty_top (m := { m with stack := va :: vs2 }) rfl (isPureData_valBufIds hva) hp hlc1
            refine ⟨{ m with stack := .pairVal va vb :: vs2 }, ?_, hlc2,
              ⟨hsm.1, .cons ⟨hva, hvb⟩ hrest2⟩⟩
            unfold evalAfStmt; rw [hst1]
  | unpair =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
        cases v with
        | buf _ => cases hv
        | quoteVal _ => cases hv
        | data n =>
          have hlc1 := lc_push_empty (m := m) (v := .data n) rfl hlc
          rw [hst] at hlc1
          refine ⟨{ m with stack := .data n :: .data n :: vs }, ?_, hlc1,
            ⟨hsm.1, .cons trivial (.cons trivial hrest)⟩⟩
          unfold evalAfStmt; rw [hst]
        | inlVal x =>
          have hx : valBufIds x = [] := isPureData_valBufIds hv
          have hlc1 := lc_replace_empty_top hst (isPureData_valBufIds hv) hx hlc
          have hlc2 := lc_push_empty (m := { m with stack := x :: vs }) hx hlc1
          refine ⟨{ m with stack := x :: x :: vs }, ?_, hlc2,
            ⟨hsm.1, .cons hv (.cons hv hrest)⟩⟩
          unfold evalAfStmt; rw [hst]
        | inrVal x =>
          have hx : valBufIds x = [] := isPureData_valBufIds hv
          have hlc1 := lc_replace_empty_top hst (isPureData_valBufIds hv) hx hlc
          have hlc2 := lc_push_empty (m := { m with stack := x :: vs }) hx hlc1
          refine ⟨{ m with stack := x :: x :: vs }, ?_, hlc2,
            ⟨hsm.1, .cons hv (.cons hv hrest)⟩⟩
          unfold evalAfStmt; rw [hst]
        | pairVal a b =>
          have ha : valBufIds a = [] := isPureData_valBufIds hv.1
          have hb : valBufIds b = [] := isPureData_valBufIds hv.2
          have hlc1 := lc_replace_empty_top hst (isPureData_valBufIds hv) ha hlc
          have hlc2 := lc_push_empty (m := { m with stack := a :: vs }) hb hlc1
          refine ⟨{ m with stack := b :: a :: vs }, ?_, hlc2,
            ⟨hsm.1, .cons hv.2 (.cons hv.1 hrest)⟩⟩
          unfold evalAfStmt; rw [hst]
  | inl =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
        refine ⟨{ m with stack := .inlVal v :: vs }, ?_,
          lc_replace_empty_top hst (isPureData_valBufIds hv) (isPureData_valBufIds hv) hlc, ⟨hsm.1, .cons hv hrest⟩⟩
        unfold evalAfStmt; rw [hst]
  | inr =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
        refine ⟨{ m with stack := .inrVal v :: vs }, ?_,
          lc_replace_empty_top hst (isPureData_valBufIds hv) (isPureData_valBufIds hv) hlc, ⟨hsm.1, .cons hv hrest⟩⟩
        unfold evalAfStmt; rw [hst]
  | unaryArith =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        cases hchk
        rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
        rcases scalarTag_of_empty_bufs hv with ⟨n, htag⟩
        refine ⟨{ m with stack := .data (n + 1) :: vs }, ?_,
          lc_replace_empty_top hst (isPureData_valBufIds hv) rfl hlc, ⟨hsm.1, .cons trivial hrest⟩⟩
        simp only [evalAfStmt, hst, htag]
  | binaryArith =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t1 rest1 =>
      cases t1 with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        cases rest1 with
        | nil => cases hchk
        | cons t2 rest2 =>
          cases t2 with
          | linearBuf _ | quote _ => cases hchk
          | data =>
            cases hchk
            rcases stackMatches_cons_inv hsm.2 with ⟨v2, vs1, hst1, hv2, hrest1⟩
            rcases stackMatches_cons_inv hrest1 with ⟨v1, vs2, hst2, hv1, hrest2⟩
            subst hst2
            rcases scalarTag_of_empty_bufs hv1 with ⟨a, htag1⟩
            rcases scalarTag_of_empty_bufs hv2 with ⟨b, htag2⟩
            have hlc1 := lc_pop_empty_top hst1 (isPureData_valBufIds hv2) hlc
            have hlc2 := lc_replace_empty_top (m := { m with stack := v1 :: vs2 })
              (v' := .data (a * b + a + b)) rfl (isPureData_valBufIds hv1) rfl hlc1
            refine ⟨{ m with stack := .data (a * b + a + b) :: vs2 }, ?_, hlc2,
              ⟨hsm.1, .cons trivial hrest2⟩⟩
            simp only [evalAfStmt, hst1, htag1, htag2]
  | ifBranch tB eB ihT ihE =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        dsimp only at hchk
        cases hT : checkAfStmt tB tyRs rest with
        | none => rw [hT] at hchk; cases hchk
        | some pT =>
          rcases pT with ⟨tRs, tSt⟩
          rw [hT] at hchk
          cases hE : checkAfStmt eB tyRs rest with
          | none => rw [hE] at hchk; cases hchk
          | some pE =>
            rcases pE with ⟨eRs, eSt⟩
            rw [hE] at hchk
            dsimp only at hchk
            by_cases hStEq : tSt = eSt
            · simp only [beq_iff_eq.mpr hStEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hchk
              rcases hchk with ⟨rfl, rfl⟩
              have hlT := checkAfStmt_preserves_rootsLen tB tyRs rest tRs tSt hT
              have hlE := checkAfStmt_preserves_rootsLen eB tyRs rest eRs eSt hE
              have hlJoin : (joinRoots tRs eRs).length = tRs.length :=
                joinRoots_length tRs eRs (hlT.trans hlE.symm)
              rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
              rcases scalarTag_of_empty_bufs hv with ⟨c, htag⟩
              have hlcPop := lc_pop_empty_top hst (isPureData_valBufIds hv) hlc
              by_cases hc : c = 0
              · rcases ihE tyRs eRs rest eSt { m with stack := vs } hE hlcPop ⟨hsm.1, hrest⟩ with
                  ⟨m', hev', hlc', hsm'⟩
                refine ⟨m', ?_, hlc', ?_⟩
                · simp only [evalAfStmt, hst, htag, hc]; exact hev'
                · refine ⟨⟨hlJoin.trans (hlT.trans (hlE.symm.trans hsm'.1.1)),
                    fun j hj => hsm'.1.2 j (getRoot_join_live_right tRs eRs j hj)⟩,
                    hStEq.symm ▸ hsm'.2⟩
              · have hneB : (c != 0) = true := bne_iff_ne.mpr hc
                rcases ihT tyRs tRs rest tSt { m with stack := vs } hT hlcPop ⟨hsm.1, hrest⟩ with
                  ⟨m', hev', hlc', hsm'⟩
                refine ⟨m', ?_, hlc', ?_⟩
                · simp only [evalAfStmt, hst, htag, hneB, ↓reduceIte]; exact hev'
                · refine ⟨⟨hlJoin.trans hsm'.1.1,
                    fun j hj => hsm'.1.2 j (getRoot_join_live_left tRs eRs j hj)⟩,
                    hsm'.2⟩
            · simp only [beq_eq_false_iff_ne.mpr hStEq, Bool.false_eq_true, ↓reduceIte] at hchk
              cases hchk
  | caseBranch lB rB ihL ihR =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        dsimp only at hchk
        cases hL : checkAfStmt lB tyRs (.data :: rest) with
        | none => rw [hL] at hchk; cases hchk
        | some pL =>
          rcases pL with ⟨lRs, lSt⟩
          rw [hL] at hchk
          cases hR : checkAfStmt rB tyRs (.data :: rest) with
          | none => rw [hR] at hchk; cases hchk
          | some pR =>
            rcases pR with ⟨rRs, rSt⟩
            rw [hR] at hchk
            dsimp only at hchk
            by_cases hStEq : lSt = rSt
            · simp only [beq_iff_eq.mpr hStEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hchk
              rcases hchk with ⟨rfl, rfl⟩
              have hlL := checkAfStmt_preserves_rootsLen lB tyRs (.data :: rest) lRs lSt hL
              have hlR := checkAfStmt_preserves_rootsLen rB tyRs (.data :: rest) rRs rSt hR
              have hlJoin : (joinRoots lRs rRs).length = lRs.length :=
                joinRoots_length lRs rRs (hlL.trans hlR.symm)
              rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
              cases v with
              | buf _ => cases hv
              | quoteVal _ => cases hv
              | inlVal x =>
                have hx : valBufIds x = [] := isPureData_valBufIds hv
                have hlcX := lc_replace_empty_top hst (isPureData_valBufIds hv) hx hlc
                rcases ihL tyRs lRs (.data :: rest) lSt { m with stack := x :: vs } hL hlcX
                    ⟨hsm.1, .cons hv hrest⟩ with ⟨m', hev', hlc', hsm'⟩
                refine ⟨m', ?_, hlc', ⟨⟨hlJoin.trans hsm'.1.1,
                  fun j hj => hsm'.1.2 j (getRoot_join_live_left lRs rRs j hj)⟩, hsm'.2⟩⟩
                unfold evalAfStmt; rw [hst]; exact hev'
              | inrVal x =>
                have hx : valBufIds x = [] := isPureData_valBufIds hv
                have hlcX := lc_replace_empty_top hst (isPureData_valBufIds hv) hx hlc
                rcases ihR tyRs rRs (.data :: rest) rSt { m with stack := x :: vs } hR hlcX
                    ⟨hsm.1, .cons hv hrest⟩ with ⟨m', hev', hlc', hsm'⟩
                refine ⟨m', ?_, hlc', ⟨⟨hlJoin.trans (hlL.trans (hlR.symm.trans hsm'.1.1)),
                  fun j hj => hsm'.1.2 j (getRoot_join_live_right lRs rRs j hj)⟩,
                  hStEq.symm ▸ hsm'.2⟩⟩
                unfold evalAfStmt; rw [hst]; exact hev'
              | pairVal a b =>
                have ha : valBufIds a = [] := isPureData_valBufIds hv.1
                have hlcA := lc_replace_empty_top hst (isPureData_valBufIds hv) ha hlc
                rcases ihL tyRs lRs (.data :: rest) lSt { m with stack := a :: vs } hL hlcA
                    ⟨hsm.1, .cons hv.1 hrest⟩ with ⟨m', hev', hlc', hsm'⟩
                refine ⟨m', ?_, hlc', ⟨⟨hlJoin.trans hsm'.1.1,
                  fun j hj => hsm'.1.2 j (getRoot_join_live_left lRs rRs j hj)⟩, hsm'.2⟩⟩
                unfold evalAfStmt; rw [hst]; exact hev'
              | data d =>
                have hlcD : LinearConservation { m with stack := .data d :: vs } := by
                  have hmEq : { m with stack := .data d :: vs } = m := by
                    cases m; simp only at hst; subst hst; rfl
                  rw [hmEq]; exact hlc
                by_cases hd : d = 0
                · rcases ihL tyRs lRs (.data :: rest) lSt { m with stack := .data d :: vs } hL
                      hlcD ⟨hsm.1, .cons trivial hrest⟩ with ⟨m', hev', hlc', hsm'⟩
                  refine ⟨m', ?_, hlc', ⟨⟨hlJoin.trans hsm'.1.1,
                    fun j hj => hsm'.1.2 j (getRoot_join_live_left lRs rRs j hj)⟩, hsm'.2⟩⟩
                  simp only [evalAfStmt, hst, hd, beq_self_eq_true, ↓reduceIte]; exact hd ▸ hev'
                · have hne : (d == 0) = false := beq_eq_false_iff_ne.mpr hd
                  rcases ihR tyRs rRs (.data :: rest) rSt { m with stack := .data d :: vs } hR
                      hlcD ⟨hsm.1, .cons trivial hrest⟩ with ⟨m', hev', hlc', hsm'⟩
                  refine ⟨m', ?_, hlc', ⟨⟨hlJoin.trans (hlL.trans (hlR.symm.trans hsm'.1.1)),
                    fun j hj => hsm'.1.2 j (getRoot_join_live_right lRs rRs j hj)⟩,
                    hStEq.symm ▸ hsm'.2⟩⟩
                  simp only [evalAfStmt, hst, hne, Bool.false_eq_true, ↓reduceIte]; exact hev'
            · simp only [beq_eq_false_iff_ne.mpr hStEq, Bool.false_eq_true, ↓reduceIte] at hchk
              cases hchk
  | iterateLoop body ihB =>
    intro tyRs tyRs' tySt tySt' m hchk hlc hsm
    unfold checkAfStmt at hchk
    cases tySt with
    | nil => cases hchk
    | cons t rest =>
      cases t with
      | linearBuf _ | quote _ => cases hchk
      | data =>
        dsimp only at hchk
        cases hB : checkAfStmt body tyRs rest with
        | none => rw [hB] at hchk; cases hchk
        | some pB =>
          rcases pB with ⟨bRs, bSt⟩
          rw [hB] at hchk
          dsimp only at hchk
          split at hchk
          · rename_i hcond
            injection hchk with hp
            injection hp with hEqRs hEqSt
            subst hEqRs; subst hEqSt
            have h12 := Bool.and_eq_true_iff.mp hcond
            have h1 := Bool.and_eq_true_iff.mp h12.1
            have hRsEq : bRs = tyRs := beq_iff_eq.mp h1.1
            have hStEq : bSt = rest := beq_iff_eq.mp h12.2
            rw [hRsEq, hStEq] at hB
            rcases stackMatches_cons_inv hsm.2 with ⟨v, vs, hst, hv, hrest⟩
            rcases scalarTag_of_empty_bufs hv with ⟨count, htag⟩
            have hlcPop := lc_pop_empty_top hst (isPureData_valBufIds hv) hlc
            have hstep := ihB tyRs tyRs rest rest
            rcases evalIterate_preserves body tyRs rest (fun m0 h0 hs0 => hstep m0 hB h0 hs0)
                count { m with stack := vs } hlcPop ⟨hsm.1, hrest⟩ with
                ⟨m', hev', hlc', hsm'⟩
            refine ⟨m', ?_, hlc', hsm'⟩
            simp only [evalAfStmt, hst, htag]; exact hev'
          · cases hchk

/-- Clean initial machine state with `numBuffers` live buffers and `numInputs` data inputs. -/
def mkInitMachine (numBuffers : Nat) (inputs : List Nat) : ConcMachine where
  stack := inputs.map ConcVal.data
  roots := List.replicate numBuffers RootState.live
  heap  := List.replicate numBuffers AllocStatus.live

private theorem stackBufIds_map_data (xs : List Nat) :
    stackBufIds (xs.map ConcVal.data) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem stackMatches_map_data (xs : List Nat) :
    StackMatches (List.replicate xs.length TyVal.data) (xs.map ConcVal.data) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons trivial ih

private theorem getAlloc_replicate_live (n id : Nat) :
    id < n → getAlloc (List.replicate n AllocStatus.live) id = .live := by
  induction n generalizing id with
  | zero => intro h; cases h
  | succ k ih =>
    cases id with
    | zero => intro _; rfl
    | succ m => intro h; exact ih m (Nat.lt_of_succ_lt_succ h)

private theorem getRoot_live_imp_lt (rs : RootTable) (id : Nat) :
    getRoot rs id = .live → id < rs.length := by
  induction rs generalizing id with
  | nil => intro h; cases h
  | cons _ _ ih =>
    cases id with
    | zero => intro _; exact Nat.succ_pos _
    | succ m => intro h; exact Nat.succ_lt_succ (ih m h)

/-- **End-to-End Entry Corollary (`affine_check_init_linear_conservation`)**:
Starting from clean entry state (`numBuffers` live buffers, `inputs` copyable scalars),
every program accepted by `checkAfStmt` executes cleanly with ZERO double-free, ZERO UAF,
ZERO alias violations, and preserves `LinearConservation` at exit! -/
theorem affine_check_init_linear_conservation
    (numBuffers : Nat) (inputs : List Nat) (prog : AfStmt)
    (tyRs' : RootTable) (tySt' : TyStack)
    (hchk : checkAfStmt prog (List.replicate numBuffers .live)
              (List.replicate inputs.length .data) = some (tyRs', tySt')) :
    ∃ m' : ConcMachine,
      evalAfStmt prog (mkInitMachine numBuffers inputs) = .ok m' ∧
      LinearConservation m' ∧
      StateMatches tyRs' tySt' m' := by
  have hlc0 : LinearConservation (mkInitMachine numBuffers inputs) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold allOwnedIds mkInitMachine
      rw [stackBufIds_map_data, List.nil_append]
      exact nodup_liveRootIds _
    · intro id hid
      unfold allOwnedIds mkInitMachine at hid
      rw [stackBufIds_map_data, List.nil_append, mem_liveRootIds_iff] at hid
      have hlt : id < (List.replicate numBuffers RootState.live).length :=
        getRoot_live_imp_lt _ id hid
      rw [List.length_replicate] at hlt
      exact getAlloc_replicate_live numBuffers id hlt
    · simp only [mkInitMachine, List.length_replicate]
  have hsm0 : StateMatches (List.replicate numBuffers .live)
      (List.replicate inputs.length .data) (mkInitMachine numBuffers inputs) :=
    ⟨⟨rfl, fun _ h => h⟩, stackMatches_map_data inputs⟩
  exact affine_check_preserves_linear_conservation prog
    (List.replicate numBuffers .live) tyRs' (List.replicate inputs.length .data) tySt'
    (mkInitMachine numBuffers inputs) hchk hlc0 hsm0

/-! ============================================================================
    SECTION 6: Constructive Refutations of All 3 Pre-Fix Bypasses
    ============================================================================ -/

/-- Buggy pre-fix `if` checker (model of Bypass 1): keeps `thenStack` and silently DISCARDS
`elseStack` without checking `tSt == eSt`! -/
def checkAfStmtBuggyIfDiscard (s : AfStmt) (rs : RootTable) (st : TyStack) :
    Option (RootTable × TyStack) :=
  match s with
  | .seq s1 s2 =>
    match checkAfStmtBuggyIfDiscard s1 rs st with
    | none => none
    | some (rs1, st1) => checkAfStmtBuggyIfDiscard s2 rs1 st1
  | .ifBranch thenBody elseBody =>
    match st with
    | .data :: rest =>
      match checkAfStmtBuggyIfDiscard thenBody rs rest, checkAfStmtBuggyIfDiscard elseBody rs rest with
      | some (tRs, tSt), some (eRs, _) =>
        some (joinRoots tRs eRs, tSt)
      | _, _ => none
    | _ => none
  | other => checkAfStmt other rs st

/-- Bypass 1 program: `0 [ 0 ] [ buf0.handle ] if dup` (then double-free!).
- When `cond = 0`, `else` executes `buf0.handle` leaving `[.buf 0]` on the runtime stack,
- Buggy `if` keeps `then`'s `[.data]` stack type, so `dup` is ACCEPTED and duplicates `.buf 0`! -/
def bypass1DupProg : AfStmt :=
  .seq (.pushData 0)
    (.seq (.ifBranch (.pushData 0) (.bufHandle 0))
          .dup)

def bypass1DoubleFreeProg : AfStmt :=
  .seq bypass1DupProg (.seq .stackBufFree .stackBufFree)

/-- **Constructive Refutation 1 (`neg_branch_discard_duplicates_handle`)**:
Proves:
1. Old buggy `if` (discarding `elseStack`) ACCEPTS `bypass1DupProg`,
2. Runtime execution of `bypass1DupProg` produces stack `[.buf 0, .buf 0]`, VIOLATING
   `LinearConservation` (duplicate live handle `0`!), and following with two `stackBufFree`s
   triggers `.fault (.doubleFree 0)`,
3. Hardened `checkAfStmt` REJECTS BOTH `bypass1DupProg` and `bypass1DoubleFreeProg` (`= none`)! -/
theorem neg_branch_discard_duplicates_handle :
    (checkAfStmtBuggyIfDiscard bypass1DupProg [.live] []).isSome = true ∧
    (∃ mDup,
      evalAfStmt bypass1DupProg (mkInitMachine 1 []) = .ok mDup ∧
      mDup.stack = [.buf 0, .buf 0] ∧
      ¬ LinearConservation mDup) ∧
    evalAfStmt bypass1DoubleFreeProg (mkInitMachine 1 []) = .fault (.doubleFree 0) ∧
    checkAfStmt bypass1DupProg [.live] [] = none ∧
    checkAfStmt bypass1DoubleFreeProg [.live] [] = none := by
  refine ⟨by decide, ?_, rfl, by decide, by decide⟩
  refine ⟨{ stack := [.buf 0, .buf 0], roots := [.moved], heap := [.live] }, rfl, rfl, ?_⟩
  intro hlc
  have hnd : Nodup [0, 0] := hlc.1
  cases hnd with
  | cons hnot _ => exact hnot (List.mem_cons_self ..)

/-- Buggy pre-fix `iterate` checker (model of Bypass 2): checks only that `bodyRs == rs`
(no root moved), completely IGNORING stack-resident `LinearBuf` positions! -/
def checkAfStmtBuggyIterate (s : AfStmt) (rs : RootTable) (st : TyStack) :
    Option (RootTable × TyStack) :=
  match s with
  | .seq s1 s2 =>
    match checkAfStmtBuggyIterate s1 rs st with
    | none => none
    | some (rs1, st1) => checkAfStmtBuggyIterate s2 rs1 st1
  | .iterateLoop body =>
    match st with
    | .data :: rest =>
      match checkAfStmtBuggyIterate body rs rest with
      | none => none
      | some (bodyRs, bodySt) =>
        if bodyRs == rs then some (rs, bodySt) else none
    | _ => none
  | other => checkAfStmt other rs st

/-- Bypass 2 program matching `affine_check.rs` test `"buf0.handle 4 [ buf.free ] iterate"`:
moves `buf0` onto the operand stack, then runs `stackBufFree` inside a 4-trip `iterate` loop! -/
def bypass2IterStackFreeProg : AfStmt :=
  .seq (.bufHandle 0)
    (.seq (.pushData 4)
          (.iterateLoop .stackBufFree))

/-- Lowered SSA loop-body backedge model: executes `body` with the same loop-invariant
handle register `initStack` on every iteration while threading the real heap `m.heap`. -/
def evalIterateLoopInvariantRegs (body : AfStmt) (initStack : List ConcVal) :
    Nat → ConcMachine → ExecResult
  | 0, m => .ok m
  | rem + 1, m =>
    match evalAfStmt body { m with stack := initStack } with
    | .fault f => .fault f
    | .ok m' => evalIterateLoopInvariantRegs body initStack rem m'

/-- **Constructive Refutation 2 (`neg_iterate_stack_double_free`)**:
Proves:
1. Old buggy `iterate` (ignoring stack `LinearBuf` positions) ACCEPTS `bypass2IterStackFreeProg`,
2. Concrete stack execution FAULTS on iteration 2 (`≠ .ok`), AND under lowered loop-invariant
   register backedge execution, iteration 2 literally hits `.fault (.doubleFree 0)`,
3. Hardened `checkAfStmt` REJECTS `bypass2IterStackFreeProg` (`= none`)! -/
theorem neg_iterate_stack_double_free :
    (checkAfStmtBuggyIterate bypass2IterStackFreeProg [.live] []).isSome = true ∧
    evalAfStmt bypass2IterStackFreeProg (mkInitMachine 1 []) = .fault .stackUnderflow ∧
    evalIterateLoopInvariantRegs .stackBufFree [.buf 0] 4
      { stack := [.buf 0], roots := [.moved], heap := [.live] } = .fault (.doubleFree 0) ∧
    checkAfStmt bypass2IterStackFreeProg [.live] [] = none := by
  exact ⟨by decide, rfl, rfl, by decide⟩

/-- Buggy pre-fix `inl` checker (model of Bypass 3): wraps ANY stack top (including
`TyVal.linearBuf id`) into copyable `TyVal.data`! -/
def checkAfStmtBuggyInl (s : AfStmt) (rs : RootTable) (st : TyStack) :
    Option (RootTable × TyStack) :=
  match s with
  | .seq s1 s2 =>
    match checkAfStmtBuggyInl s1 rs st with
    | none => none
    | some (rs1, st1) => checkAfStmtBuggyInl s2 rs1 st1
  | .inl =>
    match st with
    | _ :: rest => some (rs, .data :: rest)
    | [] => none
  | other => checkAfStmt other rs st

/-- Bypass 3 program: `buf0.handle inl dup` launders move-only `LinearBuf(0)` through `inl`
into `Data`, allowing `dup` to duplicate buffer `0`! -/
def bypass3InlLaunderProg : AfStmt :=
  .seq (.bufHandle 0) (.seq .inl .dup)

/-- **Constructive Refutation 3 (`neg_inl_laundering_duplicates_handle`)**:
Proves:
1. Old buggy `inl` (not banning `LinearBuf`) ACCEPTS `bypass3InlLaunderProg`,
2. Concrete execution produces `[.inlVal (.buf 0), .inlVal (.buf 0)]` containing TWO live
   references to buffer `0`, VIOLATING `LinearConservation`,
3. Hardened `checkAfStmt` REJECTS `bypass3InlLaunderProg` (`= none`)! -/
theorem neg_inl_laundering_duplicates_handle :
    (checkAfStmtBuggyInl bypass3InlLaunderProg [.live] []).isSome = true ∧
    (∃ mBad,
      evalAfStmt bypass3InlLaunderProg (mkInitMachine 1 []) = .ok mBad ∧
      mBad.stack = [.inlVal (.buf 0), .inlVal (.buf 0)] ∧
      ¬ LinearConservation mBad) ∧
    checkAfStmt bypass3InlLaunderProg [.live] [] = none := by
  refine ⟨by decide, ?_, by decide⟩
  refine ⟨{ stack := [.inlVal (.buf 0), .inlVal (.buf 0)], roots := [.moved], heap := [.live] },
    rfl, rfl, ?_⟩
  intro hlc
  have hnd : Nodup [0, 0] := hlc.1
  cases hnd with
  | cons hnot _ => exact hnot (List.mem_cons_self ..)

/-! ============================================================================
    SECTION 7: Stack-Popped `Quote` + `dip` Combinator & Witnesses (`[R2-P2-10]`)
    ============================================================================ -/

/-- Exact stack-popped `dip` rule matching `affine_check.rs` (L341-348):
pops `TyVal.quote q` then `saved` from the stack, checks `q` against `rest`,
and restores `saved` on top. -/
def checkDipQuote (rs : RootTable) (st : TyStack) : Option (RootTable × TyStack) :=
  match st with
  | .quote q :: saved :: rest =>
    match checkAfStmt q rs rest with
    | none => none
    | some (rs1, st1) => some (rs1, saved :: st1)
  | _ => none

/-- Concrete stack-popped `dip` execution matching `checkDipQuote`. -/
def evalDipQuote (m : ConcMachine) : ExecResult :=
  match m.stack with
  | .quoteVal q :: saved :: rest =>
    match evalAfStmt q { m with stack := rest } with
    | .fault f => .fault f
    | .ok m1 => .ok { m1 with stack := saved :: m1.stack }
  | [] | [_] => .fault .stackUnderflow
  | _ => .fault .typeError

/-- **Stack-Popped `Quote`/`dip` Conservation Theorem (`dipQuote_preserves_linear_conservation`)**:
Popping a first-class `Quote` and arbitrary `saved` value (including a move-only `LinearBuf`!)
from the stack and executing `dip` preserves `LinearConservation` and `StateMatches`! -/
theorem dipQuote_preserves_linear_conservation
    (tyRs tyRs' : RootTable) (tySt tySt' : TyStack) (m : ConcMachine)
    (hchk : checkDipQuote tyRs tySt = some (tyRs', tySt'))
    (hlc : LinearConservation m)
    (hsm : StateMatches tyRs tySt m) :
    ∃ m' : ConcMachine,
      evalDipQuote m = .ok m' ∧
      LinearConservation m' ∧
      StateMatches tyRs' tySt' m' := by
  unfold checkDipQuote at hchk
  cases tySt with
  | nil => cases hchk
  | cons tq rest1 =>
    cases tq with
    | data | linearBuf _ => cases hchk
    | quote q =>
      cases rest1 with
      | nil => cases hchk
      | cons savedTy restTy =>
        dsimp only at hchk
        cases hB : checkAfStmt q tyRs restTy with
        | none => rw [hB] at hchk; cases hchk
        | some pB =>
          rcases pB with ⟨rs1, st1⟩
          rw [hB] at hchk; cases hchk
          rcases stackMatches_cons_inv hsm.2 with ⟨vq, vs1, hst1, hvq, hrest1⟩
          subst hvq
          rcases stackMatches_cons_inv hrest1 with ⟨savedV, restV, hst2, hsavedM, hrestM⟩
          subst hst2
          have hlcPopQ := lc_pop_empty_top hst1 (v := .quoteVal q) rfl hlc
          have hDipChk : checkAfStmt (.dip q) tyRs (savedTy :: restTy) = some (tyRs', savedTy :: st1) := by
            simp only [checkAfStmt, hB]
          have ⟨m', hev, hlc', hsm'⟩ :=
            affine_check_preserves_linear_conservation (.dip q) tyRs tyRs' (savedTy :: restTy) (savedTy :: st1)
              { m with stack := savedV :: restV } hDipChk hlcPopQ ⟨hsm.1, .cons hsavedM hrestM⟩
          refine ⟨m', ?_, hlc', hsm'⟩
          unfold evalDipQuote; rw [hst1]
          simpa [evalAfStmt] using hev

/-- **Positive Witness (`pos_dip_preserves_linear_buf`, `[R2-P2-10]`)**:
Moving `buf0.handle` onto the stack, executing `dip [pushData 42]` while `LinearBuf 0` is
saved above the stack, then loading and freeing `buf0` passes `checkAfStmt` and preserves
`LinearConservation` with zero faults! -/
theorem pos_dip_preserves_linear_buf :
    let prog : AfStmt :=
      .seq (.bufHandle 0)
        (.seq (.dip (.pushData 42))
          (.seq .swap
            (.seq .stackBufLoad
              (.seq .drop .stackBufFree))))
    checkAfStmt prog [.live] [] = some ([.moved], []) ∧
    ∃ m' : ConcMachine,
      evalAfStmt prog (mkInitMachine 1 []) = .ok m' ∧
      LinearConservation m' ∧
      StateMatches [.moved] [] m' := by
  refine ⟨by decide, ?_⟩
  exact affine_check_init_linear_conservation 1 []
    (.seq (.bufHandle 0) (.seq (.dip (.pushData 42)) (.seq .swap (.seq .stackBufLoad (.seq .drop .stackBufFree)))))
    [.moved] [] (by decide)

/-- **Positive Witness (`pos_quote_dup_and_dip_sound`, `[R2-P2-10]`)**:
First-class `Quote` values can be duplicated via `dup` and executed via `dipQuote` over a
live `LinearBuf 0` without violating linear conservation! -/
theorem pos_quote_dup_and_dip_sound :
    let q : AfStmt := .pushData 7
    let prep : AfStmt := .seq (.bufHandle 0) (.seq (.pushQuote q) .dup)
    checkAfStmt prep [.live] [] = some ([.moved], [.quote q, .quote q, .linearBuf 0]) ∧
    checkDipQuote [.moved] [.quote q, .linearBuf 0] = some ([.moved], [.linearBuf 0, .data]) ∧
    ∃ m1 m2 : ConcMachine,
      evalAfStmt (.seq (.bufHandle 0) (.pushQuote q)) (mkInitMachine 1 []) = .ok m1 ∧
      evalDipQuote m1 = .ok m2 ∧
      LinearConservation m2 ∧
      StateMatches [.moved] [.linearBuf 0, .data] m2 := by
  refine ⟨by decide, by decide, ?_⟩
  have ⟨m1, hev1, hlc1, hsm1⟩ :=
    affine_check_init_linear_conservation 1 [] (.seq (.bufHandle 0) (.pushQuote (.pushData 7)))
      [.moved] [.quote (.pushData 7), .linearBuf 0] (by decide)
  have ⟨m2, hev2, hlc2, hsm2⟩ :=
    dipQuote_preserves_linear_conservation [.moved] [.moved]
      [.quote (.pushData 7), .linearBuf 0] [.linearBuf 0, .data] m1 (by decide) hlc1 hsm1
  exact ⟨m1, m2, hev1, hev2, hlc2, hsm2⟩

/-- **Negative Control 4 (`neg_dip_cannot_free_dipped_root`, `[R2-P2-10]`)**:
While `LinearBuf 0` is saved by `dip`, root `0` is `.moved` so `dip [bufFreeRoot 0]` is
REJECTED by `checkAfStmt` (`= none`)! -/
theorem neg_dip_cannot_free_dipped_root :
    checkAfStmt (.seq (.bufHandle 0) (.dip (.bufFreeRoot 0))) [.live] [] = none := rfl

/-- **Negative Control 5 (`neg_iterate_quote_stack_mismatch_rejected`, `[R2-P2-10]`)**:
Matching `affine_check.rs`'s exact `body_stack == stack` rule for `iterate`: a loop body
that pushes a `Quote` (leaving `linearBufPositions` unchanged but changing the stack!) is
REJECTED by `checkAfStmt` (`= none`)! -/
theorem neg_iterate_quote_stack_mismatch_rejected :
    checkAfStmt (.iterateLoop (.pushQuote .nop)) [.live] [.data] = none := rfl

end NobleAffineConservationSem
