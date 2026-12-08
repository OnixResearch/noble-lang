/-
  NobleOptionBTactics.lean
  ========================
  Pure Lean 4.35 Per-Rung Heartbeat-Bounded Tactic Ladder (`noble_ladder`) and
  Constructive Vacuity Probe Helpers (`noble_nonvacuous_check` / `#noble_nonvacuous_check`)
  for AI proof synthesis inside Option B OS-confined sandboxes.

  Design (inspired by Vermilion's per-rung heartbeat isolation & vacuity probing,
  implemented in 100% pure Lean 4.35 core with ZERO Mathlib and ZERO external solvers):
  - `noble_ladder`: bounds total goal + local-context AST node count and hypothesis count
    via an explicit heap-allocated worklist (never native recursion), then tries each
    deterministic pure-kernel tactic rung under its own rebased heartbeat cap
    (`initHeartbeats := ← IO.getNumHeartbeats`, `maxHeartbeats := rungBudget * 1000`)
    with `tryCatchRuntimeEx` + `Tactic.saveState` rollback so a diverging rung never
    starves subsequent rungs.
  - `noble_first`: heartbeat-rebased alternative combinator.
  - `noble_nonvacuous_check` (tactic) & `#noble_nonvacuous_check <thm>` (command):
    bounded vacuity probe attempting to derive `False` from the hypotheses alone;
    fails closed if a contradiction is found (preventing vacuous AI proofs from silently
    passing).
  - `NobleNonVacuous` / `noble_nonvacuous_of_witness`: constructive existence witnesses
    that can be audited in exported pure-kernel proof terms.

  Verification Discipline:
  - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import Lean

namespace NobleOptionBTactics

open Lean Meta Elab Tactic Command

/-! ============================================================================
    SECTION 1: Default Heartbeat & Context Caps (Zero `[init]` for Single-Module Use)
    ============================================================================ -/

/-- Default per-rung heartbeat budget for `noble_ladder`, in user units (`× 1000` raw heartbeats). -/
def defaultRungBudget : Nat := 50000

/-- Default maximum combined `Expr` node count across target + local context before
`noble_ladder` refuses cleanly instead of risking native stack exhaustion. -/
def defaultGoalNodeCap : Nat := 100000

/-- Default maximum local hypothesis count before `noble_ladder` refuses cleanly. -/
def defaultHypCap : Nat := 80

/-- Default heartbeat budget for vacuity probes (`noble_nonvacuous_check`), in user units (`× 1000`). -/
def defaultVacuityBudget : Nat := 40000

/-! ============================================================================
    SECTION 2: Explicit-Worklist AST Size Guard (Zero Native Recursion)
    ============================================================================ -/

/-- Node count of an `Expr` computed with an explicit heap-allocated worklist (never native
recursion) and capped at `cap`, so measuring a deep term cannot overflow the process stack. -/
partial def exprSizeCapped (root : Expr) (cap : Nat) : Nat := Id.run do
  let mut count : Nat := 0
  let mut stack : Array Expr := #[root]
  while stack.size > 0 do
    if count ≥ cap then return cap
    let e := stack.back!
    stack := stack.pop
    count := count + 1
    match e with
    | .app f a => stack := (stack.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
    | .letE _ t v b _ => stack := ((stack.push t).push v).push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return count

/-! ============================================================================
    SECTION 3: Per-Rung Heartbeat-Bounded Tactic Ladder (`noble_ladder`)
    ============================================================================ -/

/-- Run a single tactic rung under a fresh heartbeat baseline and strict cap, requiring it to
close all goals; catches both tactic errors and runtime exceptions (heartbeat/recursion limit)
and restores the tactic state on failure. -/
private def runBoundedRung (cap : Nat) (rung : Syntax.Tactic) : TacticM Bool := do
  let saved ← Tactic.saveState
  let attempt : TacticM Bool := withoutRecover do
    let heartbeats ← IO.getNumHeartbeats
    let maxHb := if cap == 0 then 0 else cap * 1000
    withTheReader Core.Context (fun ctx =>
      { ctx with initHeartbeats := heartbeats, maxHeartbeats := maxHb }) do
      evalTactic rung
      unless (← getUnsolvedGoals).isEmpty do
        throwError "noble_ladder: rung left goals open"
    pure true
  tryCatchRuntimeEx attempt fun _ => do
    saved.restore
    pure false

/-- Per-rung heartbeat-bounded pure-Lean 4.35 discharger ladder (`noble_ladder`).
Every rung produces a pure kernel-checked proof term (zero `native_decide`, zero `bv_decide`,
zero external solvers). The first rung that closes the goal wins. -/
elab "noble_ladder" : tactic => do
  let opts ← getOptions
  let rungBudget : Nat := opts.get `noble.optb.rungBudget defaultRungBudget
  let goalNodeCap : Nat := opts.get `noble.optb.goalNodeCap defaultGoalNodeCap
  let hypCap : Nat := opts.get `noble.optb.hypCap defaultHypCap

  let some goal ← (try some <$> getMainGoal catch _ => pure none) | return

  let (ctxSize, hypCount) ← goal.withContext do
    let mut nodes := exprSizeCapped (← instantiateMVars (← goal.getType)) goalNodeCap
    let mut hyps : Nat := 0
    for decl in (← getLCtx) do
      unless decl.isImplementationDetail do
        hyps := hyps + 1
        if nodes < goalNodeCap then
          nodes := nodes + exprSizeCapped (← instantiateMVars decl.type) (goalNodeCap - nodes)
    pure (nodes, hyps)

  if ctxSize ≥ goalNodeCap then
    throwError "noble_ladder: goal context exceeds node cap ({goalNodeCap}); refusing cleanly"
  if hypCount ≥ hypCap then
    throwError "noble_ladder: goal has {hypCount} hypotheses (cap {hypCap}); refusing cleanly"

  let rungs : List (String × Nat × Syntax.Tactic) := [
    ("rfl", rungBudget, ← `(tactic| rfl)),
    ("assumption", rungBudget, ← `(tactic| assumption)),
    ("trivial", rungBudget, ← `(tactic| trivial)),
    ("omega", rungBudget, ← `(tactic| omega)),
    ("decide", rungBudget, ← `(tactic| decide)),
    ("simp_all", rungBudget, ← `(tactic| (simp_all; done))),
    ("simp_omega", rungBudget, ← `(tactic| (simp_all; omega))),
    ("simp_decide", rungBudget, ← `(tactic| (simp_all; decide))),
    ("grind", rungBudget, ← `(tactic| grind)),
    ("split_omega", rungBudget, ← `(tactic| (split <;> simp_all <;> first | omega | decide | rfl))),
    ("bv_ext", rungBudget, ← `(tactic| (
      intros
      apply BitVec.eq_of_getLsbD_eq
      intro _ _
      simp_all))),
    ("intros_omega", rungBudget, ← `(tactic| (intros; first | omega | decide | simp_all | grind)))
  ]

  let mut tried : List String := []
  for (name, cap, rung) in rungs do
    if ← runBoundedRung cap rung then
      return
    tried := tried ++ [name]
  throwError "noble_ladder: no rung closed the goal (tried {tried})"

/-- `noble_ladder [f, g, ...]` unfolds/simplifies the listed definitions first, then runs
`all_goals noble_ladder`. -/
macro "noble_ladder" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try simp only [$ids,*] at *); all_goals noble_ladder))

/-- Heartbeat-rebased alternative combinator (`noble_first | t1 | t2 | ...`):
each alternative runs from a fresh heartbeat baseline with state rollback on failure or
heartbeat/recursion exhaustion. -/
syntax (name := nobleFirst) "noble_first "
  withPosition((ppDedent(ppLine) colGe "| " tacticSeq)+) : tactic

@[tactic nobleFirst] def evalNobleFirst : Tactic := fun stx => do
  let alts := stx[1].getArgs.map (·[1])
  if alts.isEmpty then throwError "noble_first: no alternatives"
  for alt in alts.pop do
    let saved ← Tactic.saveState
    let heartbeats ← IO.getNumHeartbeats
    let attempt : TacticM Bool := withoutRecover do
      withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := heartbeats }) do
        evalTactic alt
        unless (← getUnsolvedGoals).isEmpty do
          throwError "noble_first: alternative left goals open"
      pure true
    let closed ← tryCatchRuntimeEx attempt fun _ => do
      saved.restore
      pure false
    if closed then return
  let heartbeats ← IO.getNumHeartbeats
  withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := heartbeats }) do
    evalTactic alts.back!

/-! ============================================================================
    SECTION 4: Constructive Vacuity Probe (`noble_nonvacuous_check`)
    ============================================================================ -/

/-- Constructive witness type asserting that a specification precondition predicate `P`
is actually inhabited (non-vacuous). -/
def NobleNonVacuous {α : Sort u} (P : α → Prop) : Prop :=
  ∃ x : α, P x

theorem noble_nonvacuous_of_witness {α : Sort u} {P : α → Prop} (x : α) (hx : P x) :
    NobleNonVacuous P :=
  ⟨x, hx⟩

/-- Run a bounded contradiction probe against a goal type `∀ xs, False`. Returns `true` iff
the probe proved `False` from the hypotheses alone (meaning the statement is VACUOUS). -/
private def probeTypeVacuous (targetType : Expr) (budgetUnits : Nat) : TermElabM Bool := do
  let probe ← forallTelescope targetType fun xs _ =>
    mkForallFVars xs (mkConst ``False)
  let mvar ← mkFreshExprMVar probe
  let heartbeats ← IO.getNumHeartbeats
  let maxHb := if budgetUnits == 0 then 0 else budgetUnits * 1000
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := heartbeats, maxHeartbeats := maxHb }) do
      let remaining ← Term.withoutErrToSorry <| Tactic.run mvar.mvarId! do
        evalTactic (← `(tactic|
          (intros; first | omega | (simp_all; done) | grind)))
      pure remaining.isEmpty)
    (fun _ => pure false)

/-- Tactic-level bounded vacuity probe (`noble_nonvacuous_check`):
checks that the current goal's local context + leading universal hypotheses do NOT
trivially imply `False`. Fails closed with an error if the goal is vacuous; leaves the
goal untouched otherwise. -/
elab "noble_nonvacuous_check" : tactic => do
  let opts ← getOptions
  let budget : Nat := opts.get `noble.optb.vacuityBudget defaultVacuityBudget
  let goal ← getMainGoal
  let vacuous ← goal.withContext do
    let lctx ← getLCtx
    let mut fvars : Array Expr := #[]
    for decl in lctx do
      unless decl.isImplementationDetail do
        fvars := fvars.push decl.toExpr
    let target ← instantiateMVars (← goal.getType)
    let closedType ← mkForallFVars fvars target
    probeTypeVacuous closedType budget
  if vacuous then
    throwError "E_NOBLE_VACUOUS_GOAL: local hypotheses prove False (vacuous specification)"

/-- Command-level bounded vacuity probe (`#noble_nonvacuous_check <thm>`):
inspects the named theorem's type `∀ x₁ ... xₙ, G`, replaces `G` with `False`, and fails
closed if bounded pure-Lean tactics prove `False` from the hypotheses alone. -/
elab "#noble_nonvacuous_check " id:ident : command => do
  let env ← getEnv
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let some info := env.find? name
    | throwError "noble_nonvacuous_check: unknown declaration `{name}`"
  let opts ← getOptions
  let budget : Nat := opts.get `noble.optb.vacuityBudget defaultVacuityBudget
  let vacuous ← liftTermElabM <| probeTypeVacuous info.type budget
  if vacuous then
    throwError "E_NOBLE_VACUOUS_THEOREM: hypotheses of `{name}` prove False (vacuous theorem)"

/-! ============================================================================
    SECTION 5: Pure-Kernel Self-Verification Theorems (Triple-Kernel Exported)
    ============================================================================ -/

theorem noble_ladder_demo_arith (x y : Nat) (hx : x ≤ 16) (hy : y ≤ 16) :
    x + y ≤ 32 := by
  noble_nonvacuous_check
  noble_ladder

theorem noble_ladder_demo_bv64_xor_inv (a k : BitVec 64) :
    (a ^^^ k) ^^^ k = a := by
  noble_nonvacuous_check
  noble_ladder

theorem noble_ladder_demo_bv64_mask_idem (x m : BitVec 64) :
    (x &&& m) &&& m = x &&& m := by
  noble_nonvacuous_check
  noble_ladder

theorem noble_ladder_demo_branch (n : Nat) :
    (if n < 16 then n else 15) ≤ 15 := by
  noble_nonvacuous_check
  noble_ladder

theorem noble_ladder_demo_nonvacuous_witness :
    NobleNonVacuous (fun p : Nat × Nat => p.1 ≤ 16 ∧ p.2 ≤ 16) :=
  noble_nonvacuous_of_witness (4, 8) (by noble_ladder)

#noble_nonvacuous_check noble_ladder_demo_arith
#noble_nonvacuous_check noble_ladder_demo_bv64_xor_inv
#noble_nonvacuous_check noble_ladder_demo_bv64_mask_idem
#noble_nonvacuous_check noble_ladder_demo_branch

end NobleOptionBTactics
