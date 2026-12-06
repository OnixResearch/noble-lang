/-!
# Relational Equivalence Between Specialized & Generic Firewall SSA (`NobleSpecializerRelSem`)

Astra 6.2 Phase 2C Track B — Structural Anti-Regression Blueprint:
Formal relational equivalence theorem between the unspecialized table-driven firewall
evaluator (`generic_firewall_exec`) and the loop-free, constant-folded, wildcard-eliminated
specialized firewall evaluator (`spec_firewall_exec`) under an explicit `SpecializationGuard`,
matching `tools/noble-specialize/specialize.mjs`.

## Scope & Residual Boundary
- **Proved universally here (Pure Lean 4.35, `0 sorryAx`, `nanoda_bin` 8 MiB, `leanchecker-paranoid --fresh`):**
  1. For ALL policies satisfying `SpecializationGuard` and ALL packets `pkt`, the specialized
     decision tree produced by `specializePolicy` evaluates to the exact same `FirewallAction`
     as the generic table-driven rule evaluator (`specializer_relational_equiv`).
  2. Drop-invariant preservation / zero false-allow regressions (`specializer_preserves_drop_invariants`).
  3. Atomic hot-swap soundness from Policy v1 to Policy v2 (`policy_hotswap_v1_to_v2_sound`).
  4. Constructive non-vacuous witnesses that Policy v1 and Policy v2 satisfy `SpecializationGuard`
     (`policy_v1_satisfies_guard`, `policy_v2_satisfies_guard`).
  5. Explicit fail-closed counterexample showing that violating `SpecializationGuard`
     (rule count > `MAX_RULES = 8`) causes `evalSpecializedFirewall` to diverge from
     `evalGenericFirewall` (`neg_unguarded_policy_diverges`).
- **Separately proved per-artifact by `noble-pcc verify-store-world-pcc --independent-kernel`:**
  Per-artifact x86-64 machine-code byte refinement of `spec_firewall_exec` and
  `generic_firewall_exec` against their respective `.nssa` StoreWorld IRs.
-/

namespace NobleSpecializerRelSem

/-- Maximum number of firewall rules supported by the unrolled specializer (`tools/noble-specialize/specialize.mjs`). -/
def MAX_RULES : Nat := 8

/-- Firewall verdict actions matching `ACTION` in `tools/noble-specialize/specialize.mjs`. -/
inductive FirewallAction where
  | allow
  | drop
  | rateLimit
  deriving DecidableEq, Repr

/-- Exact StoreWorld System V AMD64 ABI return code for each `FirewallAction`. -/
def FirewallAction.toAbiInt : FirewallAction → Int
  | .allow => 1
  | .drop => -30
  | .rateLimit => -42

/-- Protocol constants matching `PROTO` in `tools/noble-specialize/specialize.mjs`. -/
def PROTO_ANY : Nat := 0
def PROTO_ICMP : Nat := 1
def PROTO_TCP : Nat := 6
def PROTO_UDP : Nat := 17

/-- Abstract packet 3-tuple read from `%pkt[0..24)` (`proto`, `dst_port`, `src_ip`). -/
structure PacketTuple where
  proto : Nat
  dstPort : Nat
  srcIp : Nat
  deriving DecidableEq, Repr

/-- Declarative firewall rule matching `POLICY_V1`/`POLICY_V2` entries in `specialize.mjs`. -/
structure FirewallRule where
  id : Nat
  proto : Nat
  dstPort : Nat
  srcPrefix : Nat
  srcMask : Nat
  action : FirewallAction
  deriving DecidableEq, Repr

/-- Declarative firewall policy matching `specialize.mjs`. -/
structure FirewallPolicy where
  version : Nat
  defaultAction : FirewallAction
  rules : List FirewallRule
  deriving DecidableEq, Repr

-- ============================================================================
-- Generic Table-Driven Firewall Evaluator (models `generic_firewall_exec`)
-- ============================================================================

/-- Generic per-rule predicate matching `generic_firewall_exec` in `specialize.mjs`. -/
def ruleMatchesGeneric (r : FirewallRule) (pkt : PacketTuple) : Bool :=
  (decide (r.proto = 0) || decide (pkt.proto = r.proto)) &&
  (decide (r.dstPort = 0) || decide (pkt.dstPort = r.dstPort)) &&
  decide ((pkt.srcIp &&& r.srcMask) = (r.srcPrefix &&& r.srcMask))

/-- Generic first-match-wins loop over the rule table. -/
def evalGenericRules (defaultAct : FirewallAction) (pkt : PacketTuple) :
    List FirewallRule → FirewallAction
  | [] => defaultAct
  | r :: rest =>
    if ruleMatchesGeneric r pkt then r.action
    else evalGenericRules defaultAct pkt rest

/-- Top-level generic table-driven firewall evaluator. -/
def evalGenericFirewall (policy : FirewallPolicy) (pkt : PacketTuple) : FirewallAction :=
  evalGenericRules policy.defaultAction pkt policy.rules

-- ============================================================================
-- Specialized Loop-Free Decision-Tree Evaluator (models `spec_firewall_exec`)
-- ============================================================================

/-- Non-wildcard immediate comparison emitted by `specializePolicyToNssa`. -/
inductive SpecCond where
  | eqProto (p : Nat)
  | eqDstPort (pt : Nat)
  | eqSrcSubnet (mask : Nat) (prefixMasked : Nat)
  deriving DecidableEq, Repr

/-- Loop-free short-circuit decision tree emitted by `specializePolicyToNssa`. -/
inductive SpecDecisionTree where
  | leaf (act : FirewallAction)
  | branch (conds : List SpecCond) (onMatch : FirewallAction) (onMiss : SpecDecisionTree)
  deriving DecidableEq, Repr

/-- Specialized policy artifact produced by `specializePolicy`. -/
structure SpecializedPolicy where
  version : Nat
  tree : SpecDecisionTree
  deriving DecidableEq, Repr

/-- Wildcard-eliminating condition compiler matching `emitRuleChain` in `specialize.mjs`. -/
def compileRuleConds (r : FirewallRule) : List SpecCond :=
  let cProto := if r.proto = 0 then [] else [SpecCond.eqProto r.proto]
  let cPort := if r.dstPort = 0 then [] else [SpecCond.eqDstPort r.dstPort]
  let cIp := if r.srcMask = 0 then [] else [SpecCond.eqSrcSubnet r.srcMask (r.srcPrefix &&& r.srcMask)]
  cProto ++ cPort ++ cIp

/-- Compile a bounded rule list into a loop-free `SpecDecisionTree` with dead-code
    elimination after unconditional (all-wildcard) rules. -/
def compileRulesToTree (defaultAct : FirewallAction) : List FirewallRule → SpecDecisionTree
  | [] => SpecDecisionTree.leaf defaultAct
  | r :: rest =>
    match compileRuleConds r with
    | [] => SpecDecisionTree.leaf r.action
    | conds => SpecDecisionTree.branch conds r.action (compileRulesToTree defaultAct rest)

/-- Partial evaluator: unrolls up to `MAX_RULES` rules into a constant-folded decision tree. -/
def specializePolicy (policy : FirewallPolicy) : SpecializedPolicy :=
  { version := policy.version
    tree := compileRulesToTree policy.defaultAction (policy.rules.take MAX_RULES) }

/-- Evaluate a single specialized immediate comparison. -/
def evalSpecCond (c : SpecCond) (pkt : PacketTuple) : Bool :=
  match c with
  | .eqProto p => decide (pkt.proto = p)
  | .eqDstPort pt => decide (pkt.dstPort = pt)
  | .eqSrcSubnet mask pref => decide ((pkt.srcIp &&& mask) = pref)

/-- Evaluate a conjunction of specialized immediate comparisons. -/
def evalSpecConds (pkt : PacketTuple) : List SpecCond → Bool
  | [] => true
  | c :: cs => evalSpecCond c pkt && evalSpecConds pkt cs

/-- Evaluate a specialized loop-free decision tree. -/
def evalSpecTree (pkt : PacketTuple) : SpecDecisionTree → FirewallAction
  | .leaf act => act
  | .branch conds onMatch onMiss =>
    if evalSpecConds pkt conds then onMatch
    else evalSpecTree pkt onMiss

/-- Top-level specialized firewall evaluator. -/
def evalSpecializedFirewall (spec : SpecializedPolicy) (pkt : PacketTuple) : FirewallAction :=
  evalSpecTree pkt spec.tree

-- ============================================================================
-- Explicit Specialization Guard
-- ============================================================================

/-- Explicit guard required for sound specialization:
    1. Non-empty rule list (`policy.rules.length > 0`),
    2. Bounded rule count (`policy.rules.length ≤ MAX_RULES`),
    3. Every rule has a positive rule ID (`r.id > 0`) and canonical masked prefix
       (`r.srcPrefix &&& r.srcMask = r.srcPrefix`). -/
def SpecializationGuard (policy : FirewallPolicy) : Prop :=
  policy.rules.length > 0 ∧
  policy.rules.length ≤ MAX_RULES ∧
  ∀ r ∈ policy.rules, r.id > 0 ∧ (r.srcPrefix &&& r.srcMask) = r.srcPrefix

-- ============================================================================
-- Concrete Policy v1 & Policy v2 (exact match to `specialize.mjs`)
-- ============================================================================

/-- Policy v1 (`edge-http-acl-v1`) from `tools/noble-specialize/specialize.mjs`. -/
def policyV1 : FirewallPolicy :=
  { version := 1
    defaultAction := .drop
    rules :=
      [ { id := 1, proto := PROTO_TCP,  dstPort := 443,  srcPrefix := 0x00000000, srcMask := 0x00000000, action := .allow }
      , { id := 2, proto := PROTO_TCP,  dstPort := 80,   srcPrefix := 0x0a000000, srcMask := 0xff000000, action := .allow }
      , { id := 3, proto := PROTO_TCP,  dstPort := 80,   srcPrefix := 0x00000000, srcMask := 0x00000000, action := .rateLimit }
      , { id := 4, proto := PROTO_TCP,  dstPort := 22,   srcPrefix := 0xc0a80100, srcMask := 0xffffff00, action := .allow }
      , { id := 5, proto := PROTO_TCP,  dstPort := 22,   srcPrefix := 0x00000000, srcMask := 0x00000000, action := .drop }
      , { id := 6, proto := PROTO_UDP,  dstPort := 53,   srcPrefix := 0x0a000000, srcMask := 0xff000000, action := .allow }
      , { id := 7, proto := PROTO_TCP,  dstPort := 6379, srcPrefix := 0x00000000, srcMask := 0x00000000, action := .drop }
      , { id := 8, proto := PROTO_ICMP, dstPort := 0,    srcPrefix := 0xac100000, srcMask := 0xffff0000, action := .rateLimit }
      ] }

/-- Policy v2 (`edge-http-acl-v2-hotswap`) from `tools/noble-specialize/specialize.mjs`. -/
def policyV2 : FirewallPolicy :=
  { version := 2
    defaultAction := .drop
    rules :=
      [ { id := 1, proto := PROTO_ANY, dstPort := 0,    srcPrefix := 0xcb007100, srcMask := 0xffffff00, action := .drop }
      , { id := 2, proto := PROTO_TCP, dstPort := 8080, srcPrefix := 0x0a000000, srcMask := 0xff000000, action := .allow }
      , { id := 3, proto := PROTO_TCP, dstPort := 443,  srcPrefix := 0x00000000, srcMask := 0x00000000, action := .allow }
      , { id := 4, proto := PROTO_TCP, dstPort := 80,   srcPrefix := 0x0a000000, srcMask := 0xff000000, action := .allow }
      , { id := 5, proto := PROTO_TCP, dstPort := 80,   srcPrefix := 0x00000000, srcMask := 0x00000000, action := .drop }
      , { id := 6, proto := PROTO_TCP, dstPort := 22,   srcPrefix := 0xc0a80100, srcMask := 0xffffff00, action := .allow }
      , { id := 7, proto := PROTO_UDP, dstPort := 53,   srcPrefix := 0x0a000000, srcMask := 0xff000000, action := .allow }
      , { id := 8, proto := PROTO_TCP, dstPort := 6379, srcPrefix := 0x0a000000, srcMask := 0xff000000, action := .rateLimit }
      ] }

/-- Atomic W^X RX hot-swap transition: replaces the active specialized kernel with
    the newly specialized policy in one atomic pointer swap (zero mixed-rule state). -/
def atomicHotSwap (_oldSpec : SpecializedPolicy) (newPolicy : FirewallPolicy) : SpecializedPolicy :=
  specializePolicy newPolicy

-- ============================================================================
-- Helper Lemmas (factored for strict 8 MiB `nanoda_bin` stack)
-- ============================================================================

private theorem evalSpecConds_append (pkt : PacketTuple) (xs ys : List SpecCond) :
    evalSpecConds pkt (xs ++ ys) = (evalSpecConds pkt xs && evalSpecConds pkt ys) := by
  induction xs with
  | nil => simp [evalSpecConds]
  | cons c cs ih =>
    simp [evalSpecConds, ih, Bool.and_assoc]

private theorem evalSpecConds_proto (r : FirewallRule) (pkt : PacketTuple) :
    evalSpecConds pkt (if r.proto = 0 then [] else [SpecCond.eqProto r.proto]) =
    (decide (r.proto = 0) || decide (pkt.proto = r.proto)) := by
  by_cases h : r.proto = 0
  · simp [h, evalSpecConds]
  · simp [h, evalSpecConds, evalSpecCond]

private theorem evalSpecConds_port (r : FirewallRule) (pkt : PacketTuple) :
    evalSpecConds pkt (if r.dstPort = 0 then [] else [SpecCond.eqDstPort r.dstPort]) =
    (decide (r.dstPort = 0) || decide (pkt.dstPort = r.dstPort)) := by
  by_cases h : r.dstPort = 0
  · simp [h, evalSpecConds]
  · simp [h, evalSpecConds, evalSpecCond]

private theorem evalSpecConds_ip (r : FirewallRule) (pkt : PacketTuple) :
    evalSpecConds pkt (if r.srcMask = 0 then [] else [SpecCond.eqSrcSubnet r.srcMask (r.srcPrefix &&& r.srcMask)]) =
    decide ((pkt.srcIp &&& r.srcMask) = (r.srcPrefix &&& r.srcMask)) := by
  by_cases h : r.srcMask = 0
  · simp [h, evalSpecConds]
  · simp [h, evalSpecConds, evalSpecCond]

private theorem compileRuleConds_equiv (r : FirewallRule) (pkt : PacketTuple) :
    evalSpecConds pkt (compileRuleConds r) = ruleMatchesGeneric r pkt := by
  unfold compileRuleConds ruleMatchesGeneric
  rw [evalSpecConds_append, evalSpecConds_append]
  rw [evalSpecConds_proto, evalSpecConds_port, evalSpecConds_ip]

private theorem compileRulesToTree_equiv (defaultAct : FirewallAction)
    (rules : List FirewallRule) (pkt : PacketTuple) :
    evalSpecTree pkt (compileRulesToTree defaultAct rules) =
    evalGenericRules defaultAct pkt rules := by
  induction rules with
  | nil =>
    rfl
  | cons r rest ih =>
    unfold compileRulesToTree evalGenericRules
    cases hcond : compileRuleConds r with
    | nil =>
      have hmatch : ruleMatchesGeneric r pkt = true := by
        rw [← compileRuleConds_equiv, hcond]
        rfl
      simp [evalSpecTree, hmatch]
    | cons c cs =>
      have hmatch : evalSpecConds pkt (c :: cs) = ruleMatchesGeneric r pkt := by
        rw [← hcond]
        exact compileRuleConds_equiv r pkt
      simp only [evalSpecTree, hmatch]
      cases ruleMatchesGeneric r pkt
      · simp [ih]
      · simp

-- ============================================================================
-- Exported Universal Theorems
-- ============================================================================

/-- Theorem 1a: Constructive non-vacuous witness that `policyV1` satisfies `SpecializationGuard`. -/
theorem policy_v1_satisfies_guard : SpecializationGuard policyV1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [policyV1, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Theorem 1b: Constructive non-vacuous witness that `policyV2` satisfies `SpecializationGuard`. -/
theorem policy_v2_satisfies_guard : SpecializationGuard policyV2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [policyV2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Theorem 2 (Core Relational Equivalence):
    For ALL policies satisfying `SpecializationGuard` and ALL packets `pkt`,
    the loop-free constant-folded specialized evaluator is universally equivalent
    to the generic table-driven firewall evaluator. -/
theorem specializer_relational_equiv (policy : FirewallPolicy) (pkt : PacketTuple)
    (hguard : SpecializationGuard policy) :
    evalSpecializedFirewall (specializePolicy policy) pkt = evalGenericFirewall policy pkt := by
  rcases hguard with ⟨_, hlen, _⟩
  unfold evalSpecializedFirewall specializePolicy evalGenericFirewall
  have htake : policy.rules.take MAX_RULES = policy.rules := List.take_of_length_le hlen
  rw [htake]
  exact compileRulesToTree_equiv policy.defaultAction policy.rules pkt

/-- Theorem 3 (Drop-Invariant Preservation / Zero False-Allow Regressions):
    Any packet dropped by a guarded generic policy is universally dropped by the
    specialized policy. -/
theorem specializer_preserves_drop_invariants (policy : FirewallPolicy) (pkt : PacketTuple)
    (hguard : SpecializationGuard policy)
    (hdrop : evalGenericFirewall policy pkt = .drop) :
    evalSpecializedFirewall (specializePolicy policy) pkt = .drop := by
  rw [specializer_relational_equiv policy pkt hguard, hdrop]

/-- Theorem 4 (Atomic Hot-Swap Soundness, Policy v1 -> Policy v2):
    Atomically hot-swapping from `specializePolicy policyV1` to `policyV2`
    immediately establishes universal equivalence to `evalGenericFirewall policyV2`
    for ALL packets with zero mixed-rule state. -/
theorem policy_hotswap_v1_to_v2_sound (pkt : PacketTuple) :
    evalSpecializedFirewall (atomicHotSwap (specializePolicy policyV1) policyV2) pkt =
    evalGenericFirewall policyV2 pkt := by
  unfold atomicHotSwap
  exact specializer_relational_equiv policyV2 pkt policy_v2_satisfies_guard

-- ============================================================================
-- Fail-Closed Negative Control: Unguarded Policy (> MAX_RULES) Diverges
-- ============================================================================

/-- Concrete 9-rule policy exceeding `MAX_RULES = 8`: rules 1..8 match only TCP:1..8,
    while rule 9 allows TCP:9999. The unrolled specializer truncates at 8 rules. -/
def unguardedPolicy9 : FirewallPolicy :=
  { version := 99
    defaultAction := .drop
    rules :=
      [ { id := 1, proto := PROTO_TCP, dstPort := 1,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 2, proto := PROTO_TCP, dstPort := 2,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 3, proto := PROTO_TCP, dstPort := 3,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 4, proto := PROTO_TCP, dstPort := 4,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 5, proto := PROTO_TCP, dstPort := 5,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 6, proto := PROTO_TCP, dstPort := 6,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 7, proto := PROTO_TCP, dstPort := 7,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 8, proto := PROTO_TCP, dstPort := 8,    srcPrefix := 0, srcMask := 0, action := .allow }
      , { id := 9, proto := PROTO_TCP, dstPort := 9999, srcPrefix := 0, srcMask := 0, action := .allow }
      ] }

/-- Witness packet hitting rule 9 (TCP:9999). -/
def unguardedWitnessPkt : PacketTuple :=
  { proto := PROTO_TCP, dstPort := 9999, srcIp := 0x0a000001 }

/-- Theorem 5 (Explicit Negative Control):
    Violating `SpecializationGuard` (9 rules > `MAX_RULES = 8`) causes
    `evalSpecializedFirewall` to diverge from `evalGenericFirewall` on `unguardedWitnessPkt`. -/
theorem neg_unguarded_policy_diverges :
    ¬ SpecializationGuard unguardedPolicy9 ∧
    evalSpecializedFirewall (specializePolicy unguardedPolicy9) unguardedWitnessPkt ≠
    evalGenericFirewall unguardedPolicy9 unguardedWitnessPkt := by
  constructor
  · intro hguard
    rcases hguard with ⟨_, hlen, _⟩
    simp [unguardedPolicy9, MAX_RULES] at hlen
  · decide

end NobleSpecializerRelSem
