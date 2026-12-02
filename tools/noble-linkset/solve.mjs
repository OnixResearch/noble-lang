#!/usr/bin/env bun
/**
 * Noble Untrusted AND-OR Linkset Dependency Solver & Independent Validator
 *
 * Implements the joint Claude Fable 5.2 + GPT 6.2 Astra (`xhigh`) D2 specification:
 *  - Zero external dependencies (reuses `tools/noble-spec-dossier/dossier.mjs` canonical BLAKE3).
 *  - Exact canonical `noble-linkset/v1` manifest (`linkset_blake3` strictly immutable —
 *    NO policy epoch, revocations, or live timestamps inside `linkset_blake3`!).
 *  - Exact `noble-repr/v1`:
 *      repr_id = BLAKE3("noble-repr/v1", canon{layout, abstraction_relation, dict_op_spec_ids})
 *  - Separate `resolution_record = { root, registry_root, policy_id, solver_id, linkset_blake3 }`
 *    and separate `authorizeNow(manifest, livePolicy, targetProfile)`.
 *  - Deterministic AND-OR solver:
 *      1. Registry canonicalization (100% order-independent)
 *      2. C5 admission pre-filter (fabric, tiers, banned checkers, revocations, ISA, pins)
 *      3. Memoized min-stack DP prepass + strict cycle detection (`E_LINKSET_CYCLE`)
 *      4. Rollback-capable Union-Find over `repr_id` variables across shared `StateOrigin`
 *         tokens (including dictionary-op `spec_id`s inside `repr_id`)
 *      5. Lexicographic policy ranking tie-broken strictly by canonical `impl_id` BLAKE3
 *      6. Capped Branch-and-Bound for global budgets (distinct RX pages/bytes, heap arenas,
 *         `maxInstances` + polymorphic recursion guard `E_LINKSET_EXPANSION_LIMIT`, stack)
 *         returning structured `NeedPin` / `E_LINKSET_SEARCH_BUDGET` on step exhaustion —
 *         NEVER a false `UNSAT`!
 *      7. Built-in independent `checkLocked` (C1–C4, C6–C7) + `authorizeNow` (C5) self-check
 *      8. Heterogeneous multi-fabric `system_linkset` (`x86_64` + `wasm32` + `fpga_rtl` + `gpu`)
 *         connected solely via explicit `PackedLayout` wire ports (`E_LINKSET_CROSS_FABRIC_CALL`
 *         on raw cross-fabric calls).
 */

import {
  DOMAIN_REPR,
  VERIFICATION_TIERS,
  blake3Domain,
  canonicalJson,
  canonicalizeValue,
  classifyTargetFabric,
  computeReprId,
} from '../noble-spec-dossier/dossier.mjs';

export { DOMAIN_REPR, computeReprId };

export const SOLVER_ID = 'noble-linkset-solver/v1';
export const DOMAIN_LINKSET = 'noble-linkset/v1';
export const DOMAIN_RESOLUTION = 'noble-resolution/v1';
export const DOMAIN_SYSTEM_LINKSET = 'noble-system-linkset/v1';
export const DOMAIN_REGISTRY_ROOT = 'noble-registry-root/v1';
export const DOMAIN_POLICY = 'noble-policy/v1';
export const DOMAIN_SUBSUMPTION = 'noble-subsumption/v1';
export const DOMAIN_IMPL_CERT = 'noble-impl-cert/v1';

export const DEFAULT_RX_PAGE_SIZE = 4096;
export const DEFAULT_CALL_OVERHEAD_BYTES = 8;
export const DEFAULT_MAX_INSTANCES = 256;
export const DEFAULT_SEARCH_BUDGET_STEPS = 50000;

export const LINKSET_ERROR_CODES = Object.freeze({
  E_LINKSET_SCHEMA: 'Malformed linkset manifest or solver input',
  E_LINKSET_HASH_MISMATCH: 'Manifest linkset_blake3 does not match canonical manifest bytes',
  E_LINKSET_REPR_HASH_MISMATCH: 'Node repr_id does not match canonical noble-repr/v1 descriptor',
  E_LINKSET_UNSORTED_NODES: 'Manifest nodes not strictly sorted/duplicate-free by impl_id',
  E_LINKSET_UNSORTED_EDGES: 'Manifest edges not strictly sorted/duplicate-free by (caller_idx, site_id)',
  E_LINKSET_UNSORTED_SITES: 'Node callee_assumptions not strictly sorted/duplicate-free by site_id',
  E_LINKSET_NON_CANONICAL: 'Manifest set field (clobbers/caps/isa_required/rx_pages) unsorted or duplicate',
  E_LINKSET_INVALID_ROOT: 'root_idx out of range or nodes empty',
  E_LINKSET_UNBOUND_SITE: 'Call site missing outgoing edge',
  E_LINKSET_DANGLING_EDGE: 'Edge references out-of-range node or undeclared call site',
  E_LINKSET_UNREACHABLE_NODE: 'Manifest contains node(s) unreachable from root_idx',
  E_LINKSET_CONTRACT_MISMATCH: 'Callee spec_id / contract_id does not match assumed site contract',
  E_LINKSET_CROSS_FABRIC_CALL: 'Direct raw call across incompatible execution fabrics forbidden',
  E_LINKSET_STACK_EXCEEDED: 'Callee or root peak stack exceeds declared ABI/root stack bound',
  E_LINKSET_ABSENT_STEP_GRADE: 'Callee omits required step_grade (None = unconstrained top, never 0)',
  E_LINKSET_STEP_GRADE_EXCEEDED: 'Callee step_grade exceeds assumed site step_grade bound',
  E_LINKSET_EXTRA_CLOBBER: 'Callee clobbers register(s) forbidden by assumed ABI',
  E_LINKSET_CAP_LEAK: 'Callee or call edge requires undelegated capability',
  E_LINKSET_OOM_REGION_SHRUNK: 'Callee narrows assumed OOM success region',
  E_LINKSET_CYCLE: 'Dependency cycle detected (rank(callee) >= rank(caller))',
  E_LINKSET_REPR_MISMATCH: 'Stateful coherence / repr_id mismatch across shared StateOrigin',
  E_LINKSET_RX_BUDGET_EXCEEDED: 'Distinct RX pages or code bytes exceed rx_page_budget',
  E_LINKSET_HEAP_BUDGET_EXCEEDED: 'Sum of arena bytes exceeds heap_budget',
  E_LINKSET_INSTANCE_LIMIT_EXCEEDED: 'Instantiation count exceeds max_instances',
  E_LINKSET_TIER_DISALLOWED: 'Node verification tier disallowed by live admission policy',
  E_LINKSET_BANNED_CHECKER: 'Node proof checker_id is banned under live admission policy',
  E_LINKSET_REVOKED_CERT: 'Node impl_id is revoked under live admission policy',
  E_LINKSET_ISA_UNSUPPORTED: 'Node requires ISA feature(s) absent from target hardware profile',
  E_LINKSET_EXPANSION_LIMIT: 'Polymorphic recursion depth or instantiation limit exceeded',
  E_LINKSET_SEARCH_BUDGET: 'Search step budget exhausted before proving UNSAT (NeedPin)',
  E_LINKSET_UNSAT: 'No feasible linkset satisfies all constraints',
  E_LINKSET_WIRE_PORT_MISMATCH: 'Cross-fabric wire port PackedLayout / direction / spec mismatch',
});

/* =========================================================================
 * 1. Canonicalization & Domain-Separated BLAKE3 Identity Helpers
 * ========================================================================= */

function cmpStr(a, b) {
  return a < b ? -1 : a > b ? 1 : 0;
}

function sortedUniqueStrings(list) {
  if (!list || list.length === 0) return [];
  const s = new Set();
  for (const item of list) {
    if (typeof item !== 'string' || item.length === 0) {
      throw new Error(`Expected non-empty string element, got: ${JSON.stringify(item)}`);
    }
    s.add(item);
  }
  return Array.from(s).sort(cmpStr);
}

function isStrictlySortedUniqueStrings(arr) {
  if (!Array.isArray(arr)) return false;
  for (let i = 0; i < arr.length; i++) {
    if (typeof arr[i] !== 'string' || arr[i].length === 0) return false;
    if (i > 0 && !(arr[i - 1] < arr[i])) return false;
  }
  return true;
}

function isStrictlySortedUniqueU64(arr) {
  if (!Array.isArray(arr)) return false;
  for (let i = 0; i < arr.length; i++) {
    if (!Number.isInteger(arr[i]) || arr[i] < 0) return false;
    if (i > 0 && !(arr[i - 1] < arr[i])) return false;
  }
  return true;
}

/** Deterministic canonical u64 page ID matching Rust `rx_pages: Vec<u64>`. */
export function canonicalPageId(page) {
  if (typeof page === 'number' && Number.isSafeInteger(page) && page >= 0) {
    return page;
  }
  const hex = blake3Domain('noble-rx-page/v1', String(page));
  return Number.parseInt(hex.slice(0, 13), 16);
}

/** Deterministic canonical u64 StateOrigin token matching Rust `state_token: Option<u64>`. */
export function canonicalStateToken(tok) {
  if (tok === null || tok === undefined) return null;
  if (typeof tok === 'number' && Number.isSafeInteger(tok) && tok >= 0) {
    return tok;
  }
  const hex = blake3Domain('noble-state-origin/v1', String(tok));
  return Number.parseInt(hex.slice(0, 13), 16);
}

export function normalizeFabric(fabric) {
  if (typeof fabric !== 'string' || fabric.trim().length === 0) {
    return '';
  }
  return fabric.trim().toLowerCase();
}

export function normalizeTier(tier) {
  if (typeof tier !== 'string') return null;
  const meta = VERIFICATION_TIERS[tier];
  return meta ? meta.canonical_tier : null;
}

function canonicalizeOomForWire(oom) {
  if (oom === null || oom === undefined) return 0;
  if (typeof oom === 'number') return oom;
  if (typeof oom === 'object') {
    const out = {};
    if (oom.min_guaranteed_capacity !== undefined && oom.min_guaranteed_capacity !== null) {
      out.min_guaranteed_capacity = oom.min_guaranteed_capacity;
    }
    if (oom.max_entry_bytes !== undefined && oom.max_entry_bytes !== null) {
      out.max_entry_bytes = oom.max_entry_bytes;
    }
    if (oom.min_free_arena_bytes !== undefined && oom.min_free_arena_bytes !== null) {
      out.min_free_arena_bytes = oom.min_free_arena_bytes;
    }
    if (Object.keys(out).length === 0) return 0;
    return out;
  }
  return 0;
}

function stripNullOptional(obj) {
  const out = {};
  for (const [k, v] of Object.entries(obj)) {
    if (v !== undefined && v !== null) {
      out[k] = v;
    }
  }
  return out;
}

function canonicalizeSiteForWire(s) {
  const base = {
    site_id: s.site_id,
    expected_contract_id: s.expected_contract_id,
    target_fabric: s.target_fabric,
    max_stack_bytes: s.max_stack_bytes,
    allowed_clobbers: s.allowed_clobbers ?? [],
    caps: s.caps ?? [],
    oom_success_region: canonicalizeOomForWire(s.oom_success_region),
    caller_live_stack: s.caller_live_stack ?? 0,
    call_overhead: s.call_overhead ?? 0,
  };
  if (s.expected_spec_id !== undefined && s.expected_spec_id !== null) {
    base.expected_spec_id = s.expected_spec_id;
  }
  if (s.assumed_abi_id !== undefined && s.assumed_abi_id !== null) {
    base.assumed_abi_id = s.assumed_abi_id;
  }
  if (s.step_grade !== undefined && s.step_grade !== null) {
    base.step_grade = s.step_grade;
  }
  if (s.expected_repr_id !== undefined && s.expected_repr_id !== null) {
    base.expected_repr_id = s.expected_repr_id;
  }
  return canonicalizeValue(base);
}

function canonicalizeNodeForWire(n) {
  const base = {
    impl_id: n.impl_id,
    contract_id: n.contract_id,
    abi_id: n.abi_id,
    target_fabric: n.target_fabric,
    tier: n.tier,
    isa_required: n.isa_required ?? [],
    checker_id: n.checker_id,
    max_stack_bytes: n.max_stack_bytes,
    live_stack_bytes: n.live_stack_bytes ?? 0,
    clobbers: n.clobbers ?? [],
    caps: n.caps ?? [],
    oom_success_region: canonicalizeOomForWire(n.oom_success_region),
    rx_pages: n.rx_pages ?? [],
    arena_bytes: n.arena_bytes ?? 0,
    rank: n.rank,
    callee_assumptions: (n.callee_assumptions ?? []).map(canonicalizeSiteForWire),
  };
  if (n.spec_id !== undefined && n.spec_id !== null) base.spec_id = n.spec_id;
  if (n.artifact_blake3 !== undefined && n.artifact_blake3 !== null) {
    base.artifact_blake3 = n.artifact_blake3;
  }
  if (n.receipt_blake3 !== undefined && n.receipt_blake3 !== null) {
    base.receipt_blake3 = n.receipt_blake3;
  }
  if (n.step_grade !== undefined && n.step_grade !== null) base.step_grade = n.step_grade;
  if (n.repr_id !== undefined && n.repr_id !== null) base.repr_id = n.repr_id;
  if (n.repr_descriptor !== undefined && n.repr_descriptor !== null) {
    base.repr_descriptor = canonicalizeValue(n.repr_descriptor);
  }
  if (n.rx_bytes !== undefined && n.rx_bytes !== null && n.rx_bytes !== 0) {
    base.rx_bytes = n.rx_bytes;
  }
  return canonicalizeValue(base);
}

function canonicalizeEdgeForWire(e) {
  const base = {
    caller_idx: e.caller_idx,
    site_id: e.site_id,
    callee_idx: e.callee_idx,
  };
  if (e.state_token !== undefined && e.state_token !== null) base.state_token = e.state_token;
  if (e.subsumption_blake3 !== undefined && e.subsumption_blake3 !== null) {
    base.subsumption_blake3 = e.subsumption_blake3;
  }
  return canonicalizeValue(base);
}

/**
 * Compute canonical immutable `noble-linkset/v1` core matching Rust
 * `crates/noble-pcc/src/linkset.rs:CanonicalLinksetPayload` bit-for-bit!
 * Policy epoch, live revocations, solver_id, and registry_root are NEVER hashed into `linkset_blake3`.
 */
export function extractImmutableManifestCore(manifest) {
  if (!manifest || typeof manifest !== 'object') {
    throw new Error('extractImmutableManifestCore requires manifest object');
  }
  const core = {
    schema: manifest.schema,
    root_idx: manifest.root_idx,
    nodes: (manifest.nodes ?? []).map(canonicalizeNodeForWire),
    edges: (manifest.edges ?? []).map(canonicalizeEdgeForWire),
    rx_page_budget: manifest.rx_page_budget,
    heap_budget: manifest.heap_budget,
    max_instances: manifest.max_instances,
  };
  if (manifest.rx_page_size !== undefined && manifest.rx_page_size !== null) {
    core.rx_page_size = manifest.rx_page_size;
  }
  if (manifest.rx_byte_budget !== undefined && manifest.rx_byte_budget !== null) {
    core.rx_byte_budget = manifest.rx_byte_budget;
  }
  if (manifest.root_max_stack_bytes !== undefined && manifest.root_max_stack_bytes !== null) {
    core.root_max_stack_bytes = manifest.root_max_stack_bytes;
  }
  if (Array.isArray(manifest.state_token_aliases) && manifest.state_token_aliases.length > 0) {
    core.state_token_aliases = manifest.state_token_aliases;
  }
  return canonicalizeValue(core);
}

export function computeLinksetBlake3(manifest) {
  const core = extractImmutableManifestCore(manifest);
  const canonical_json = canonicalJson(core);
  return {
    linkset_blake3: blake3Domain(DOMAIN_LINKSET, canonical_json),
    canonical_json,
  };
}

/**
 * Build canonical Rust `AdmitPolicy` wire JSON matching `crates/noble-pcc/src/linkset.rs:AdmitPolicy`.
 */
export function toAdmitPolicyJson(livePolicy = {}, targetProfile = null) {
  const rawTiers =
    livePolicy.allowed_tiers ?? livePolicy.allowedTiers ?? ['T1_NATIVE_BYTES'];
  const allowed_tiers = sortedUniqueStrings(
    rawTiers.map((t) => {
      const ct = normalizeTier(t);
      if (!ct) throw new Error(`Unknown verification tier in policy: ${t}`);
      return ct;
    }),
  );
  const banned_checkers = sortedUniqueStrings(
    livePolicy.banned_checkers ?? livePolicy.bannedCheckers ?? [],
  );
  const revoked_impls = sortedUniqueStrings(
    livePolicy.revoked_impls ?? livePolicy.revokedCerts ?? livePolicy.revoked_certs ?? [],
  );
  const rawIsa =
    livePolicy.isa_profile ??
    targetProfile?.isaFeatures ??
    targetProfile?.isa_features ??
    [];
  const isa_profile = sortedUniqueStrings(rawIsa);
  return canonicalizeValue({
    allowed_tiers,
    banned_checkers,
    revoked_impls,
    isa_profile,
  });
}

/**
 * Computes canonical `noble-policy/v1` digest matching `crates/noble-pcc/src/linkset.rs:compute_policy_blake3`
 * bit-for-bit!
 */
export function computePolicyBlake3(livePolicy = {}, targetProfile = null) {
  const admitPol = toAdmitPolicyJson(livePolicy, targetProfile);
  return blake3Domain(DOMAIN_POLICY, canonicalJson(admitPol));
}

export function computePolicyId(policy, targetProfile = null) {
  return computePolicyBlake3(policy, targetProfile);
}

export function computeResolutionRecord({
  root,
  registry_root,
  policy_id,
  solver_id = SOLVER_ID,
  linkset_blake3,
}) {
  const core = canonicalizeValue({
    schema: DOMAIN_RESOLUTION,
    root,
    registry_root,
    policy_id,
    solver_id,
    linkset_blake3,
  });
  return {
    ...core,
    resolution_blake3: blake3Domain(DOMAIN_RESOLUTION, JSON.stringify(core)),
  };
}

function normalizeTargetProfile(profile) {
  if (!profile || typeof profile !== 'object') {
    throw new Error('targetProfile object is required');
  }
  const fabric = normalizeFabric(profile.fabric ?? profile.target_fabric ?? profile.target);
  if (!fabric) {
    throw new Error('targetProfile requires non-empty fabric');
  }
  return {
    fabric,
    isa_features: sortedUniqueStrings(profile.isaFeatures ?? profile.isa_features ?? []),
    fabric_class: classifyTargetFabric(fabric).fabric,
  };
}

function normalizePolicy(policy = {}) {
  const rawTiers = policy.allowedTiers ?? policy.allowed_tiers ?? ['T1_NATIVE_BYTES'];
  const allowedTiers = sortedUniqueStrings(
    rawTiers.map((t) => {
      const ct = normalizeTier(t);
      if (!ct) throw new Error(`Unknown verification tier in policy: ${t}`);
      return ct;
    }),
  );
  const bannedCheckers = sortedUniqueStrings(policy.bannedCheckers ?? policy.banned_checkers ?? []);
  const revokedCerts = sortedUniqueStrings(policy.revokedCerts ?? policy.revoked_certs ?? []);
  const rxPageSize = policy.rxPageSize ?? policy.rx_page_size ?? DEFAULT_RX_PAGE_SIZE;
  const rxPageBudget = policy.rxPageBudget ?? policy.rx_page_budget ?? 1024;
  const rxByteBudget =
    policy.rxByteBudget !== undefined
      ? policy.rxByteBudget
      : policy.rx_byte_budget !== undefined
        ? policy.rx_byte_budget
        : null;
  const heapBudget = policy.heapBudget ?? policy.heap_budget ?? 1024 * 1024;
  const maxInstances = policy.maxInstances ?? policy.max_instances ?? DEFAULT_MAX_INSTANCES;
  const maxGenericDepth = policy.maxGenericDepth ?? policy.max_generic_depth ?? maxInstances;
  const searchBudgetSteps =
    policy.searchBudgetSteps ?? policy.search_budget_steps ?? DEFAULT_SEARCH_BUDGET_STEPS;
  const callOverheadBytes =
    policy.callOverheadBytes ?? policy.call_overhead_bytes ?? DEFAULT_CALL_OVERHEAD_BYTES;
  const objective = policy.objective ?? 'fastest';
  const preferredImplOrder = Array.isArray(policy.preferredImplOrder ?? policy.preferred_impl_order)
    ? [...(policy.preferredImplOrder ?? policy.preferred_impl_order)]
    : [];
  const pins = canonicalizeValue(policy.pins ?? {});
  const epoch = policy.policyEpoch ?? policy.policy_epoch ?? null;
  const requireExplicitSubsumption = Boolean(
    policy.requireExplicitSubsumption ?? policy.require_explicit_subsumption ?? false,
  );

  return {
    allowedTiers,
    allowedTiersSet: new Set(allowedTiers),
    bannedCheckers,
    bannedCheckersSet: new Set(bannedCheckers),
    revokedCerts,
    revokedCertsSet: new Set(revokedCerts),
    rxPageSize,
    rxPageBudget,
    rxByteBudget,
    heapBudget,
    maxInstances,
    maxGenericDepth,
    searchBudgetSteps,
    callOverheadBytes,
    objective,
    preferredImplOrder,
    pins,
    epoch,
    requireExplicitSubsumption,
  };
}

function normalizePolicyForHash(policy = {}) {
  const p = normalizePolicy(policy);
  return {
    allowed_tiers: p.allowedTiers,
    banned_checkers: p.bannedCheckers,
    revoked_certs: p.revokedCerts,
    rx_page_size: p.rxPageSize,
    rx_page_budget: p.rxPageBudget,
    rx_byte_budget: p.rxByteBudget,
    heap_budget: p.heapBudget,
    max_instances: p.maxInstances,
    max_generic_depth: p.maxGenericDepth,
    search_budget_steps: p.searchBudgetSteps,
    call_overhead_bytes: p.callOverheadBytes,
    objective: p.objective,
    preferred_impl_order: p.preferredImplOrder,
    pins: p.pins,
    policy_epoch: p.epoch,
  };
}

/* =========================================================================
 * 2. C2 Edge Subsumption Check (`callee_abi ⊑ assumed_abi`)
 * ========================================================================= */

function normalizeOomRegion(oom) {
  if (oom === null || oom === undefined) return null;
  return canonicalizeValue(oom);
}

function checkOomSubsumption(calleeOom, assumedOom) {
  const c = canonicalizeOomForWire(calleeOom);
  const a = canonicalizeOomForWire(assumedOom);
  if (typeof c === 'number' && typeof a === 'number') {
    return c >= a
      ? { ok: true }
      : { ok: false, reason: `callee oom_success_region (${c}) < assumed (${a})` };
  }
  if (typeof c === 'object' && typeof a === 'number') {
    if (a === 0) return { ok: true };
    if (c.min_guaranteed_capacity !== undefined && c.min_guaranteed_capacity >= a) {
      return { ok: true };
    }
    return { ok: false, reason: `callee structured oom_success_region does not cover scalar ${a}` };
  }
  if (typeof c === 'number' && typeof a === 'object') {
    return { ok: false, reason: 'callee drops assumed structured OOM success region' };
  }
  if (
    a.min_guaranteed_capacity !== undefined &&
    (c.min_guaranteed_capacity === undefined || c.min_guaranteed_capacity < a.min_guaranteed_capacity)
  ) {
    return {
      ok: false,
      reason: `callee min_guaranteed_capacity (${c.min_guaranteed_capacity ?? 'none'}) < assumed (${a.min_guaranteed_capacity})`,
    };
  }
  if (
    a.max_entry_bytes !== undefined &&
    (c.max_entry_bytes === undefined || c.max_entry_bytes < a.max_entry_bytes)
  ) {
    return {
      ok: false,
      reason: `callee max_entry_bytes (${c.max_entry_bytes ?? 'none'}) < assumed (${a.max_entry_bytes})`,
    };
  }
  if (
    a.min_free_arena_bytes !== undefined &&
    (c.min_free_arena_bytes === undefined || c.min_free_arena_bytes > a.min_free_arena_bytes)
  ) {
    return {
      ok: false,
      reason: `callee min_free_arena_bytes (${c.min_free_arena_bytes ?? 'none'}) > assumed (${a.min_free_arena_bytes})`,
    };
  }
  return { ok: true };
}

/**
 * Rule C2: Exact edge subsumption check `abi(callee) ⊑ assumed` + caller/callee fabric equality
 * + per-edge delegated capabilities.
 */
export function checkEdgeSubsumption(callee, assumed, caller = null) {
  if (!callee || !assumed) {
    return { ok: false, code: 'E_LINKSET_SCHEMA', reason: 'Missing callee or assumed ABI' };
  }

  // 1. Target fabric equality across caller, assumed site, AND callee (raw cross-fabric call forbidden!)
  const calleeFabric = normalizeFabric(callee.target_fabric);
  const assumedFabric = assumed.target_fabric ? normalizeFabric(assumed.target_fabric) : calleeFabric;
  const callerFabric = caller ? normalizeFabric(caller.target_fabric) : assumedFabric;
  if (calleeFabric !== callerFabric || calleeFabric !== assumedFabric) {
    return {
      ok: false,
      code: 'E_LINKSET_CROSS_FABRIC_CALL',
      reason: `Cross-fabric raw call rejected: caller=${callerFabric}, assumed=${assumedFabric}, callee=${calleeFabric}`,
      detail: { caller_fabric: callerFabric, assumed_fabric: assumedFabric, callee_fabric: calleeFabric },
    };
  }

  // 2. Behavioral spec_id / contract_id match
  const expSpec = assumed.expected_spec_id ?? assumed.spec_id ?? null;
  if (expSpec) {
    if (callee.spec_id !== expSpec) {
      return {
        ok: false,
        code: 'E_LINKSET_CONTRACT_MISMATCH',
        reason: `spec_id mismatch: callee=${callee.spec_id} != assumed=${expSpec}`,
        detail: { callee_spec_id: callee.spec_id, assumed_spec_id: expSpec },
      };
    }
  } else if (assumed.expected_contract_id && callee.contract_id !== assumed.expected_contract_id) {
    return {
      ok: false,
      code: 'E_LINKSET_CONTRACT_MISMATCH',
      reason: `contract_id mismatch: callee=${callee.contract_id} != assumed=${assumed.expected_contract_id}`,
      detail: { callee_contract_id: callee.contract_id, assumed_contract_id: assumed.expected_contract_id },
    };
  }

  // 3. Stack bound: callee.max_stack_bytes <= assumed.max_stack_bytes
  if (
    assumed.max_stack_bytes !== null &&
    assumed.max_stack_bytes !== undefined &&
    callee.max_stack_bytes > assumed.max_stack_bytes
  ) {
    return {
      ok: false,
      code: 'E_LINKSET_STACK_EXCEEDED',
      reason: `Callee stack ${callee.max_stack_bytes} B > assumed ${assumed.max_stack_bytes} B`,
      detail: { callee_stack: callee.max_stack_bytes, assumed_stack: assumed.max_stack_bytes },
    };
  }

  // 4. Clobbers subset: callee.clobbers ⊆ assumed.allowed_clobbers
  const assumedClobbers = new Set(assumed.allowed_clobbers ?? assumed.clobbers ?? []);
  const calleeClobbers = callee.clobbers ?? callee.allowed_clobbers ?? [];
  const extraClobbers = calleeClobbers.filter((r) => !assumedClobbers.has(r));
  if (extraClobbers.length > 0) {
    return {
      ok: false,
      code: 'E_LINKSET_EXTRA_CLOBBER',
      reason: `Callee clobbers forbidden register(s): ${extraClobbers.join(', ')}`,
      detail: { extra_clobbers: extraClobbers },
    };
  }

  // 5. Sparse step_grade: if assumed requires `some b`, callee MUST supply `some a` with `a <= b`
  //    (absent `null`/`undefined` on callee = `none` = unconstrained `⊤`, NEVER `0`!)
  const assumedStep = assumed.step_grade ?? null;
  const calleeStep = callee.step_grade ?? null;
  if (assumedStep !== null && assumedStep !== undefined) {
    if (calleeStep === null || calleeStep === undefined) {
      return {
        ok: false,
        code: 'E_LINKSET_ABSENT_STEP_GRADE',
        reason: `Assumed ABI requires step_grade <= ${assumedStep}, but callee supplies none (unconstrained ⊤)`,
        detail: { assumed_step_grade: assumedStep, callee_step_grade: null, kind: 'absent_step_grade' },
      };
    }
    if (calleeStep > assumedStep) {
      return {
        ok: false,
        code: 'E_LINKSET_STEP_GRADE_EXCEEDED',
        reason: `Callee step_grade ${calleeStep} > assumed ${assumedStep}`,
        detail: { assumed_step_grade: assumedStep, callee_step_grade: calleeStep, kind: 'step_grade_exceeded' },
      };
    }
  }

  // 6. Per-edge delegated capabilities: callee.caps ⊆ assumed.caps AND (if caller present) assumed.caps ⊆ caller.caps
  const assumedCapsArr = assumed.caps ?? [];
  const assumedCaps = new Set(assumedCapsArr);
  const calleeCaps = callee.caps ?? [];
  const extraCalleeCaps = calleeCaps.filter((c) => !assumedCaps.has(c));
  if (extraCalleeCaps.length > 0) {
    return {
      ok: false,
      code: 'E_LINKSET_CAP_LEAK',
      reason: `Callee requires undelegated capability(ies): ${extraCalleeCaps.join(', ')}`,
      detail: { extra_caps: extraCalleeCaps, assumed_caps: assumedCapsArr, callee_caps: calleeCaps },
    };
  }
  if (caller && caller.caps !== undefined) {
    const callerCaps = new Set(caller.caps ?? []);
    const undelegatedByCaller = assumedCapsArr.filter((c) => !callerCaps.has(c));
    if (undelegatedByCaller.length > 0) {
      return {
        ok: false,
        code: 'E_LINKSET_CAP_LEAK',
        reason: `Call site attempts to delegate capability(ies) not held by caller: ${undelegatedByCaller.join(', ')}`,
        detail: { undelegated_caps: undelegatedByCaller, caller_caps: caller.caps, assumed_caps: assumedCapsArr },
      };
    }
  }

  // 7. OOM success region: callee ⊇ assumed
  const oomCheck = checkOomSubsumption(callee.oom_success_region, assumed.oom_success_region);
  if (!oomCheck.ok) {
    return {
      ok: false,
      code: 'E_LINKSET_OOM_REGION_SHRUNK',
      reason: oomCheck.reason,
      detail: { callee_oom: callee.oom_success_region, assumed_oom: assumed.oom_success_region },
    };
  }

  // 8. Explicit repr_id requirement on assumed ABI (if pinned at the site)
  const expRepr = assumed.expected_repr_id ?? assumed.repr_id ?? null;
  if (expRepr !== null && expRepr !== undefined) {
    if (callee.repr_id !== expRepr) {
      return {
        ok: false,
        code: 'E_LINKSET_REPR_MISMATCH',
        reason: `Callee repr_id ${callee.repr_id ?? 'null'} != assumed repr_id ${expRepr}`,
        detail: { callee_repr_id: callee.repr_id ?? null, assumed_repr_id: expRepr },
      };
    }
  }

  const edgeWitness = canonicalizeValue({
    assumed_abi_id: assumed.assumed_abi_id ?? assumed.abi_id ?? null,
    callee_abi_id: callee.abi_id,
    callee_impl_id: callee.impl_id,
    spec_id: callee.spec_id ?? null,
    target_fabric: calleeFabric,
  });
  const subsumption_blake3 = blake3Domain(DOMAIN_SUBSUMPTION, JSON.stringify(edgeWitness));

  return { ok: true, subsumption_blake3 };
}

/* =========================================================================
 * 3. Rollback-Capable Union-Find over `repr_id` Variables (Rule C4)
 * ========================================================================= */

function classifyReprMismatch(boundA, entryB) {
  const specA = boundA?.chain?.repr_spec;
  const specB = entryB?.repr_spec;
  if (specA && specB) {
    const sameLayout = canonicalJson(specA.layout) === canonicalJson(specB.layout);
    const sameDict = canonicalJson(specA.dict_op_spec_ids) === canonicalJson(specB.dict_op_spec_ids);
    if (sameLayout && !sameDict) return 'dict_incoherence';
    if (!sameLayout) return 'repr_layout_mismatch';
  }
  return 'repr_id_mismatch';
}

export class ReprUnionFind {
  constructor() {
    this.parent = new Map();
    this.rank = new Map();
    this.bound = new Map(); // root -> { repr_id, chain }
    this.undoLog = [];
  }

  mark() {
    return this.undoLog.length;
  }

  rollback(mark) {
    while (this.undoLog.length > mark) {
      const op = this.undoLog.pop();
      if (op.kind === 'add_node') {
        this.parent.delete(op.token);
        this.rank.delete(op.token);
        this.bound.delete(op.token);
      } else if (op.kind === 'set_parent') {
        this.parent.set(op.token, op.prevParent);
      } else if (op.kind === 'set_rank') {
        this.rank.set(op.token, op.prevRank);
      } else if (op.kind === 'set_bound') {
        if (op.prevBound === undefined) {
          this.bound.delete(op.root);
        } else {
          this.bound.set(op.root, op.prevBound);
        }
      }
    }
  }

  ensure(token) {
    if (!this.parent.has(token)) {
      this.parent.set(token, token);
      this.rank.set(token, 0);
      this.bound.set(token, null);
      this.undoLog.push({ kind: 'add_node', token });
    }
  }

  find(token) {
    this.ensure(token);
    let cur = token;
    while (this.parent.get(cur) !== cur) {
      cur = this.parent.get(cur);
    }
    return cur;
  }

  getBinding(token) {
    if (!this.parent.has(token)) return null;
    return this.bound.get(this.find(token)) ?? null;
  }

  bindRepr(token, reprId, chainEntry) {
    if (reprId === null || reprId === undefined) {
      return {
        ok: false,
        code: 'E_LINKSET_REPR_MISMATCH',
        reason: 'stateful_missing_repr_id',
        state_token: token,
        repr_id_a: null,
        chain_a: null,
        repr_id_b: null,
        chain_b: chainEntry,
      };
    }
    const root = this.find(token);
    const existing = this.bound.get(root);
    if (!existing) {
      this.undoLog.push({ kind: 'set_bound', root, prevBound: existing });
      this.bound.set(root, { repr_id: reprId, chain: chainEntry });
      return { ok: true };
    }
    if (existing.repr_id === reprId) {
      return { ok: true };
    }
    return {
      ok: false,
      code: 'E_LINKSET_REPR_MISMATCH',
      reason: classifyReprMismatch(existing, chainEntry),
      state_token: token,
      repr_id_a: existing.repr_id,
      chain_a: existing.chain,
      repr_id_b: reprId,
      chain_b: chainEntry,
    };
  }

  union(tokenA, tokenB) {
    const rA = this.find(tokenA);
    const rB = this.find(tokenB);
    if (rA === rB) return { ok: true };
    const bA = this.bound.get(rA);
    const bB = this.bound.get(rB);
    if (bA && bB && bA.repr_id !== bB.repr_id) {
      return {
        ok: false,
        code: 'E_LINKSET_REPR_MISMATCH',
        reason: classifyReprMismatch(bA, bB.chain),
        state_token: `${tokenA}==${tokenB}`,
        repr_id_a: bA.repr_id,
        chain_a: bA.chain,
        repr_id_b: bB.repr_id,
        chain_b: bB.chain,
      };
    }
    const rankA = this.rank.get(rA);
    const rankB = this.rank.get(rB);
    let newRoot = rA;
    let child = rB;
    if (rankA < rankB) {
      newRoot = rB;
      child = rA;
    }
    this.undoLog.push({ kind: 'set_parent', token: child, prevParent: this.parent.get(child) });
    this.parent.set(child, newRoot);
    if (rankA === rankB) {
      this.undoLog.push({ kind: 'set_rank', token: newRoot, prevRank: rankA });
      this.rank.set(newRoot, rankA + 1);
    }
    const mergedBound = bA ?? bB ?? null;
    this.undoLog.push({ kind: 'set_bound', root: newRoot, prevBound: this.bound.get(newRoot) });
    this.bound.set(newRoot, mergedBound);
    return { ok: true };
  }
}

/* =========================================================================
 * 4. Canonical Registry Normalization (100% Order-Independent)
 * ========================================================================= */

function normalizeAssumedAbi(rawSite, abiMap) {
  const abiId = rawSite.assumed_abi_id ?? rawSite.assumedAbiId ?? rawSite.assumed_abi?.abi_id ?? null;
  const fromMap = abiId ? abiMap.get(abiId) : null;
  const src = rawSite.assumed_abi ?? rawSite.assumedAbi ?? fromMap;
  if (!src || typeof src !== 'object') {
    throw new Error(`Call site "${rawSite.site_id}" missing assumed_abi (abi_id=${abiId})`);
  }
  const merged = fromMap ? { ...fromMap, ...src } : { ...src };
  return canonicalizeValue({
    abi_id: merged.abi_id ?? abiId ?? null,
    contract_id: merged.contract_id ?? null,
    spec_id: merged.spec_id ?? null,
    target_fabric: merged.target_fabric ? normalizeFabric(merged.target_fabric) : null,
    max_stack_bytes: merged.max_stack_bytes ?? null,
    clobbers: sortedUniqueStrings(merged.clobbers ?? merged.allowed_clobbers ?? []),
    step_grade: merged.step_grade === undefined ? null : merged.step_grade,
    caps: sortedUniqueStrings(merged.caps ?? []),
    oom_success_region: normalizeOomRegion(merged.oom_success_region),
    repr_id: merged.repr_id ?? null,
    generic_template: merged.generic_template ?? null,
    generic_depth: merged.generic_depth ?? 0,
  });
}

function normalizeImpl(rawImpl, abiMap, defaultCallOverhead) {
  const targetFabric = normalizeFabric(rawImpl.target_fabric ?? rawImpl.targetFabric ?? rawImpl.target);
  const tier = normalizeTier(rawImpl.tier ?? rawImpl.verification_tier ?? 'T1_NATIVE_BYTES');
  if (!tier) {
    throw new Error(`Invalid tier on impl ${rawImpl.impl_id ?? '<unnamed>'}: ${rawImpl.tier ?? rawImpl.verification_tier}`);
  }

  let reprId = rawImpl.repr_id ?? null;
  let reprSpec = rawImpl.repr_spec ?? null;
  if (reprSpec) {
    const computed = computeReprId(reprSpec);
    if (reprId !== null && reprId !== computed.repr_id) {
      throw new Error(`Impl ${rawImpl.impl_id} repr_id mismatch against repr_spec`);
    }
    reprId = computed.repr_id;
    reprSpec = computed.spec;
  }

  const rawSites = rawImpl.callee_assumptions ?? rawImpl.calleeAssumptions ?? [];
  const sites = rawSites.map((s) => ({
    site_id: String(s.site_id ?? s.siteId),
    assumed_abi_id: s.assumed_abi_id ?? s.assumedAbiId ?? s.assumed_abi?.abi_id ?? null,
    assumed_abi: normalizeAssumedAbi(s, abiMap),
    state_token: s.state_token ?? s.stateToken ?? null,
    call_overhead_bytes: s.call_overhead_bytes ?? s.callOverheadBytes ?? defaultCallOverhead,
  }));
  sites.sort((a, b) => cmpStr(a.site_id, b.site_id));

  // Verify no duplicate site_ids
  for (let i = 1; i < sites.length; i++) {
    if (sites[i - 1].site_id === sites[i].site_id) {
      throw new Error(`Duplicate site_id "${sites[i].site_id}" on impl ${rawImpl.impl_id}`);
    }
  }

  const baseObj = {
    abi_id: String(rawImpl.abi_id),
    contract_id: String(rawImpl.contract_id ?? rawImpl.abi_id),
    spec_id: String(rawImpl.spec_id),
    artifact_blake3: rawImpl.artifact_blake3 ?? null,
    target_fabric: targetFabric,
    tier,
    isa_required: sortedUniqueStrings(rawImpl.isa_required ?? rawImpl.isaRequired ?? []),
    checker_id: String(rawImpl.checker_id ?? rawImpl.checkerId ?? 'lean4.35+nanoda'),
    max_stack_bytes: rawImpl.max_stack_bytes ?? rawImpl.maxStackBytes ?? 0,
    frame_live_bytes: rawImpl.frame_live_bytes ?? rawImpl.frameLiveBytes ?? 0,
    clobbers: sortedUniqueStrings(rawImpl.clobbers ?? rawImpl.allowed_clobbers ?? []),
    step_grade: rawImpl.step_grade === undefined ? null : rawImpl.step_grade,
    caps: sortedUniqueStrings(rawImpl.caps ?? []),
    oom_success_region: normalizeOomRegion(rawImpl.oom_success_region),
    repr_id: reprId,
    repr_spec: reprSpec,
    rx_bytes: rawImpl.rx_bytes ?? rawImpl.rxBytes ?? 0,
    rx_page_ids: sortedUniqueStrings(rawImpl.rx_page_ids ?? rawImpl.rxPageIds ?? []),
    arena_bytes: rawImpl.arena_bytes ?? rawImpl.arenaBytes ?? 0,
    latency_score: rawImpl.latency_score ?? rawImpl.latencyScore ?? 0,
    callee_assumptions: sites,
    generic_template: rawImpl.generic_template ?? null,
    generic_depth: rawImpl.generic_depth ?? 0,
    label: rawImpl.label ?? null,
  };

  const implId =
    typeof rawImpl.impl_id === 'string' && rawImpl.impl_id.length > 0
      ? rawImpl.impl_id
      : blake3Domain(DOMAIN_IMPL_CERT, canonicalJson(baseObj));

  return {
    impl_id: implId,
    ...baseObj,
  };
}

export function canonicalizeRegistry(registrySnapshot, defaultCallOverhead = DEFAULT_CALL_OVERHEAD_BYTES) {
  if (!registrySnapshot || typeof registrySnapshot !== 'object') {
    throw new Error('registrySnapshot object is required');
  }
  const rawAbis = Array.isArray(registrySnapshot.abis)
    ? registrySnapshot.abis
    : Array.isArray(registrySnapshot.contracts)
      ? registrySnapshot.contracts
      : Object.values(registrySnapshot.abis ?? registrySnapshot.contracts ?? {});

  const abiMap = new Map();
  for (const rawAbi of rawAbis) {
    const id = String(rawAbi.abi_id);
    const norm = canonicalizeValue({
      abi_id: id,
      contract_id: String(rawAbi.contract_id ?? id),
      spec_id: String(rawAbi.spec_id),
      target_fabric: normalizeFabric(rawAbi.target_fabric ?? rawAbi.targetFabric ?? rawAbi.target ?? ''),
      max_stack_bytes: rawAbi.max_stack_bytes ?? rawAbi.maxStackBytes ?? 0,
      clobbers: sortedUniqueStrings(rawAbi.clobbers ?? rawAbi.allowed_clobbers ?? []),
      step_grade: rawAbi.step_grade === undefined ? null : rawAbi.step_grade,
      caps: sortedUniqueStrings(rawAbi.caps ?? []),
      oom_success_region: normalizeOomRegion(rawAbi.oom_success_region),
      repr_id: rawAbi.repr_id ?? null,
      generic_template: rawAbi.generic_template ?? null,
      generic_depth: rawAbi.generic_depth ?? 0,
    });
    abiMap.set(id, norm);
  }
  const abisSorted = Array.from(abiMap.values()).sort((a, b) => cmpStr(a.abi_id, b.abi_id));

  const rawImpls = Array.isArray(registrySnapshot.impls)
    ? registrySnapshot.impls
    : Object.values(registrySnapshot.impls ?? {});
  const implMap = new Map();
  for (const rawImpl of rawImpls) {
    const norm = normalizeImpl(rawImpl, abiMap, defaultCallOverhead);
    implMap.set(norm.impl_id, norm);
  }
  const implsSorted = Array.from(implMap.values()).sort((a, b) => cmpStr(a.impl_id, b.impl_id));

  const rawSubEdges = registrySnapshot.subsumptionEdges ?? registrySnapshot.subsumption_edges ?? [];
  const subEdgeSet = new Set();
  const subEdgesSorted = [];
  for (const e of rawSubEdges) {
    const fromAbi = String(e.from_abi_id ?? e.from ?? e.c_new);
    const toAbi = String(e.to_abi_id ?? e.to ?? e.c_old);
    const key = `${fromAbi}=>${toAbi}`;
    if (!subEdgeSet.has(key)) {
      subEdgeSet.add(key);
      subEdgesSorted.push({ from_abi_id: fromAbi, to_abi_id: toAbi });
    }
  }
  subEdgesSorted.sort((a, b) => cmpStr(a.from_abi_id, b.from_abi_id) || cmpStr(a.to_abi_id, b.to_abi_id));

  const rawAliases = registrySnapshot.stateTokenAliases ?? registrySnapshot.state_token_aliases ?? [];
  const aliasSet = new Set();
  const aliasesSorted = [];
  for (const pair of rawAliases) {
    const [x, y] = Array.isArray(pair) ? pair : [pair.a, pair.b];
    const [a, b] = cmpStr(String(x), String(y)) <= 0 ? [String(x), String(y)] : [String(y), String(x)];
    const key = `${a}==${b}`;
    if (a !== b && !aliasSet.has(key)) {
      aliasSet.add(key);
      aliasesSorted.push([a, b]);
    }
  }
  aliasesSorted.sort((p, q) => cmpStr(p[0], q[0]) || cmpStr(p[1], q[1]));

  const hashPayload = canonicalizeValue({
    abis: abisSorted,
    impls: implsSorted,
    subsumption_edges: subEdgesSorted,
    state_token_aliases: aliasesSorted,
  });
  const registry_root = blake3Domain(DOMAIN_REGISTRY_ROOT, JSON.stringify(hashPayload));

  return {
    abis: abisSorted,
    abiMap,
    impls: implsSorted,
    implMap,
    subsumptionEdges: subEdgesSorted,
    subsumptionSet: subEdgeSet,
    stateTokenAliases: aliasesSorted,
    genericExpander: typeof registrySnapshot.genericExpander === 'function' ? registrySnapshot.genericExpander : null,
    registry_root,
  };
}

/* =========================================================================
 * 5. Built-in Independent Validator: `checkLocked` (C1–C4, C6–C7) & `authorizeNow` (C5)
 * ========================================================================= */

function computeRxUsage(nodes, rxPageSize) {
  const distinctPages = new Set();
  let unpagedRxBytes = 0;
  let totalDistinctRxBytes = 0;
  for (const n of nodes) {
    const rxBytes = n.rx_bytes ?? 0;
    totalDistinctRxBytes += rxBytes;
    const pages = n.rx_pages ?? n.rx_page_ids ?? [];
    if (pages.length > 0) {
      for (const p of pages) distinctPages.add(canonicalPageId(p));
    } else {
      unpagedRxBytes += rxBytes;
    }
  }
  const unpagedPages = unpagedRxBytes === 0 ? 0 : Math.ceil(unpagedRxBytes / rxPageSize);
  return {
    distinct_rx_page_ids: Array.from(distinctPages).sort((a, b) => a - b),
    distinct_rx_pages: distinctPages.size + unpagedPages,
    total_distinct_rx_bytes: totalDistinctRxBytes,
  };
}

/**
 * Independent structural & proof-level linkset checker (Unified D1/D2 Rules C1–C4, C6–C7 + hash integrity).
 * Mirrors `crates/noble-pcc/src/linkset.rs:check_locked` 1:1 (exact same schema, hash, and E_LINKSET_* codes!).
 * Does NOT depend on live policy epochs or revocations (those live strictly in `authorizeNow`).
 */
export function checkLocked(manifest) {
  const fail = (code, message, detail = {}) => ({
    ok: false,
    code,
    message,
    detail: canonicalizeValue(detail),
  });

  if (!manifest || typeof manifest !== 'object') {
    return fail('E_LINKSET_SCHEMA', 'Manifest must be an object');
  }
  if (manifest.schema !== DOMAIN_LINKSET) {
    return fail('E_LINKSET_SCHEMA', `Expected schema ${DOMAIN_LINKSET}, got ${manifest.schema}`);
  }
  if (
    manifest.policy_epoch !== undefined ||
    manifest.revocations !== undefined ||
    manifest.revoked_certs !== undefined ||
    manifest.revoked_impls !== undefined
  ) {
    return fail(
      'E_LINKSET_SCHEMA',
      'Immutable linkset manifest must NOT contain live policy_epoch or revocations',
    );
  }
  const rxPageSize = manifest.rx_page_size ?? DEFAULT_RX_PAGE_SIZE;
  if (!Number.isInteger(rxPageSize) || rxPageSize <= 0) {
    return fail('E_LINKSET_SCHEMA', `Invalid rx_page_size: ${rxPageSize}`);
  }

  // Hash integrity check
  const { linkset_blake3: expectedHash } = computeLinksetBlake3(manifest);
  if (manifest.linkset_blake3 !== undefined && manifest.linkset_blake3 !== null) {
    if (manifest.linkset_blake3 !== expectedHash) {
      return fail('E_LINKSET_HASH_MISMATCH', 'Manifest linkset_blake3 does not match canonical payload', {
        declared: manifest.linkset_blake3,
        expected: expectedHash,
      });
    }
  }

  const { nodes, edges, root_idx } = manifest;
  if (!Array.isArray(nodes) || !Array.isArray(edges)) {
    return fail('E_LINKSET_SCHEMA', 'Manifest missing nodes or edges arrays');
  }

  // Verify embedded repr_descriptor integrity against repr_id
  for (let i = 0; i < nodes.length; i++) {
    const n = nodes[i];
    if (n?.repr_descriptor) {
      const recomputed = computeReprId(n.repr_descriptor).repr_id;
      if (recomputed !== n.repr_id) {
        return fail('E_LINKSET_REPR_HASH_MISMATCH', `Node[${i}] (${n.impl_id}) repr_id does not match repr_descriptor`, {
          node_idx: i,
          impl_id: n.impl_id,
          declared_repr_id: n.repr_id ?? null,
          expected_repr_id: recomputed,
        });
      }
    }
  }

  // --- Rule C7: Canonicalization (strictly sorted, duplicate-free nodes, edges, sites, sets) ---
  for (let i = 0; i < nodes.length; i++) {
    const n = nodes[i];
    if (!n || typeof n.impl_id !== 'string' || n.impl_id.length === 0) {
      return fail('E_LINKSET_SCHEMA', `Invalid node at index ${i}`);
    }
    if (i > 0 && !(nodes[i - 1].impl_id < n.impl_id)) {
      return fail('E_LINKSET_UNSORTED_NODES', `Nodes not strictly sorted/unique by impl_id at index ${i}`, {
        prev_impl_id: nodes[i - 1].impl_id,
        impl_id: n.impl_id,
      });
    }
  }

  for (let i = 0; i < edges.length; i++) {
    const e = edges[i];
    if (
      !e ||
      !Number.isInteger(e.caller_idx) ||
      !Number.isInteger(e.site_id) ||
      !Number.isInteger(e.callee_idx)
    ) {
      return fail('E_LINKSET_SCHEMA', `Invalid edge at index ${i}`);
    }
    if (i > 0) {
      const prev = edges[i - 1];
      const cmp = prev.caller_idx - e.caller_idx || prev.site_id - e.site_id;
      if (!(cmp < 0)) {
        return fail('E_LINKSET_UNSORTED_EDGES', `Edges not strictly sorted/unique at index ${i}`, {
          prev_edge: prev,
          edge: e,
        });
      }
    }
  }

  for (let i = 0; i < nodes.length; i++) {
    const n = nodes[i];
    const sites = n.callee_assumptions ?? [];
    if (!Array.isArray(sites)) {
      return fail('E_LINKSET_SCHEMA', `Invalid callee_assumptions on node ${n.impl_id}`);
    }
    for (let j = 0; j < sites.length; j++) {
      if (!Number.isInteger(sites[j].site_id) || sites[j].site_id < 0) {
        return fail('E_LINKSET_SCHEMA', `Invalid site_id on node ${n.impl_id}`);
      }
      if (j > 0 && !(sites[j - 1].site_id < sites[j].site_id)) {
        return fail('E_LINKSET_UNSORTED_SITES', `callee_assumptions not strictly sorted on node ${n.impl_id}`, {
          impl_id: n.impl_id,
          site_id: sites[j].site_id,
        });
      }
    }
    if (
      !isStrictlySortedUniqueStrings(n.clobbers ?? []) ||
      !isStrictlySortedUniqueStrings(n.caps ?? []) ||
      !isStrictlySortedUniqueStrings(n.isa_required ?? []) ||
      !isStrictlySortedUniqueU64(n.rx_pages ?? [])
    ) {
      return fail('E_LINKSET_NON_CANONICAL', `Unsorted or duplicate set field on node ${n.impl_id}`, {
        impl_id: n.impl_id,
      });
    }
    for (const site of sites) {
      if (
        !isStrictlySortedUniqueStrings(site.allowed_clobbers ?? []) ||
        !isStrictlySortedUniqueStrings(site.caps ?? [])
      ) {
        return fail('E_LINKSET_NON_CANONICAL', `Unsorted allowed_clobbers/caps on node ${n.impl_id} site ${site.site_id}`, {
          impl_id: n.impl_id,
          site_id: site.site_id,
        });
      }
    }
  }

  // --- Rule C1a: Root bounds & 1-to-1 site-to-edge closure ---
  if (nodes.length === 0 || !Number.isInteger(root_idx) || root_idx < 0 || root_idx >= nodes.length) {
    return fail('E_LINKSET_INVALID_ROOT', `root_idx ${root_idx} out of range for ${nodes.length} nodes`);
  }

  const edgeBySite = new Map();
  const adj = Array.from({ length: nodes.length }, () => []);
  for (const e of edges) {
    if (e.caller_idx < 0 || e.caller_idx >= nodes.length || e.callee_idx < 0 || e.callee_idx >= nodes.length) {
      return fail('E_LINKSET_DANGLING_EDGE', `Edge references out-of-range node index`);
    }
    const caller = nodes[e.caller_idx];
    if (!(caller.callee_assumptions ?? []).some((s) => s.site_id === e.site_id)) {
      return fail('E_LINKSET_DANGLING_EDGE', `Edge (${e.caller_idx}, site=${e.site_id}) has no matching call site`);
    }
    const key = `${e.caller_idx}::${e.site_id}`;
    if (edgeBySite.has(key)) {
      return fail('E_LINKSET_UNSORTED_EDGES', `Duplicate edge for ${key}`);
    }
    edgeBySite.set(key, e);
    adj[e.caller_idx].push(e.callee_idx);
  }

  for (let u = 0; u < nodes.length; u++) {
    for (const s of nodes[u].callee_assumptions ?? []) {
      const key = `${u}::${s.site_id}`;
      if (!edgeBySite.has(key)) {
        return fail('E_LINKSET_UNBOUND_SITE', `Node[${u}] (${nodes[u].impl_id}) site ${s.site_id} has no outgoing edge`);
      }
    }
  }

  // --- Rule C1b: Exact reachability from root_idx ---
  const visited = new Array(nodes.length).fill(false);
  visited[root_idx] = true;
  const queue = [root_idx];
  while (queue.length > 0) {
    const u = queue.shift();
    for (const v of adj[u]) {
      if (!visited[v]) {
        visited[v] = true;
        queue.push(v);
      }
    }
  }
  for (let i = 0; i < visited.length; i++) {
    if (!visited[i]) {
      return fail('E_LINKSET_UNREACHABLE_NODE', `Node[${i}] (${nodes[i].impl_id}) is unreachable from root_idx ${root_idx}`, {
        unreachable_idx: i,
        impl_id: nodes[i].impl_id,
      });
    }
  }

  // --- Rules C2 (Subsumption + Caller/Callee Fabric), C3 (Strict Rank), C4 (Stateful Coherence) ---
  const uf = new ReprUnionFind();
  for (const pair of manifest.state_token_aliases ?? []) {
    if (Array.isArray(pair) && pair.length === 2) {
      uf.union(pair[0], pair[1]);
    }
  }

  for (const e of edges) {
    const caller = nodes[e.caller_idx];
    const callee = nodes[e.callee_idx];
    const assumed = caller.callee_assumptions.find((s) => s.site_id === e.site_id);

    // C3: Strict rank acyclicity
    if (!Number.isInteger(caller.rank) || !Number.isInteger(callee.rank) || callee.rank >= caller.rank) {
      return fail('E_LINKSET_CYCLE', `Strict rank violated on edge ${caller.impl_id} (rank ${caller.rank}) -> ${callee.impl_id} (rank ${callee.rank})`, {
        caller_impl_id: caller.impl_id,
        caller_rank: caller.rank,
        callee_impl_id: callee.impl_id,
        callee_rank: callee.rank,
        site_id: e.site_id,
      });
    }

    // C2: Edge subsumption + caller/callee fabric + delegated caps
    const sub = checkEdgeSubsumption(callee, assumed, caller);
    if (!sub.ok) {
      return fail(sub.code, `Edge ${caller.impl_id}[site ${e.site_id}] -> ${callee.impl_id}: ${sub.reason}`, {
        caller_impl_id: caller.impl_id,
        site_id: e.site_id,
        callee_impl_id: callee.impl_id,
        ...(sub.detail ?? {}),
      });
    }

    // C4: Stateful coherence (`repr_id`)
    if (e.state_token !== undefined && e.state_token !== null) {
      const bindRes = uf.bindRepr(e.state_token, callee.repr_id ?? null, {
        caller_impl_id: caller.impl_id,
        site_id: e.site_id,
        callee_impl_id: callee.impl_id,
        repr_id: callee.repr_id ?? null,
        repr_spec: callee.repr_descriptor ?? null,
      });
      if (!bindRes.ok) {
        return fail('E_LINKSET_REPR_MISMATCH', `Stateful coherence violation on StateOrigin ${e.state_token} (${bindRes.reason})`, bindRes);
      }
    }
  }

  // --- Rule C6: Resource Sums (Instances, Distinct RX Pages/Bytes, Heap Arenas, Peak Stack) ---
  if (nodes.length > manifest.max_instances) {
    return fail('E_LINKSET_INSTANCE_LIMIT_EXCEEDED', `Node count ${nodes.length} exceeds max_instances ${manifest.max_instances}`);
  }

  const rxUsage = computeRxUsage(nodes, rxPageSize);
  if (rxUsage.distinct_rx_pages > manifest.rx_page_budget) {
    return fail('E_LINKSET_RX_BUDGET_EXCEEDED', `Distinct RX pages ${rxUsage.distinct_rx_pages} exceeds rx_page_budget ${manifest.rx_page_budget}`, {
      ...rxUsage,
      rx_page_budget: manifest.rx_page_budget,
    });
  }
  if (
    manifest.rx_byte_budget !== undefined &&
    manifest.rx_byte_budget !== null &&
    rxUsage.total_distinct_rx_bytes > manifest.rx_byte_budget
  ) {
    return fail('E_LINKSET_RX_BUDGET_EXCEEDED', `Total RX bytes ${rxUsage.total_distinct_rx_bytes} exceeds rx_byte_budget ${manifest.rx_byte_budget}`, {
      ...rxUsage,
      rx_byte_budget: manifest.rx_byte_budget,
    });
  }

  let totalArenaBytes = 0;
  for (const n of nodes) totalArenaBytes += n.arena_bytes ?? 0;
  if (totalArenaBytes > manifest.heap_budget) {
    return fail('E_LINKSET_HEAP_BUDGET_EXCEEDED', `Total arena bytes ${totalArenaBytes} exceeds heap_budget ${manifest.heap_budget}`, {
      total_arena_bytes: totalArenaBytes,
      heap_budget: manifest.heap_budget,
    });
  }

  // Bottom-up exact DAG peak stack in ascending rank order (nested calls add; siblings take max!)
  const order = Array.from({ length: nodes.length }, (_, i) => i).sort((a, b) => nodes[a].rank - nodes[b].rank);
  const peakStack = new Array(nodes.length).fill(0);
  for (const uIdx of order) {
    const node = nodes[uIdx];
    let peak = node.live_stack_bytes ?? 0;
    for (const site of node.callee_assumptions ?? []) {
      const edge = edgeBySite.get(`${uIdx}::${site.site_id}`);
      const callTotal = (site.caller_live_stack ?? 0) + (site.call_overhead ?? 0) + peakStack[edge.callee_idx];
      if (callTotal > peak) peak = callTotal;
    }
    if (peak > node.max_stack_bytes) {
      return fail('E_LINKSET_STACK_EXCEEDED', `Node ${node.impl_id} peak stack ${peak} B exceeds max_stack_bytes ${node.max_stack_bytes} B`, {
        impl_id: node.impl_id,
        peak_stack: peak,
        max_stack_bytes: node.max_stack_bytes,
      });
    }
    peakStack[uIdx] = peak;
  }

  const rootPeakStack = peakStack[root_idx];
  const rootNode = nodes[root_idx];
  const rootMaxStack =
    manifest.root_max_stack_bytes !== undefined && manifest.root_max_stack_bytes !== null
      ? Math.min(manifest.root_max_stack_bytes, rootNode.max_stack_bytes)
      : rootNode.max_stack_bytes;
  if (rootPeakStack > rootMaxStack) {
    return fail('E_LINKSET_STACK_EXCEEDED', `Root peak stack ${rootPeakStack} B exceeds root max_stack_bytes ${rootMaxStack} B`, {
      root_idx,
      root_peak_stack: rootPeakStack,
      root_max_stack_bytes: rootMaxStack,
    });
  }

  return {
    ok: true,
    linkset_blake3: expectedHash,
    metrics: {
      node_count: nodes.length,
      edge_count: edges.length,
      root_rank: rootNode.rank,
      root_peak_stack: rootPeakStack,
      distinct_rx_pages: rxUsage.distinct_rx_pages,
      total_distinct_rx_bytes: rxUsage.total_distinct_rx_bytes,
      total_arena_bytes: totalArenaBytes,
    },
  };
}

/**
 * Independent live admission checker (Unified D1/D2 Rule C5).
 * Mirrors `crates/noble-pcc/src/linkset.rs:authorize_now` 1:1 (exact same `policy_blake3` & error codes!).
 * Strictly separated from `checkLocked` so revocations, banned checkers, allowed tiers,
 * and hardware ISA profiles NEVER mutate the historical `linkset_blake3`!
 */
export function authorizeNow(manifest, livePolicy, targetProfile = null) {
  const fail = (code, message, detail = {}) => ({
    ok: false,
    code,
    message,
    linkset_blake3: manifest?.linkset_blake3 ?? null,
    detail: canonicalizeValue(detail),
  });

  const locked = checkLocked(manifest);
  if (!locked.ok) {
    return fail(locked.code, locked.message, locked.detail);
  }

  const admitPol = toAdmitPolicyJson(livePolicy, targetProfile);
  const allowedTiersSet = new Set(admitPol.allowed_tiers);
  const bannedCheckersSet = new Set(admitPol.banned_checkers);
  const revokedImplsSet = new Set(admitPol.revoked_impls);
  const profIsaSet = new Set(admitPol.isa_profile);

  if (targetProfile) {
    const prof = normalizeTargetProfile(targetProfile);
    const rootFabric = normalizeFabric(manifest.nodes[manifest.root_idx].target_fabric);
    if (rootFabric !== prof.fabric) {
      return fail(
        'E_LINKSET_CROSS_FABRIC_CALL',
        `Manifest fabric "${rootFabric}" incompatible with target profile "${prof.fabric}"`,
        { manifest_fabric: rootFabric, profile_fabric: prof.fabric },
      );
    }
  }

  for (const n of manifest.nodes) {
    const tier = normalizeTier(n.tier);
    if (!tier || !allowedTiersSet.has(tier)) {
      return fail(
        'E_LINKSET_TIER_DISALLOWED',
        `Node ${n.impl_id} tier "${n.tier}" disallowed by policy (allowed: ${admitPol.allowed_tiers.join(', ')})`,
        { impl_id: n.impl_id, tier: n.tier, allowed_tiers: admitPol.allowed_tiers },
      );
    }
    if (bannedCheckersSet.has(n.checker_id)) {
      return fail(
        'E_LINKSET_BANNED_CHECKER',
        `Node ${n.impl_id} checker_id "${n.checker_id}" is banned under live policy`,
        { impl_id: n.impl_id, checker_id: n.checker_id },
      );
    }
    if (revokedImplsSet.has(n.impl_id)) {
      return fail(
        'E_LINKSET_REVOKED_CERT',
        `Node ${n.impl_id} impl_id is revoked under live policy`,
        { impl_id: n.impl_id },
      );
    }
    const missingIsa = (n.isa_required ?? []).filter((f) => !profIsaSet.has(f));
    if (missingIsa.length > 0) {
      return fail(
        'E_LINKSET_ISA_UNSUPPORTED',
        `Node ${n.impl_id} requires ISA feature(s) absent from target profile: ${missingIsa.join(', ')}`,
        { impl_id: n.impl_id, missing_isa: missingIsa, profile_isa: admitPol.isa_profile },
      );
    }
  }

  const policy_blake3 = computePolicyBlake3(admitPol);
  return {
    ok: true,
    status: 'structural_policy_ok',
    structural_policy_ok: true,
    admitted: false,
    certificate_bundles_verified: false,
    linkset_blake3: locked.linkset_blake3,
    policy_blake3,
    policy_id: policy_blake3,
    admit_policy: admitPol,
    admitted_nodes: manifest.nodes.length,
  };
}

/* =========================================================================
 * 6. Untrusted Deterministic AND-OR Linkset Solver
 * ========================================================================= */

function compareImplsByPolicy(a, b, pol) {
  if (pol.objective === 'smallest') {
    return (
      (a.rx_bytes - b.rx_bytes) ||
      (a.rx_page_ids.length - b.rx_page_ids.length) ||
      (a.arena_bytes - b.arena_bytes) ||
      ((a.step_grade ?? Number.MAX_SAFE_INTEGER) - (b.step_grade ?? Number.MAX_SAFE_INTEGER)) ||
      (a.max_stack_bytes - b.max_stack_bytes) ||
      cmpStr(a.impl_id, b.impl_id)
    );
  }
  if (pol.objective === 'min_stack') {
    return (
      (a.max_stack_bytes - b.max_stack_bytes) ||
      ((a.step_grade ?? Number.MAX_SAFE_INTEGER) - (b.step_grade ?? Number.MAX_SAFE_INTEGER)) ||
      (a.rx_bytes - b.rx_bytes) ||
      cmpStr(a.impl_id, b.impl_id)
    );
  }
  if (pol.objective === 'preferred') {
    const idxA = pol.preferredImplOrder.indexOf(a.impl_id);
    const idxB = pol.preferredImplOrder.indexOf(b.impl_id);
    const rA = idxA === -1 ? Number.MAX_SAFE_INTEGER : idxA;
    const rB = idxB === -1 ? Number.MAX_SAFE_INTEGER : idxB;
    return (
      (rA - rB) ||
      ((a.step_grade ?? Number.MAX_SAFE_INTEGER) - (b.step_grade ?? Number.MAX_SAFE_INTEGER)) ||
      (a.latency_score - b.latency_score) ||
      (a.rx_bytes - b.rx_bytes) ||
      cmpStr(a.impl_id, b.impl_id)
    );
  }
  // Default 'fastest': lower step_grade, lower latency_score, smaller rx_bytes, smaller stack, BLAKE3 tie-break
  return (
    ((a.step_grade ?? Number.MAX_SAFE_INTEGER) - (b.step_grade ?? Number.MAX_SAFE_INTEGER)) ||
    (a.latency_score - b.latency_score) ||
    (a.rx_bytes - b.rx_bytes) ||
    (a.max_stack_bytes - b.max_stack_bytes) ||
    cmpStr(a.impl_id, b.impl_id)
  );
}

function checkAdmissionForImpl(impl, pol, prof, profIsaSet) {
  if (impl.target_fabric !== prof.fabric) {
    return { ok: false, code: 'E_LINKSET_CROSS_FABRIC_CALL', reason: `fabric ${impl.target_fabric} != ${prof.fabric}` };
  }
  if (!pol.allowedTiersSet.has(impl.tier)) {
    return { ok: false, code: 'E_LINKSET_TIER_DISALLOWED', reason: `tier ${impl.tier} disallowed` };
  }
  if (pol.bannedCheckersSet.has(impl.checker_id)) {
    return { ok: false, code: 'E_LINKSET_BANNED_CHECKER', reason: `checker ${impl.checker_id} banned` };
  }
  if (pol.revokedCertsSet.has(impl.impl_id)) {
    return { ok: false, code: 'E_LINKSET_REVOKED_CERT', reason: `impl ${impl.impl_id} revoked` };
  }
  const missingIsa = impl.isa_required.filter((f) => !profIsaSet.has(f));
  if (missingIsa.length > 0) {
    return {
      ok: false,
      code: 'E_LINKSET_ISA_UNSUPPORTED',
      reason: `missing ISA: ${missingIsa.join(', ')}`,
      missing_isa: missingIsa,
    };
  }
  return { ok: true };
}

function getPinForSlot(pins, keys) {
  if (!pins || typeof pins !== 'object') return null;
  for (const k of keys) {
    if (k && typeof pins[k] === 'string' && pins[k].length > 0) {
      return pins[k];
    }
  }
  return null;
}

/**
 * Solve a single-fabric AND-OR linkset dependency graph deterministically.
 */
export function solveLinkset({
  rootAbiId,
  registrySnapshot,
  targetProfile,
  policy = {},
  subsumptionEdges = null,
}) {
  const pol = normalizePolicy(policy);
  const prof = normalizeTargetProfile(targetProfile);
  const profIsaSet = new Set(prof.isa_features);

  const mergedSnapshot = subsumptionEdges
    ? {
        ...registrySnapshot,
        subsumptionEdges: [
          ...(registrySnapshot.subsumptionEdges ?? registrySnapshot.subsumption_edges ?? []),
          ...subsumptionEdges,
        ],
      }
    : registrySnapshot;

  const reg = canonicalizeRegistry(mergedSnapshot, pol.callOverheadBytes);
  const policyId = computePolicyId(policy, targetProfile);

  // Ensure root ABI exists (or synthesize from dynamic genericExpander if available)
  let rootAbi = reg.abiMap.get(rootAbiId);
  if (!rootAbi && reg.genericExpander) {
    const expanded = reg.genericExpander(rootAbiId, reg);
    if (expanded?.abi) {
      reg.abiMap.set(rootAbiId, expanded.abi);
      rootAbi = expanded.abi;
    }
    if (Array.isArray(expanded?.impls)) {
      for (const rawImpl of expanded.impls) {
        const norm = normalizeImpl(rawImpl, reg.abiMap, pol.callOverheadBytes);
        if (!reg.implMap.has(norm.impl_id)) {
          reg.implMap.set(norm.impl_id, norm);
          reg.impls.push(norm);
        }
      }
      reg.impls.sort((a, b) => cmpStr(a.impl_id, b.impl_id));
    }
  }
  if (!rootAbi) {
    return {
      ok: false,
      status: 'UNSAT',
      code: 'E_LINKSET_SCHEMA_INVALID',
      message: `Root ABI "${rootAbiId}" not found in registrySnapshot`,
      registry_root: reg.registry_root,
      policy_id: policyId,
    };
  }

  if (rootAbi.target_fabric && rootAbi.target_fabric !== prof.fabric) {
    return {
      ok: false,
      status: 'UNSAT',
      code: 'E_LINKSET_CROSS_FABRIC_CALL',
      message: `Root ABI "${rootAbiId}" fabric "${rootAbi.target_fabric}" != target profile "${prof.fabric}"`,
      registry_root: reg.registry_root,
      policy_id: policyId,
    };
  }

  // --- Phase 1: C5 Pre-Filter (recording exact rejection reasons for diagnostics) ---
  const admittedImpls = [];
  const rejectedByC5 = new Map(); // impl_id -> rejection
  for (const impl of reg.impls) {
    const adm = checkAdmissionForImpl(impl, pol, prof, profIsaSet);
    if (adm.ok) {
      admittedImpls.push(impl);
    } else {
      rejectedByC5.set(impl.impl_id, adm);
    }
  }

  // Helper to dynamically expand a generic ABI if genericExpander is configured
  const expandedGenericAbis = new Set();
  function maybeExpandGeneric(abiId) {
    if (!reg.genericExpander || !abiId || expandedGenericAbis.has(abiId)) return;
    expandedGenericAbis.add(abiId);
    const expanded = reg.genericExpander(abiId, reg);
    if (!expanded) return;
    if (expanded.abi && !reg.abiMap.has(expanded.abi.abi_id)) {
      reg.abiMap.set(expanded.abi.abi_id, expanded.abi);
    }
    if (Array.isArray(expanded.impls)) {
      for (const rawImpl of expanded.impls) {
        const norm = normalizeImpl(rawImpl, reg.abiMap, pol.callOverheadBytes);
        if (!reg.implMap.has(norm.impl_id)) {
          reg.implMap.set(norm.impl_id, norm);
          reg.impls.push(norm);
          const adm = checkAdmissionForImpl(norm, pol, prof, profIsaSet);
          if (adm.ok) {
            admittedImpls.push(norm);
          } else {
            rejectedByC5.set(norm.impl_id, adm);
          }
        }
      }
      admittedImpls.sort((a, b) => cmpStr(a.impl_id, b.impl_id));
    }
  }

  // Helper to get admissible C2-compatible candidates for an assumed ABI at a call site (or root)
  const siteCandidateCache = new Map();
  function getCandidatesForAssumed(assumedAbi, caller, siteId) {
    if (assumedAbi.abi_id) maybeExpandGeneric(assumedAbi.abi_id);
    const cacheKey = `${caller ? caller.impl_id : 'ROOT'}::${siteId ?? 'ROOT'}::${canonicalJson(assumedAbi)}`;
    if (!reg.genericExpander && siteCandidateCache.has(cacheKey)) {
      return siteCandidateCache.get(cacheKey);
    }

    const pinImplId = getPinForSlot(pol.pins, [
      siteId ? `${caller?.impl_id}::${siteId}` : null,
      siteId,
      assumedAbi.abi_id,
      assumedAbi.contract_id,
      assumedAbi.spec_id,
    ]);

    const cands = [];
    const rejectReasons = [];

    if (caller && assumedAbi.target_fabric && assumedAbi.target_fabric !== caller.target_fabric) {
      rejectReasons.push({
        impl_id: null,
        code: 'E_LINKSET_CROSS_FABRIC_CALL',
        reason: `Call site "${siteId}" targets fabric "${assumedAbi.target_fabric}" from caller fabric "${caller.target_fabric}"`,
      });
      const res = { candidates: cands, rejectReasons };
      if (!reg.genericExpander) siteCandidateCache.set(cacheKey, res);
      return res;
    }

    for (const impl of admittedImpls) {
      if (pinImplId && impl.impl_id !== pinImplId) continue;
      // Optional explicit subsumption gate
      if (pol.requireExplicitSubsumption && assumedAbi.abi_id && impl.abi_id !== assumedAbi.abi_id) {
        if (!reg.subsumptionSet.has(`${impl.abi_id}=>${assumedAbi.abi_id}`)) continue;
      }
      // If assumed specifies an exact abi_id AND no spec_id match, still check spec_id via C2
      const sub = checkEdgeSubsumption(impl, assumedAbi, caller);
      if (sub.ok) {
        cands.push({ impl, subsumption_blake3: sub.subsumption_blake3 });
      } else if (impl.spec_id === assumedAbi.spec_id || (assumedAbi.abi_id && impl.abi_id === assumedAbi.abi_id)) {
        rejectReasons.push({ impl_id: impl.impl_id, code: sub.code, reason: sub.reason });
      }
    }

    // If zero admitted candidates matched, inspect C5-rejected impls with same spec_id/abi_id for exact cause!
    if (cands.length === 0) {
      for (const impl of reg.impls) {
        const rej = rejectedByC5.get(impl.impl_id);
        if (!rej) continue;
        if (
          impl.spec_id === assumedAbi.spec_id ||
          (assumedAbi.abi_id && impl.abi_id === assumedAbi.abi_id)
        ) {
          rejectReasons.push({ impl_id: impl.impl_id, code: rej.code, reason: rej.reason });
        }
      }
    }

    cands.sort((a, b) => compareImplsByPolicy(a.impl, b.impl, pol));
    const res = { candidates: cands, rejectReasons };
    if (!reg.genericExpander) siteCandidateCache.set(cacheKey, res);
    return res;
  }

  // --- Phase 2: Memoized Acyclicity & Min-Stack DP Prepass (for static registries without dynamic expander) ---
  const hasAcyclicCompletion = new Set();
  const minPossibleStack = new Map();
  if (!reg.genericExpander) {
    // 2a. Acyclic completion fixed-point (distinguishes pure cycles from stack infeasibility!)
    for (const impl of admittedImpls) {
      if (impl.callee_assumptions.length === 0) {
        hasAcyclicCompletion.add(impl.impl_id);
      }
    }
    let acChanged = true;
    let acIter = 0;
    while (acChanged && acIter < admittedImpls.length + 2) {
      acChanged = false;
      acIter++;
      for (const impl of admittedImpls) {
        if (hasAcyclicCompletion.has(impl.impl_id)) continue;
        let allOk = true;
        for (const site of impl.callee_assumptions) {
          const { candidates } = getCandidatesForAssumed(site.assumed_abi, impl, site.site_id);
          let hasOne = false;
          for (const { impl: cand } of candidates) {
            if (cand.impl_id !== impl.impl_id && hasAcyclicCompletion.has(cand.impl_id)) {
              hasOne = true;
              break;
            }
          }
          if (!hasOne) {
            allOk = false;
            break;
          }
        }
        if (allOk) {
          hasAcyclicCompletion.add(impl.impl_id);
          acChanged = true;
        }
      }
    }

    // 2b. Min-stack DP fixed-point
    for (const impl of admittedImpls) {
      if (impl.callee_assumptions.length === 0) {
        const leafPeak = Math.max(impl.frame_live_bytes, impl.max_stack_bytes);
        if (leafPeak <= impl.max_stack_bytes) {
          minPossibleStack.set(impl.impl_id, leafPeak);
        }
      }
    }
    let changed = true;
    let iter = 0;
    const maxIter = admittedImpls.length + 2;
    while (changed && iter < maxIter) {
      changed = false;
      iter++;
      for (const impl of admittedImpls) {
        if (impl.callee_assumptions.length === 0) continue;
        let peak = impl.frame_live_bytes;
        let allSitesHaveBound = true;
        for (const site of impl.callee_assumptions) {
          const { candidates } = getCandidatesForAssumed(site.assumed_abi, impl, site.site_id);
          let bestCalleeStack = Infinity;
          for (const { impl: cand } of candidates) {
            if (cand.impl_id === impl.impl_id) continue; // immediate self-cycle
            const cs = minPossibleStack.get(cand.impl_id);
            if (cs !== undefined && cs < bestCalleeStack) {
              bestCalleeStack = cs;
            }
          }
          if (bestCalleeStack === Infinity) {
            allSitesHaveBound = false;
            break;
          }
          const depth = impl.frame_live_bytes + site.call_overhead_bytes + bestCalleeStack;
          if (depth > peak) peak = depth;
        }
        if (allSitesHaveBound && peak <= impl.max_stack_bytes) {
          const prev = minPossibleStack.get(impl.impl_id);
          if (prev === undefined || peak < prev) {
            minPossibleStack.set(impl.impl_id, peak);
            changed = true;
          }
        }
      }
    }
  }

  // --- Phase 3: Capped Branch-and-Bound AND-OR Search ---
  const rootCandidatesInfo = getCandidatesForAssumed(rootAbi, null, null);
  if (rootCandidatesInfo.candidates.length === 0) {
    const primaryCode = rootCandidatesInfo.rejectReasons[0]?.code ?? 'E_LINKSET_UNSAT';
    return {
      ok: false,
      status: 'UNSAT',
      code: primaryCode,
      message: `No admissible implementation satisfies root ABI "${rootAbiId}"`,
      registry_root: reg.registry_root,
      policy_id: policyId,
      conflict_witness: {
        slot: rootAbiId,
        reject_reasons: rootCandidatesInfo.rejectReasons,
      },
    };
  }

  const stats = {
    steps_used: 0,
    search_budget_steps: pol.searchBudgetSteps,
    pruned_rx: 0,
    pruned_heap: 0,
    pruned_stack: 0,
    pruned_cycle: 0,
    pruned_coherence: 0,
    pruned_expansion: 0,
    pruned_no_candidates: 0,
  };

  let budgetExhausted = false;
  let lastConflictWitness = null;
  let lastCoherenceConflict = null;
  let lastExpansionConflict = null;
  let lastSiteRejectCode = null;
  let foundSolution = null;

  // Search state
  const selectedNodes = new Map(); // impl_id -> impl
  const boundEdges = new Map(); // `${callerId}::${siteId}` -> { caller_id, site_id, callee_id, state_token, subsumption_blake3, call_overhead_bytes }
  const outAdj = new Map(); // caller_id -> Set(callee_id)
  const uf = new ReprUnionFind();
  for (const [tA, tB] of reg.stateTokenAliases) {
    uf.union(tA, tB);
  }

  // Helper: check if `targetId` is reachable from `startId` in current `outAdj`
  function isReachable(startId, targetId) {
    if (startId === targetId) return true;
    const visited = new Set([startId]);
    const stack = [startId];
    while (stack.length > 0) {
      const u = stack.pop();
      const nexts = outAdj.get(u);
      if (!nexts) continue;
      for (const v of nexts) {
        if (v === targetId) return true;
        if (!visited.has(v)) {
          visited.add(v);
          stack.push(v);
        }
      }
    }
    return false;
  }

  // Helper: compute exact sound lower bound on peak stack for all selected nodes (post-order DFS over acyclic partial graph)
  function checkPartialStackBounds(rootImplId) {
    const memo = new Map();
    function lbStack(nodeId) {
      if (memo.has(nodeId)) return memo.get(nodeId);
      const impl = selectedNodes.get(nodeId);
      let peak;
      if (impl.callee_assumptions.length === 0) {
        peak = Math.max(impl.frame_live_bytes, impl.max_stack_bytes);
      } else {
        peak = impl.frame_live_bytes;
        for (const site of impl.callee_assumptions) {
          const edge = boundEdges.get(`${nodeId}::${site.site_id}`);
          if (edge) {
            const d = impl.frame_live_bytes + site.call_overhead_bytes + lbStack(edge.callee_id);
            if (d > peak) peak = d;
          } else if (!reg.genericExpander) {
            // Sound lower bound from static DP
            const { candidates } = getCandidatesForAssumed(site.assumed_abi, impl, site.site_id);
            let minS = Infinity;
            for (const { impl: c } of candidates) {
              const cs = minPossibleStack.get(c.impl_id);
              if (cs !== undefined && cs < minS) minS = cs;
            }
            if (minS === Infinity) {
              memo.set(nodeId, Infinity);
              return Infinity;
            }
            const d = impl.frame_live_bytes + site.call_overhead_bytes + minS;
            if (d > peak) peak = d;
          }
        }
      }
      memo.set(nodeId, peak);
      return peak;
    }

    for (const [nodeId, impl] of selectedNodes) {
      const lb = lbStack(nodeId);
      if (lb > impl.max_stack_bytes) {
        return { ok: false, node_id: nodeId, peak_lb: lb, max_stack_bytes: impl.max_stack_bytes };
      }
    }
    const rootLb = lbStack(rootImplId);
    const rootLimit = rootAbi.max_stack_bytes;
    if (rootLimit !== null && rootLimit !== undefined && rootLb > rootLimit) {
      return { ok: false, node_id: rootImplId, peak_lb: rootLb, max_stack_bytes: rootLimit };
    }
    return { ok: true };
  }

  function checkPartialGlobalBudgets(openSites) {
    if (selectedNodes.size > pol.maxInstances) {
      return {
        ok: false,
        code: 'E_LINKSET_EXPANSION_LIMIT',
        detail: { node_count: selectedNodes.size, max_instances: pol.maxInstances },
      };
    }

    let arenaSum = 0;
    const nodeList = Array.from(selectedNodes.values());
    for (const n of nodeList) arenaSum += n.arena_bytes;
    if (arenaSum > pol.heapBudget) {
      return {
        ok: false,
        code: 'E_LINKSET_HEAP_BUDGET_EXCEEDED',
        detail: { arena_bytes: arenaSum, heap_budget: pol.heapBudget },
      };
    }

    const rx = computeRxUsage(nodeList, pol.rxPageSize);
    if (
      rx.distinct_rx_pages > pol.rxPageBudget ||
      (pol.rxByteBudget !== null && rx.total_distinct_rx_bytes > pol.rxByteBudget)
    ) {
      return {
        ok: false,
        code: 'E_LINKSET_RX_BUDGET_EXCEEDED',
        detail: {
          distinct_rx_pages: rx.distinct_rx_pages,
          rx_page_budget: pol.rxPageBudget,
          total_distinct_rx_bytes: rx.total_distinct_rx_bytes,
          rx_byte_budget: pol.rxByteBudget,
          selected_impls: nodeList.map((n) => ({ impl_id: n.impl_id, label: n.label, rx_bytes: n.rx_bytes })),
        },
      };
    }

    // Sound single-site RX lookahead (valid even with DAG sharing because we check each site individually, never summing!)
    if (!reg.genericExpander && openSites.length > 0) {
      for (const open of openSites) {
        const caller = selectedNodes.get(open.caller_id);
        const { candidates } = getCandidatesForAssumed(open.site.assumed_abi, caller, open.site.site_id);
        if (candidates.length === 0) continue;
        let alreadySelected = false;
        let minPossiblePages = Infinity;
        let minPossibleBytes = Infinity;
        for (const { impl: c } of candidates) {
          if (selectedNodes.has(c.impl_id)) {
            alreadySelected = true;
            break;
          }
          const rxWithC = computeRxUsage([...nodeList, c], pol.rxPageSize);
          if (rxWithC.distinct_rx_pages < minPossiblePages) minPossiblePages = rxWithC.distinct_rx_pages;
          if (rxWithC.total_distinct_rx_bytes < minPossibleBytes) minPossibleBytes = rxWithC.total_distinct_rx_bytes;
        }
        if (
          !alreadySelected &&
          (minPossiblePages > pol.rxPageBudget ||
            (pol.rxByteBudget !== null && minPossibleBytes > pol.rxByteBudget))
        ) {
          return {
            ok: false,
            code: 'E_LINKSET_RX_BUDGET_EXCEEDED',
            detail: {
              distinct_rx_pages: rx.distinct_rx_pages,
              min_possible_pages: minPossiblePages,
              rx_page_budget: pol.rxPageBudget,
              total_distinct_rx_bytes: rx.total_distinct_rx_bytes,
              min_possible_bytes: minPossibleBytes,
              rx_byte_budget: pol.rxByteBudget,
              blocked_site: `${open.caller_id}::${open.site.site_id}`,
            },
          };
        }
      }
    }

    return { ok: true };
  }

  function snapshotSolution(rootImplId) {
    return {
      rootImplId,
      nodes: new Map(selectedNodes),
      edges: new Map(boundEdges),
    };
  }

  // Recursive deterministic Branch-and-Bound DFS
  function search(rootImplId, openSites, depthPath) {
    if (foundSolution) return true;

    if (openSites.length === 0) {
      foundSolution = snapshotSolution(rootImplId);
      return true;
    }

    if (stats.steps_used >= pol.searchBudgetSteps) {
      budgetExhausted = true;
      return false;
    }

    // Pick next open site deterministically (canonical order — front of openSites)
    const current = openSites[0];
    const remainingSites = openSites.slice(1);
    const caller = selectedNodes.get(current.caller_id);
    const site = current.site;

    // Polymorphic recursion depth guard
    if ((site.assumed_abi.generic_depth ?? 0) >= pol.maxGenericDepth) {
      stats.pruned_expansion++;
      lastExpansionConflict = {
        code: 'E_LINKSET_EXPANSION_LIMIT',
        site: `${caller.impl_id}::${site.site_id}`,
        assumed_abi_id: site.assumed_abi.abi_id,
        generic_depth: site.assumed_abi.generic_depth,
        max_generic_depth: pol.maxGenericDepth,
        max_instances: pol.maxInstances,
        expansion_chain: [...depthPath, site.assumed_abi.abi_id ?? site.site_id],
      };
      lastConflictWitness = lastExpansionConflict;
      return false;
    }

    const { candidates, rejectReasons } = getCandidatesForAssumed(site.assumed_abi, caller, site.site_id);
    if (candidates.length === 0) {
      stats.pruned_no_candidates++;
      if (rejectReasons.length > 0) {
        lastSiteRejectCode = rejectReasons[0].code;
      }
      lastConflictWitness = {
        code: rejectReasons[0]?.code ?? 'E_LINKSET_UNSAT',
        conflicting_site: `${caller.impl_id}::${site.site_id}`,
        assumed_abi_id: site.assumed_abi.abi_id,
        reject_reasons: rejectReasons,
      };
      return false;
    }

    for (const { impl: cand, subsumption_blake3 } of candidates) {
      if (stats.steps_used >= pol.searchBudgetSteps) {
        budgetExhausted = true;
        return false;
      }
      stats.steps_used++;

      // Static DP dead-end check (non-generic)
      if (!reg.genericExpander && !minPossibleStack.has(cand.impl_id)) {
        if (!hasAcyclicCompletion.has(cand.impl_id) || cand.impl_id === caller.impl_id || isReachable(cand.impl_id, caller.impl_id)) {
          // Check if the failure in cand's subtree is actually a missing candidate (e.g. cross-fabric / revoked) rather than a cycle
          let subtreeSiteReject = null;
          for (const subSite of cand.callee_assumptions) {
            const subInfo = getCandidatesForAssumed(subSite.assumed_abi, cand, subSite.site_id);
            if (subInfo.candidates.length === 0 && subInfo.rejectReasons.length > 0) {
              subtreeSiteReject = subInfo.rejectReasons[0];
              break;
            }
          }
          if (subtreeSiteReject) {
            stats.pruned_no_candidates++;
            lastSiteRejectCode = subtreeSiteReject.code;
            lastConflictWitness = { code: subtreeSiteReject.code, detail: subtreeSiteReject };
          } else {
            stats.pruned_cycle++;
            lastConflictWitness = {
              code: 'E_LINKSET_CYCLE',
              caller_impl_id: caller.impl_id,
              site_id: site.site_id,
              callee_impl_id: cand.impl_id,
            };
          }
        } else {
          stats.pruned_stack++;
          lastConflictWitness = {
            code: 'E_LINKSET_STACK_EXCEEDED',
            caller_impl_id: caller.impl_id,
            site_id: site.site_id,
            callee_impl_id: cand.impl_id,
          };
        }
        continue;
      }

      // 1. Cycle check (Rule C3)
      if (isReachable(cand.impl_id, caller.impl_id)) {
        stats.pruned_cycle++;
        lastConflictWitness = {
          code: 'E_LINKSET_CYCLE',
          caller_impl_id: caller.impl_id,
          site_id: site.site_id,
          callee_impl_id: cand.impl_id,
          chain: [...depthPath, `${caller.impl_id}::${site.site_id}->${cand.impl_id}`],
        };
        continue;
      }

      // 2. Stateful coherence check via ReprUnionFind (Rule C4)
      const ufMark = uf.mark();
      if (site.state_token !== null && site.state_token !== undefined) {
        const chainEntry = {
          path: [...depthPath, `${caller.impl_id}::${site.site_id}->${cand.impl_id}`],
          caller_impl_id: caller.impl_id,
          site_id: site.site_id,
          callee_impl_id: cand.impl_id,
          callee_label: cand.label,
          repr_id: cand.repr_id,
          repr_spec: cand.repr_spec,
        };
        const bindRes = uf.bindRepr(site.state_token, cand.repr_id, chainEntry);
        if (!bindRes.ok) {
          uf.rollback(ufMark);
          stats.pruned_coherence++;
          lastCoherenceConflict = bindRes;
          lastConflictWitness = bindRes;
          continue;
        }
      }

      // 3. Apply tentative node + edge addition
      const isNewNode = !selectedNodes.has(cand.impl_id);
      if (isNewNode) {
        if (selectedNodes.size + 1 > pol.maxInstances) {
          uf.rollback(ufMark);
          stats.pruned_expansion++;
          lastExpansionConflict = {
            code: 'E_LINKSET_EXPANSION_LIMIT',
            caller_impl_id: caller.impl_id,
            site_id: site.site_id,
            callee_impl_id: cand.impl_id,
            node_count: selectedNodes.size + 1,
            max_instances: pol.maxInstances,
            expansion_chain: [...depthPath, `${caller.impl_id}::${site.site_id}->${cand.impl_id}`],
          };
          lastConflictWitness = lastExpansionConflict;
          continue;
        }
        selectedNodes.set(cand.impl_id, cand);
        outAdj.set(cand.impl_id, new Set());
      }

      const edgeKey = `${caller.impl_id}::${site.site_id}`;
      boundEdges.set(edgeKey, {
        caller_id: caller.impl_id,
        site_id: site.site_id,
        callee_id: cand.impl_id,
        state_token: site.state_token,
        subsumption_blake3,
        call_overhead_bytes: site.call_overhead_bytes,
      });
      const callerAdj = outAdj.get(caller.impl_id);
      const addedAdjEdge = !callerAdj.has(cand.impl_id);
      if (addedAdjEdge) callerAdj.add(cand.impl_id);

      const nextOpenSites = isNewNode
        ? [
            ...remainingSites,
            ...cand.callee_assumptions.map((s) => ({ caller_id: cand.impl_id, site: s })),
          ]
        : remainingSites;

      // 4. Incremental global budgets (RX, Heap, Instances)
      const budgetCheck = checkPartialGlobalBudgets(nextOpenSites);
      if (!budgetCheck.ok) {
        if (budgetCheck.code === 'E_LINKSET_RX_BUDGET_EXCEEDED') stats.pruned_rx++;
        else if (budgetCheck.code === 'E_LINKSET_HEAP_BUDGET_EXCEEDED') stats.pruned_heap++;
        else stats.pruned_expansion++;
        lastConflictWitness = {
          code: budgetCheck.code,
          conflicting_site: edgeKey,
          provider_slot: site.assumed_abi.abi_id ?? site.assumed_abi.spec_id,
          attempted_impl_id: cand.impl_id,
          attempted_label: cand.label,
          candidate_count_for_slot: candidates.length,
          alternative_impls: candidates
            .filter((x) => x.impl.impl_id !== cand.impl_id)
            .map((x) => ({ impl_id: x.impl.impl_id, label: x.impl.label, rx_bytes: x.impl.rx_bytes })),
          resource_arithmetic: budgetCheck.detail,
        };
        // Undo tentative state
        boundEdges.delete(edgeKey);
        if (addedAdjEdge) callerAdj.delete(cand.impl_id);
        if (isNewNode) {
          selectedNodes.delete(cand.impl_id);
          outAdj.delete(cand.impl_id);
        }
        uf.rollback(ufMark);
        continue;
      }

      // 5. Incremental stack lower-bound check (Rule C6)
      const stackCheck = checkPartialStackBounds(rootImplId);
      if (!stackCheck.ok) {
        stats.pruned_stack++;
        lastConflictWitness = {
          code: 'E_LINKSET_STACK_EXCEEDED',
          conflicting_site: edgeKey,
          attempted_impl_id: cand.impl_id,
          ...stackCheck,
        };
        boundEdges.delete(edgeKey);
        if (addedAdjEdge) callerAdj.delete(cand.impl_id);
        if (isNewNode) {
          selectedNodes.delete(cand.impl_id);
          outAdj.delete(cand.impl_id);
        }
        uf.rollback(ufMark);
        continue;
      }

      // 6. Recurse
      const ok = search(rootImplId, nextOpenSites, [
        ...depthPath,
        `${caller.impl_id}::${site.site_id}->${cand.impl_id}`,
      ]);
      if (ok) return true;

      // Undo tentative state before next candidate
      boundEdges.delete(edgeKey);
      if (addedAdjEdge) callerAdj.delete(cand.impl_id);
      if (isNewNode) {
        selectedNodes.delete(cand.impl_id);
        outAdj.delete(cand.impl_id);
      }
      uf.rollback(ufMark);

      if (budgetExhausted) return false;
    }

    return false;
  }

  // Try each admissible root candidate in deterministic policy order
  for (const { impl: rootCand } of rootCandidatesInfo.candidates) {
    if (stats.steps_used >= pol.searchBudgetSteps) {
      budgetExhausted = true;
      break;
    }
    stats.steps_used++;

    if (!reg.genericExpander && !minPossibleStack.has(rootCand.impl_id)) {
      if (!hasAcyclicCompletion.has(rootCand.impl_id)) {
        // Check if a reachable site has zero candidates due to C5/C2 (e.g. cross-fabric or revoked)
        let subReject = null;
        const visited = new Set([rootCand.impl_id]);
        const q = [rootCand];
        while (q.length > 0 && !subReject) {
          const cur = q.shift();
          for (const s of cur.callee_assumptions) {
            const info = getCandidatesForAssumed(s.assumed_abi, cur, s.site_id);
            if (info.candidates.length === 0 && info.rejectReasons.length > 0) {
              subReject = { site: `${cur.impl_id}::${s.site_id}`, ...info.rejectReasons[0] };
              break;
            }
            for (const { impl: nxt } of info.candidates) {
              if (!visited.has(nxt.impl_id)) {
                visited.add(nxt.impl_id);
                q.push(nxt);
              }
            }
          }
        }
        if (subReject) {
          stats.pruned_no_candidates++;
          lastSiteRejectCode = subReject.code;
          lastConflictWitness = subReject;
        } else {
          stats.pruned_cycle++;
          lastConflictWitness = {
            code: 'E_LINKSET_CYCLE',
            root_impl_id: rootCand.impl_id,
            reason: 'No acyclic completion exists from root candidate',
          };
        }
      } else {
        stats.pruned_stack++;
        lastConflictWitness = {
          code: 'E_LINKSET_STACK_EXCEEDED',
          root_impl_id: rootCand.impl_id,
          reason: 'Minimum achievable stack exceeds node/root stack bound',
        };
      }
      continue;
    }

    selectedNodes.clear();
    boundEdges.clear();
    outAdj.clear();
    selectedNodes.set(rootCand.impl_id, rootCand);
    outAdj.set(rootCand.impl_id, new Set());

    const initOpen = rootCand.callee_assumptions.map((s) => ({ caller_id: rootCand.impl_id, site: s }));
    const initBudget = checkPartialGlobalBudgets(initOpen);
    if (!initBudget.ok) {
      if (initBudget.code === 'E_LINKSET_RX_BUDGET_EXCEEDED') stats.pruned_rx++;
      else if (initBudget.code === 'E_LINKSET_HEAP_BUDGET_EXCEEDED') stats.pruned_heap++;
      else stats.pruned_expansion++;
      lastConflictWitness = {
        code: initBudget.code,
        provider_slot: rootAbiId,
        attempted_impl_id: rootCand.impl_id,
        resource_arithmetic: initBudget.detail,
      };
      continue;
    }
    const initStack = checkPartialStackBounds(rootCand.impl_id);
    if (!initStack.ok) {
      stats.pruned_stack++;
      lastConflictWitness = { code: 'E_LINKSET_STACK_EXCEEDED', ...initStack };
      continue;
    }

    if (search(rootCand.impl_id, initOpen, [rootCand.impl_id])) {
      break;
    }
    if (budgetExhausted) break;
  }

  // --- Phase 4: Structured Failure Classification (NEVER false UNSAT on search budget!) ---
  if (!foundSolution) {
    if (budgetExhausted) {
      return {
        ok: false,
        status: 'NeedPin',
        code: 'E_LINKSET_SEARCH_BUDGET',
        message: `Search budget (${pol.searchBudgetSteps} steps) exhausted before proving UNSAT; pin a conflicting provider slot or raise searchBudgetSteps.`,
        registry_root: reg.registry_root,
        policy_id: policyId,
        conflict_witness: lastConflictWitness,
        stats,
      };
    }

    // Determine exact UNSAT reason when search space was completely exhausted
    let unsatCode = 'E_LINKSET_UNSAT';
    let unsatWitness = lastConflictWitness;
    if (lastExpansionConflict && stats.pruned_expansion > 0) {
      unsatCode = 'E_LINKSET_EXPANSION_LIMIT';
      unsatWitness = lastExpansionConflict;
    } else if (lastCoherenceConflict && stats.pruned_coherence > 0 && stats.pruned_rx === 0 && stats.pruned_heap === 0) {
      unsatCode = 'E_LINKSET_REPR_MISMATCH';
      unsatWitness = lastCoherenceConflict;
    } else if (lastSiteRejectCode && stats.pruned_no_candidates > 0 && stats.pruned_rx === 0 && stats.pruned_stack === 0 && stats.pruned_cycle === 0) {
      unsatCode = lastSiteRejectCode;
    } else if (stats.pruned_cycle > 0 && stats.pruned_rx === 0 && stats.pruned_coherence === 0 && stats.pruned_heap === 0) {
      unsatCode = 'E_LINKSET_CYCLE';
    } else if (stats.pruned_rx > 0 && stats.pruned_coherence === 0 && stats.pruned_heap === 0 && stats.pruned_stack === 0 && stats.pruned_cycle === 0) {
      unsatCode = 'E_LINKSET_RX_BUDGET_EXCEEDED';
    } else if (stats.pruned_heap > 0 && stats.pruned_rx === 0 && stats.pruned_coherence === 0 && stats.pruned_stack === 0 && stats.pruned_cycle === 0) {
      unsatCode = 'E_LINKSET_HEAP_BUDGET_EXCEEDED';
    } else if (stats.pruned_stack > 0 && stats.pruned_rx === 0 && stats.pruned_coherence === 0 && stats.pruned_heap === 0 && stats.pruned_cycle === 0) {
      unsatCode = 'E_LINKSET_STACK_EXCEEDED';
    }

    return {
      ok: false,
      status: 'UNSAT',
      code: unsatCode,
      message: `Linkset unsatisfiable (${unsatCode}) after exhausting ${stats.steps_used} search steps`,
      registry_root: reg.registry_root,
      policy_id: policyId,
      conflict_witness: unsatWitness,
      stats,
    };
  }

  // --- Phase 5: Canonical Strict Rank Assignment & Unified Rust D1 / JS D2 Manifest Emission ---
  const solNodes = foundSolution.nodes;
  const solEdges = Array.from(foundSolution.edges.values());

  // Compute canonical topological rank = longest path to a leaf (0 for leaves; strictly decreasing along edges)
  const outMap = new Map();
  for (const id of solNodes.keys()) outMap.set(id, []);
  for (const e of solEdges) outMap.get(e.caller_id).push(e.callee_id);

  const rankMap = new Map();
  function computeRank(nodeId) {
    if (rankMap.has(nodeId)) return rankMap.get(nodeId);
    const children = outMap.get(nodeId);
    let r = 0;
    for (const c of children) {
      const cr = computeRank(c) + 1;
      if (cr > r) r = cr;
    }
    rankMap.set(nodeId, r);
    return r;
  }
  for (const id of solNodes.keys()) computeRank(id);

  // Strictly sort selected nodes by impl_id so indices match Rust D1 `nodes: Vec<LinkNode>`!
  const sortedSolNodes = Array.from(solNodes.values()).sort((a, b) => cmpStr(a.impl_id, b.impl_id));
  const idxByImplId = new Map();
  for (let i = 0; i < sortedSolNodes.length; i++) {
    idxByImplId.set(sortedSolNodes[i].impl_id, i);
  }
  const rootIdx = idxByImplId.get(foundSolution.rootImplId);

  // Map per-node string site_ids deterministically to strictly-sorted u64 site_ids (0, 1, 2, ...)
  const siteIdMapByCaller = new Map(); // `${impl_id}::${raw_site_id}` -> u64 site_id

  const manifestNodes = sortedSolNodes.map((n) => {
    const isLeaf = n.callee_assumptions.length === 0;
    const liveStackBytes = isLeaf
      ? Math.max(n.frame_live_bytes ?? 0, n.max_stack_bytes ?? 0)
      : (n.frame_live_bytes ?? 0);

    // Map rx_page_ids / rx_pages to strictly-sorted unique u64 array
    const rxPagesSet = new Set();
    for (const p of n.rx_page_ids ?? []) {
      rxPagesSet.add(canonicalPageId(p));
    }
    const rxPagesSorted = Array.from(rxPagesSet).sort((a, b) => a - b);

    const canonicalSites = n.callee_assumptions.map((s, sIdx) => {
      const numericSiteId = /^\d+$/.test(s.site_id) ? Number.parseInt(s.site_id, 10) : sIdx;
      siteIdMapByCaller.set(`${n.impl_id}::${s.site_id}`, numericSiteId);
      const assumed = s.assumed_abi;
      const siteObj = {
        site_id: numericSiteId,
        expected_contract_id: assumed.contract_id ?? assumed.abi_id ?? assumed.spec_id ?? '',
        target_fabric: assumed.target_fabric || n.target_fabric,
        max_stack_bytes: assumed.max_stack_bytes ?? n.max_stack_bytes,
        allowed_clobbers: sortedUniqueStrings(assumed.clobbers ?? assumed.allowed_clobbers ?? []),
        caps: sortedUniqueStrings(assumed.caps ?? []),
        oom_success_region: canonicalizeOomForWire(assumed.oom_success_region),
        caller_live_stack: liveStackBytes,
        call_overhead: s.call_overhead_bytes ?? pol.callOverheadBytes,
      };
      if (assumed.spec_id) siteObj.expected_spec_id = assumed.spec_id;
      if (s.assumed_abi_id ?? assumed.abi_id) {
        siteObj.assumed_abi_id = s.assumed_abi_id ?? assumed.abi_id;
      }
      if (assumed.step_grade !== null && assumed.step_grade !== undefined) {
        siteObj.step_grade = assumed.step_grade;
      }
      if (assumed.repr_id !== null && assumed.repr_id !== undefined) {
        siteObj.expected_repr_id = assumed.repr_id;
      }
      return siteObj;
    });
    // Ensure strictly sorted by numeric site_id (if raw numeric site_ids had collisions, fall back to 0..k-1)
    let sitesStrictlyOrdered = true;
    for (let j = 1; j < canonicalSites.length; j++) {
      if (!(canonicalSites[j - 1].site_id < canonicalSites[j].site_id)) {
        sitesStrictlyOrdered = false;
        break;
      }
    }
    if (!sitesStrictlyOrdered) {
      for (let j = 0; j < canonicalSites.length; j++) {
        canonicalSites[j].site_id = j;
        siteIdMapByCaller.set(`${n.impl_id}::${n.callee_assumptions[j].site_id}`, j);
      }
    }

    const nodeObj = {
      impl_id: n.impl_id,
      spec_id: n.spec_id,
      contract_id: n.contract_id,
      abi_id: n.abi_id,
      target_fabric: n.target_fabric,
      tier: n.tier,
      isa_required: n.isa_required,
      checker_id: n.checker_id,
      max_stack_bytes: n.max_stack_bytes,
      live_stack_bytes: liveStackBytes,
      clobbers: n.clobbers,
      caps: n.caps,
      oom_success_region: canonicalizeOomForWire(n.oom_success_region),
      rx_pages: rxPagesSorted,
      arena_bytes: n.arena_bytes,
      rank: rankMap.get(n.impl_id),
      callee_assumptions: canonicalSites,
    };
    if (n.artifact_blake3 !== null && n.artifact_blake3 !== undefined) {
      nodeObj.artifact_blake3 = n.artifact_blake3;
    }
    if (n.step_grade !== null && n.step_grade !== undefined) {
      nodeObj.step_grade = n.step_grade;
    }
    if (n.repr_id !== null && n.repr_id !== undefined) {
      nodeObj.repr_id = n.repr_id;
    }
    if (
      n.repr_spec &&
      typeof n.repr_spec === 'object' &&
      n.repr_spec.dict_op_spec_ids &&
      !Array.isArray(n.repr_spec.dict_op_spec_ids)
    ) {
      nodeObj.repr_descriptor = canonicalizeValue(n.repr_spec);
    }
    if (n.rx_bytes && n.rx_bytes > 0) {
      nodeObj.rx_bytes = n.rx_bytes;
    }
    return canonicalizeNodeForWire(nodeObj);
  });

  const manifestEdges = solEdges
    .map((e) => {
      const callerIdx = idxByImplId.get(e.caller_id);
      const calleeIdx = idxByImplId.get(e.callee_id);
      const siteId = siteIdMapByCaller.get(`${e.caller_id}::${e.site_id}`);
      const tok = canonicalStateToken(e.state_token);
      const edgeObj = {
        caller_idx: callerIdx,
        site_id: siteId,
        callee_idx: calleeIdx,
      };
      if (tok !== null) edgeObj.state_token = tok;
      if (e.subsumption_blake3) edgeObj.subsumption_blake3 = e.subsumption_blake3;
      return canonicalizeEdgeForWire(edgeObj);
    })
    .sort((a, b) => a.caller_idx - b.caller_idx || a.site_id - b.site_id);

  // Filter state_token_aliases to only canonical tokens referenced in this linkset
  const usedRawTokens = new Set();
  for (const e of solEdges) {
    if (e.state_token !== null && e.state_token !== undefined) usedRawTokens.add(e.state_token);
  }
  const activeAliases = reg.stateTokenAliases
    .filter(([a, b]) => usedRawTokens.has(a) || usedRawTokens.has(b))
    .map(([a, b]) => {
      const ca = canonicalStateToken(a);
      const cb = canonicalStateToken(b);
      return ca <= cb ? [ca, cb] : [cb, ca];
    })
    .sort((p, q) => p[0] - q[0] || p[1] - q[1]);

  const manifestDraft = {
    schema: DOMAIN_LINKSET,
    root_idx: rootIdx,
    nodes: manifestNodes,
    edges: manifestEdges,
    rx_page_budget: pol.rxPageBudget,
    heap_budget: pol.heapBudget,
    max_instances: pol.maxInstances,
  };
  if (pol.rxPageSize !== DEFAULT_RX_PAGE_SIZE) {
    manifestDraft.rx_page_size = pol.rxPageSize;
  }
  if (pol.rxByteBudget !== null && pol.rxByteBudget !== undefined) {
    manifestDraft.rx_byte_budget = pol.rxByteBudget;
  }
  if (rootAbi.max_stack_bytes !== null && rootAbi.max_stack_bytes !== undefined) {
    manifestDraft.root_max_stack_bytes = rootAbi.max_stack_bytes;
  }
  if (activeAliases.length > 0) {
    manifestDraft.state_token_aliases = activeAliases;
  }

  const manifestCore = extractImmutableManifestCore(manifestDraft);
  const { linkset_blake3, canonical_json } = computeLinksetBlake3(manifestCore);
  const manifest = {
    ...manifestCore,
    linkset_blake3,
  };

  // --- Phase 6: Independent Self-Check (`checkLocked` + `authorizeNow`) before returning! ---
  const lockedCheck = checkLocked(manifest);
  if (!lockedCheck.ok) {
    throw new Error(
      `INTERNAL SOLVER INVARIANT VIOLATION: emitted manifest failed checkLocked (${lockedCheck.code}): ${lockedCheck.message}`,
    );
  }
  const authCheck = authorizeNow(manifest, policy, targetProfile);
  if (!authCheck.ok) {
    throw new Error(
      `INTERNAL SOLVER INVARIANT VIOLATION: emitted manifest failed authorizeNow (${authCheck.code}): ${authCheck.message}`,
    );
  }

  const resolution_record = computeResolutionRecord({
    root: rootAbiId,
    registry_root: reg.registry_root,
    policy_id: policyId,
    solver_id: SOLVER_ID,
    linkset_blake3,
  });

  return {
    ok: true,
    status: 'SAT',
    manifest,
    canonical_manifest_json: canonical_json,
    linkset_blake3,
    resolution_record,
    check_locked: lockedCheck,
    authorize_now: authCheck,
    stats,
  };
}

/* =========================================================================
 * 7. Heterogeneous Multi-Fabric `system_linkset` (Wire Ports Only!)
 * ========================================================================= */

export function computeSystemLinksetBlake3(systemCore) {
  const canonical_json = canonicalJson(systemCore);
  return {
    system_linkset_blake3: blake3Domain(DOMAIN_SYSTEM_LINKSET, canonical_json),
    canonical_json,
  };
}

/**
 * Solve and validate a heterogeneous multi-fabric system (e.g. x86_64 + wasm32 + fpga_rtl + gpu).
 * Each component is solved independently into its own immutable single-fabric `noble-linkset/v1`
 * manifest; components communicate ONLY via explicit `PackedLayout` wire ports.
 */
export function solveSystemLinkset({
  components,
  wireLinks = [],
  registrySnapshot,
  policiesByComponent = {},
  targetProfilesByComponent = {},
}) {
  if (!Array.isArray(components) || components.length === 0) {
    return {
      ok: false,
      code: 'E_LINKSET_SCHEMA_INVALID',
      message: 'system_linkset requires at least one component',
    };
  }

  const sortedComponents = [...components].sort((a, b) => cmpStr(a.component_id, b.component_id));
  const solvedComponents = [];
  const resolutionRecords = {};

  for (const comp of sortedComponents) {
    const cid = comp.component_id;
    const pol = policiesByComponent[cid] ?? comp.policy ?? {};
    const prof = targetProfilesByComponent[cid] ?? comp.targetProfile;
    const res = solveLinkset({
      rootAbiId: comp.root_abi_id,
      registrySnapshot: comp.registrySnapshot ?? registrySnapshot,
      targetProfile: prof,
      policy: pol,
    });
    if (!res.ok) {
      return {
        ok: false,
        code: res.code,
        message: `Component "${cid}" failed linkset solve: ${res.message}`,
        failed_component_id: cid,
        component_result: res,
      };
    }
    const sortedPorts = [...(comp.exported_ports ?? [])]
      .map((p) =>
        canonicalizeValue({
          port_id: String(p.port_id),
          direction: String(p.direction),
          packed_layout_id: String(p.packed_layout_id),
          packed_layout_bytes: Number(p.packed_layout_bytes),
          endianness: String(p.endianness ?? 'big'),
          message_spec_id: String(p.message_spec_id),
          pod_only: p.pod_only !== false,
        }),
      )
      .sort((a, b) => cmpStr(a.port_id, b.port_id));

    solvedComponents.push({
      component_id: cid,
      target_fabric: normalizeFabric(prof.fabric ?? prof.target_fabric),
      linkset_blake3: res.linkset_blake3,
      manifest: res.manifest,
      exported_ports: sortedPorts,
    });
    resolutionRecords[cid] = res.resolution_record;
  }

  const sortedWireLinks = [...wireLinks]
    .map((w) =>
      canonicalizeValue({
        src_component_id: String(w.src_component_id),
        src_port_id: String(w.src_port_id),
        dst_component_id: String(w.dst_component_id),
        dst_port_id: String(w.dst_port_id),
        transport: String(w.transport ?? 'packed_wire_ring'),
      }),
    )
    .sort(
      (a, b) =>
        cmpStr(a.src_component_id, b.src_component_id) ||
        cmpStr(a.src_port_id, b.src_port_id) ||
        cmpStr(a.dst_component_id, b.dst_component_id) ||
        cmpStr(a.dst_port_id, b.dst_port_id),
    );

  const systemCore = canonicalizeValue({
    schema: DOMAIN_SYSTEM_LINKSET,
    components: solvedComponents.map((c) => ({
      component_id: c.component_id,
      target_fabric: c.target_fabric,
      linkset_blake3: c.linkset_blake3,
      exported_ports: c.exported_ports,
    })),
    wire_links: sortedWireLinks,
  });

  const { system_linkset_blake3, canonical_json } = computeSystemLinksetBlake3(systemCore);
  const systemManifest = {
    ...systemCore,
    component_manifests: Object.fromEntries(solvedComponents.map((c) => [c.component_id, c.manifest])),
    system_linkset_blake3,
  };

  const check = checkSystemLinkset(systemManifest);
  if (!check.ok) {
    return {
      ok: false,
      code: check.code,
      message: check.message,
      detail: check.detail,
    };
  }

  return {
    ok: true,
    status: 'SAT',
    system_manifest: systemManifest,
    system_linkset_blake3,
    canonical_system_json: canonical_json,
    resolution_records: resolutionRecords,
    check_system: check,
  };
}

export function checkSystemLinkset(systemManifest) {
  const fail = (code, message, detail = {}) => ({
    ok: false,
    code,
    message,
    detail: canonicalizeValue(detail),
  });

  if (!systemManifest || systemManifest.schema !== DOMAIN_SYSTEM_LINKSET) {
    return fail('E_LINKSET_SCHEMA_INVALID', 'Invalid system_linkset schema');
  }

  const core = canonicalizeValue({
    schema: systemManifest.schema,
    components: systemManifest.components,
    wire_links: systemManifest.wire_links,
  });
  const { system_linkset_blake3: expectedHash } = computeSystemLinksetBlake3(core);
  if (systemManifest.system_linkset_blake3 !== expectedHash) {
    return fail('E_LINKSET_HASH_MISMATCH', 'system_linkset_blake3 mismatch', {
      declared: systemManifest.system_linkset_blake3,
      expected: expectedHash,
    });
  }

  const compMap = new Map();
  const portMap = new Map();
  for (let i = 0; i < systemManifest.components.length; i++) {
    const c = systemManifest.components[i];
    if (i > 0 && !(systemManifest.components[i - 1].component_id < c.component_id)) {
      return fail('E_LINKSET_NOT_CANONICAL', 'system_linkset components not strictly sorted/unique');
    }
    const subManifest = systemManifest.component_manifests?.[c.component_id];
    if (!subManifest) {
      return fail('E_LINKSET_SCHEMA_INVALID', `Missing component manifest for ${c.component_id}`);
    }
    if (subManifest.linkset_blake3 !== c.linkset_blake3) {
      return fail('E_LINKSET_HASH_MISMATCH', `Component ${c.component_id} linkset_blake3 mismatch`);
    }
    const subCheck = checkLocked(subManifest);
    if (!subCheck.ok) {
      return fail(subCheck.code, `Component ${c.component_id} failed checkLocked: ${subCheck.message}`, {
        component_id: c.component_id,
        sub_check: subCheck,
      });
    }
    compMap.set(c.component_id, c);
    for (const p of c.exported_ports ?? []) {
      if (p.pod_only !== true) {
        return fail('E_LINKSET_WIRE_PORT_MISMATCH', `Wire port ${c.component_id}::${p.port_id} must be POD-only`, {
          component_id: c.component_id,
          port_id: p.port_id,
        });
      }
      portMap.set(`${c.component_id}::${p.port_id}`, p);
    }
  }

  for (const w of systemManifest.wire_links ?? []) {
    const srcPort = portMap.get(`${w.src_component_id}::${w.src_port_id}`);
    const dstPort = portMap.get(`${w.dst_component_id}::${w.dst_port_id}`);
    if (!srcPort || !dstPort) {
      return fail('E_LINKSET_WIRE_PORT_MISMATCH', `Wire link references missing port`, { wire_link: w });
    }
    if (srcPort.direction !== 'out' || dstPort.direction !== 'in') {
      return fail('E_LINKSET_WIRE_PORT_MISMATCH', `Wire link must connect direction out -> in`, {
        src_direction: srcPort.direction,
        dst_direction: dstPort.direction,
      });
    }
    if (
      srcPort.packed_layout_id !== dstPort.packed_layout_id ||
      srcPort.packed_layout_bytes !== dstPort.packed_layout_bytes ||
      srcPort.endianness !== dstPort.endianness ||
      srcPort.message_spec_id !== dstPort.message_spec_id
    ) {
      return fail(
        'E_LINKSET_WIRE_PORT_MISMATCH',
        `Wire port PackedLayout/endianness/spec mismatch between ${w.src_component_id}::${w.src_port_id} and ${w.dst_component_id}::${w.dst_port_id}`,
        { src_port: srcPort, dst_port: dstPort },
      );
    }
  }

  return {
    ok: true,
    system_linkset_blake3: systemManifest.system_linkset_blake3,
    component_count: systemManifest.components.length,
    wire_link_count: (systemManifest.wire_links ?? []).length,
    fabrics: systemManifest.components.map((c) => c.target_fabric),
  };
}

export function authorizeSystemNow(systemManifest, livePoliciesByComponent, targetProfilesByComponent) {
  for (const c of systemManifest.components) {
    const subManifest = systemManifest.component_manifests[c.component_id];
    const auth = authorizeNow(
      subManifest,
      livePoliciesByComponent[c.component_id],
      targetProfilesByComponent[c.component_id],
    );
    if (!auth.ok) {
      return {
        ok: false,
        code: auth.code,
        failed_component_id: c.component_id,
        message: `Component ${c.component_id} refused admission: ${auth.message}`,
        detail: auth.detail,
      };
    }
  }
  return {
    ok: true,
    system_linkset_blake3: systemManifest.system_linkset_blake3,
    admitted_components: systemManifest.components.length,
  };
}
