# Typed Nickel contracts for Noble's Verus + Lean 4.35 Option B proof-review policy.
# Adapted from brittonr/terrane's FCIS proof-review contract discipline.

let non_empty_string_contract = std.contract.from_predicate (fun value =>
  std.is_string value && std.string.length value > 0
) in

let non_empty_array_contract = std.contract.from_predicate (fun value =>
  std.is_array value && std.array.length value > 0
) in

let non_negative_number_contract = std.contract.from_predicate (fun value =>
  std.is_number value && value >= 0
) in

let positive_number_contract = std.contract.from_predicate (fun value =>
  std.is_number value && value > 0
) in

let boolean_contract = std.contract.from_predicate (fun value =>
  std.is_bool value
) in

let stable_id_contract = std.contract.from_predicate (fun value =>
  std.is_string value && std.string.is_match "^[A-Za-z0-9_.-]+$" value
) in

let safe_relative_path_contract = std.contract.from_predicate (fun value =>
  std.is_string value
  && std.string.length value > 0
  && !std.string.is_match "^/" value
  && !std.string.is_match "(^|/)\\.\\.(/|$)" value
  && !std.string.is_match "\\\\" value
) in

let contains_value = fun values value =>
  std.array.any (fun candidate => candidate == value) values in

let count_value = fun values value =>
  std.array.length (std.array.filter (fun candidate => candidate == value) values) in

let unique_values = fun values =>
  std.array.all (fun value => count_value values value == 1) values in

let all_values_in = fun values allowed =>
  std.array.all (fun value => contains_value allowed value) values in

let entry_ids = fun entries =>
  std.array.map (fun entry => entry.id) entries in

let entry_ids_unique = fun entries =>
  unique_values (entry_ids entries) in

let enum_contract = fun allowed => std.contract.from_predicate (fun value =>
  std.is_string value && contains_value allowed value
) in

let RuleSeverity = enum_contract ["blocker", "high", "review", "note"] in
let RuleDomain = enum_contract ["verus", "lean-option-b", "shared"] in
let StopSeverity = enum_contract ["blocker", "review"] in
let ModeName = enum_contract ["dry-run", "assisted", "apply"] in
let SublemmaClass = enum_contract ["simpler", "equivalent", "stronger", "unknown"] in
let StringList = Array non_empty_string_contract in

let RuleWeight = {
  id | stable_id_contract,
  domain | RuleDomain,
  score | non_negative_number_contract,
  severity | RuleSeverity,
  rationale | non_empty_string_contract,
} in

let LoopMode = {
  name | ModeName,
  description | non_empty_string_contract,
  mutates_lifecycle | boolean_contract,
  mutates_source | boolean_contract,
  runs_validation | boolean_contract,
} in

let StopCondition = {
  id | stable_id_contract,
  severity | StopSeverity,
  rationale | non_empty_string_contract,
} in

let ValidationCommand = {
  id | stable_id_contract,
  modes | non_empty_array_contract | Array ModeName,
  command | non_empty_array_contract | StringList,
  evidence | safe_relative_path_contract,
  required | boolean_contract,
} in

let ApplyRecipe = {
  id | stable_id_contract,
  rule_id | stable_id_contract,
  requires_no_trust_markers | boolean_contract,
  mutates_source | boolean_contract,
  validation_gate | stable_id_contract,
  rationale | non_empty_string_contract,
} in

let LeanOptionBPolicy = {
  proof_dir | safe_relative_path_contract,
  combinator_library | safe_relative_path_contract,
  permitted_axioms | non_empty_array_contract | StringList,
  forbidden_tokens | non_empty_array_contract | StringList,
  legacy_non_canonical_files | Array safe_relative_path_contract,
  nanoda_stack_size_bytes | positive_number_contract,
  require_triple_kernel | boolean_contract,
  high_loc_per_byte_threshold | positive_number_contract,
} in

let VerusCorePolicy = {
  src_dir | safe_relative_path_contract,
  exemption_marker | non_empty_string_contract,
  trust_boundary_markers | non_empty_array_contract | StringList,
  require_ensures_on_pub_fn | boolean_contract,
  forbid_vacuous_ensures_true | boolean_contract,
} in

let CritiqueContract = {
  sublemma_classifications | non_empty_array_contract | Array SublemmaClass,
  progress_classifications | non_empty_array_contract | Array SublemmaClass,
  blocked_classifications | non_empty_array_contract | Array SublemmaClass,
  forbid_trust_boundary_expansion | boolean_contract,
  forbid_spec_weakening | boolean_contract,
  rules | non_empty_array_contract | StringList,
} in

let LoopPolicy = {
  default_mode | ModeName,
  default_max_iterations | positive_number_contract,
  max_iterations_limit | positive_number_contract,
  receipt_dir | safe_relative_path_contract,
  no_push_default | boolean_contract,
  slug_prefix | stable_id_contract,
  preferred_candidate_rules | non_empty_array_contract | StringList,
  skip_trust_boundary_rules | non_empty_array_contract | StringList,
  modes | non_empty_array_contract | Array LoopMode,
  stop_conditions | non_empty_array_contract | Array StopCondition,
  validation_commands | non_empty_array_contract | Array ValidationCommand,
  apply_recipes | non_empty_array_contract | Array ApplyRecipe,
} in

let PolicyShape = {
  version | non_empty_string_contract,
  schema | non_empty_string_contract,
  default_report | safe_relative_path_contract,
  default_packet_dir | safe_relative_path_contract,
  max_candidates | positive_number_contract,
  max_packet_findings | positive_number_contract,
  max_score_findings_per_rule | positive_number_contract,
  ignored_permanent_markers | non_empty_array_contract | StringList,
  verus_core | VerusCorePolicy,
  lean_option_b | LeanOptionBPolicy,
  critique_contract | CritiqueContract,
  rules | non_empty_array_contract | Array RuleWeight,
  loop | LoopPolicy,
} in

let policy_integrity_contract = std.contract.from_predicate (fun policy =>
  let rule_ids = entry_ids policy.rules in
  let mode_ids = std.array.map (fun mode => mode.name) policy.loop.modes in
  let stop_ids = entry_ids policy.loop.stop_conditions in
  let validation_ids = entry_ids policy.loop.validation_commands in
  entry_ids_unique policy.rules
  && entry_ids_unique policy.loop.stop_conditions
  && entry_ids_unique policy.loop.validation_commands
  && entry_ids_unique policy.loop.apply_recipes
  && unique_values mode_ids
  && contains_value mode_ids policy.loop.default_mode
  && policy.loop.default_max_iterations <= policy.loop.max_iterations_limit
  && policy.loop.no_push_default == true
  && policy.lean_option_b.nanoda_stack_size_bytes == 8388608
  && policy.lean_option_b.require_triple_kernel == true
  && policy.verus_core.require_ensures_on_pub_fn == true
  && policy.verus_core.forbid_vacuous_ensures_true == true
  && policy.critique_contract.forbid_trust_boundary_expansion == true
  && policy.critique_contract.forbid_spec_weakening == true
  && all_values_in ["dirty-tree", "trust-boundary-only", "push-disabled", "no-weakened-spec", "no-native-axioms"] stop_ids
  && all_values_in policy.loop.preferred_candidate_rules rule_ids
  && all_values_in policy.loop.skip_trust_boundary_rules rule_ids
  && std.array.all (fun command => all_values_in command.modes mode_ids) policy.loop.validation_commands
  && std.array.all (fun recipe => contains_value rule_ids recipe.rule_id) policy.loop.apply_recipes
  && std.array.all (fun recipe => contains_value validation_ids recipe.validation_gate) policy.loop.apply_recipes
  && all_values_in policy.critique_contract.progress_classifications policy.critique_contract.sublemma_classifications
  && all_values_in policy.critique_contract.blocked_classifications policy.critique_contract.sublemma_classifications
) in

{
  NonEmptyString = non_empty_string_contract,
  NonEmptyArray = non_empty_array_contract,
  NonNegativeNumber = non_negative_number_contract,
  PositiveNumber = positive_number_contract,
  Boolean = boolean_contract,
  StableId = stable_id_contract,
  SafeRelativePath = safe_relative_path_contract,
  RuleWeight = RuleWeight,
  LoopMode = LoopMode,
  StopCondition = StopCondition,
  ValidationCommand = ValidationCommand,
  ApplyRecipe = ApplyRecipe,
  LeanOptionBPolicy = LeanOptionBPolicy,
  VerusCorePolicy = VerusCorePolicy,
  CritiqueContract = CritiqueContract,
  LoopPolicy = LoopPolicy,
  Policy = PolicyShape,
  PolicyIntegrity = policy_integrity_contract,
}
