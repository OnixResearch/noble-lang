# Shared typed Lattice workflow primitives for Noble Nickel DAGs.
#
# Single canonical source of truth for Lattice workflow contracts (`Port`, `Node`,
# `Edge`, `EnvVar`, `ConditionBranch`, `NodeConfig`, `Meta`, `Workflow`) and pure
# node/config constructors shared across `workflows/*.ncl`.
let mk_port = fun p_id p_label p_type =>
  { id = p_id, label = p_label, type_tag = p_type }
in
let mk_node = fun x_step y_step n_id n_label col row in_ports out_ports =>
  {
    id = n_id,
    label = n_label,
    x = col * x_step,
    y = row * y_step,
    input_ports = in_ports,
    output_ports = out_ports,
  }
in
let shell_inputs = fun base_port => [mk_port base_port "stdin" "string"] in
let shell_outputs = fun base_port => [
  mk_port (base_port + 1) "stdout" "string",
  mk_port (base_port + 2) "stderr" "string",
  mk_port (base_port + 3) "exit" "exitcode",
] in
let mk_indexed_ports = fun first_port labels ty =>
  std.array.map_with_index (fun i lbl => mk_port (first_port + i) lbl ty) labels
in
let mk_config = fun nid kind_str cmd env_vars timeout pipe =>
  {
    node_id = nid,
    kind = kind_str,
    command = cmd,
    cwd = [],
    env = env_vars,
    timeout_secs = timeout,
    pipe_stdin = pipe,
  }
in
{
  Port = {
    id | Number,
    label | String,
    type_tag | String,
  },

  Node = {
    id | Number,
    label | String,
    x | Number,
    y | Number,
    input_ports | Array Port,
    output_ports | Array Port,
  },

  Edge = {
    source | Number,
    target | Number,
  },

  EnvVar = {
    key | String,
    value | String,
  },

  ConditionBranch = {
    label | String,
    predicate | String,
  },

  NodeConfig = {
    node_id | Number,
    kind | String,
    command | String,
    cwd | Array String,
    env | Array EnvVar,
    timeout_secs | Number,
    pipe_stdin | Bool,
    merge_policy | String | optional,
    merge_required_inputs | Array String | optional,
    condition_branches | Array ConditionBranch | optional,
  },

  Meta = {
    name | String,
    description | String,
    created | String,
    modified | String,
  },

  Workflow = {
    meta | Meta,
    nodes | Array Node,
    edges | Array Edge,
    configs | Array NodeConfig,
  },

  port = mk_port,

  edge = fun src dst =>
    {
      source = src,
      target = dst,
    },

  # Wide-grid (260x120) constructors (used via `workflows/shared.ncl`).
  shell_node = fun n_id n_label col row base_port =>
    mk_node 260 120 n_id n_label col row (shell_inputs base_port) (shell_outputs base_port),

  merge_node = fun n_id n_label col row in_ports out_port_id =>
    mk_node 260 120 n_id n_label col row in_ports [mk_port out_port_id "merged" "any"],

  condition_node = fun n_id n_label col row in_port_id pass_port_id fail_port_id =>
    mk_node
      260
      120
      n_id
      n_label
      col
      row
      [mk_port in_port_id "in" "string"]
      [mk_port pass_port_id "pass" "string", mk_port fail_port_id "fail" "string"],

  shell_config = fun nid env_vars timeout pipe cmd =>
    mk_config nid "shell" cmd env_vars timeout pipe,

  merge_config = fun nid req_inputs =>
    (mk_config nid "merge" "" [] 60 false)
    & {
      merge_policy = "collect",
      merge_required_inputs = req_inputs,
    },

  condition_config = fun nid branches =>
    (mk_config nid "condition" "" [] 60 false)
    & {
      condition_branches = branches,
    },

  fail_closed_branches = [
    { label = "pass", predicate = "contains:GATE_PASS" },
    { label = "fail", predicate = "contains:GATE_FAIL" },
  ],

  # Compact-grid (28x10) constructors (used by standalone DAG workflows).
  compact_node = fun n_id n_label col row in_ports out_ports =>
    mk_node 28 10 n_id n_label col row in_ports out_ports,

  compact_shell_node = fun n_id n_label first_port col row =>
    mk_node 28 10 n_id n_label col row (shell_inputs first_port) (shell_outputs first_port),

  compact_merge_node = fun n_id n_label first_port input_labels col row =>
    let n = std.array.length input_labels in
    mk_node
      28
      10
      n_id
      n_label
      col
      row
      (mk_indexed_ports first_port input_labels "any")
      [mk_port (first_port + n) "merged" "any"],

  compact_condition_node = fun n_id n_label first_port branch_labels col row =>
    mk_node
      28
      10
      n_id
      n_label
      col
      row
      [mk_port first_port "in" "string"]
      (mk_indexed_ports (first_port + 1) branch_labels "string"),

  shell = fun nid timeout cmd =>
    mk_config nid "shell" cmd [] timeout true,

  merge = fun default_timeout nid policy inputs =>
    (mk_config nid "merge" "" [] default_timeout true)
    & {
      merge_policy = policy,
      merge_required_inputs = inputs,
    },

  condition = fun default_timeout nid branches =>
    (mk_config nid "condition" "" [] default_timeout true)
    & {
      condition_branches = branches,
    },

  compact_config = fun nid kind_str cmd timeout =>
    mk_config nid kind_str cmd [] timeout true,

  run_repo_shell = fun nid timeout cmd =>
    mk_config nid "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd) [] timeout true,
}
