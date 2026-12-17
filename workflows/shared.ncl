# Shared typed Lattice workflow primitives for Noble Nickel DAGs.
#
# Provides canonical contracts (`Port`, `Node`, `Edge`, `EnvVar`, `ConditionBranch`,
# `NodeConfig`, `Meta`, `Workflow`) and pure constructors (`shell_node`, `merge_node`,
# `condition_node`, `shell_config`, `merge_config`, `condition_config`) so Noble
# workflows share a single fail-closed DAG vocabulary without duplicating boilerplate.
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

  port = fun p_id p_label p_type =>
    {
      id = p_id,
      label = p_label,
      type_tag = p_type,
    },

  edge = fun src dst =>
    {
      source = src,
      target = dst,
    },

  shell_node = fun n_id n_label col row base_port =>
    {
      id = n_id,
      label = n_label,
      x = col * 260,
      y = row * 120,
      input_ports = [
        { id = base_port, label = "stdin", type_tag = "string" },
      ],
      output_ports = [
        { id = base_port + 1, label = "stdout", type_tag = "string" },
        { id = base_port + 2, label = "stderr", type_tag = "string" },
        { id = base_port + 3, label = "exit", type_tag = "exitcode" },
      ],
    },

  merge_node = fun n_id n_label col row in_ports out_port_id =>
    {
      id = n_id,
      label = n_label,
      x = col * 260,
      y = row * 120,
      input_ports = in_ports,
      output_ports = [
        { id = out_port_id, label = "merged", type_tag = "any" },
      ],
    },

  condition_node = fun n_id n_label col row in_port_id pass_port_id fail_port_id =>
    {
      id = n_id,
      label = n_label,
      x = col * 260,
      y = row * 120,
      input_ports = [
        { id = in_port_id, label = "in", type_tag = "string" },
      ],
      output_ports = [
        { id = pass_port_id, label = "pass", type_tag = "string" },
        { id = fail_port_id, label = "fail", type_tag = "string" },
      ],
    },

  shell_config = fun nid env_vars timeout pipe cmd =>
    {
      node_id = nid,
      kind = "shell",
      command = cmd,
      cwd = [],
      env = env_vars,
      timeout_secs = timeout,
      pipe_stdin = pipe,
    },

  merge_config = fun nid req_inputs =>
    {
      node_id = nid,
      kind = "merge",
      command = "",
      cwd = [],
      env = [],
      timeout_secs = 60,
      pipe_stdin = false,
      merge_policy = "collect",
      merge_required_inputs = req_inputs,
    },

  condition_config = fun nid branches =>
    {
      node_id = nid,
      kind = "condition",
      command = "",
      cwd = [],
      env = [],
      timeout_secs = 60,
      pipe_stdin = false,
      condition_branches = branches,
    },

  fail_closed_branches = [
    { label = "pass", predicate = "contains:GATE_PASS" },
    { label = "fail", predicate = "contains:GATE_FAIL" },
  ],
}
