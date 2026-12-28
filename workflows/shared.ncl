# Shared typed Lattice workflow primitives for Noble Nickel DAGs.
#
# Re-exports canonical contracts (`Port`, `Node`, `Edge`, `EnvVar`, `ConditionBranch`,
# `NodeConfig`, `Meta`, `Workflow`) and pure constructors from `workflows/lib/common.ncl`.
let common = import "lib/common.ncl" in
{
  Port = common.Port,
  Node = common.Node,
  Edge = common.Edge,
  EnvVar = common.EnvVar,
  ConditionBranch = common.ConditionBranch,
  NodeConfig = common.NodeConfig,
  Meta = common.Meta,
  Workflow = common.Workflow,
  port = common.port,
  edge = common.edge,
  shell_node = common.shell_node,
  merge_node = common.merge_node,
  condition_node = common.condition_node,
  shell_config = common.shell_config,
  merge_config = common.merge_config,
  condition_config = common.condition_config,
  fail_closed_branches = common.fail_closed_branches,
}
