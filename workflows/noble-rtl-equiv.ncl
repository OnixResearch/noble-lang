# Native Lattice Typed Nickel Workflow DAG for Formal Yosys 0.62 RTL Equivalence
# Checking (Lean-Extracted Golden Netlists vs Synthesizable RTL & Post-synth_ecp5
# Lattice ECP5 Gate Netlists + 1-Bit Mutant Fail-Closed Negative Control).
#
# Topology:
#   pre_synth_equiv (Node 0: Yosys 0.62 equiv_make + equiv_induct + equiv_status -assert
#                    on all 4 ECP5 kernels: golden_netlists.v vs noble_kernels_rtl.v)
#   post_synth_ecp5_equiv (Node 1: Yosys 0.62 synth_ecp5 + techmap ECP5 cells_sim.v +
#                          equiv_make + equiv_induct + equiv_status -assert on all 4 kernels)
#   mutant_negative_control (Node 2: 1-bit mutant fail-closed control pre- AND post-synth_ecp5;
#                            MUST fail equiv_status -assert with unproven $equiv cells)
#         |                             |                             |
#         +-----------------------------+-----------------------------+
#                                       |
#                                       v
#                       merge_equiv_verdicts (Merge, Node 3)
#                                       |
#                                       v
#                       summarize_verdict (Node 4: verify all 3 stage tokens)
#                                       |
#                                       v
#                       gate_equiv_verdict (Condition, Node 5)
#                             |                         |
#                         [passed]                   [denied]
#                             v                         v
#                   emit_equiv_pass (Node 6)   fail_closed_denied (Node 7)
#
# Soundness & Hygiene Invariants:
#   - Formal sequential equivalence (`equiv_make` + `equiv_induct` + `equiv_status -assert`)
#     for all 4 ECP5 kernels (`noble_fnv1a_hash_u8`, `noble_rfc1071_cksum_u8`,
#     `noble_k1_axi_stream`, `noble_chacha20_qr_rtl`).
#   - Mandatory 1-bit mutant fail-closed control (`mutant_noble_fnv1a_hash_u8_1bit`)
#     both pre-synthesis and post-`synth_ecp5`.
#   - Zero host-local absolute user or scratch paths.

let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number,
  label | String,
  x | Number,
  y | Number,
  input_ports | Array Port,
  output_ports | Array Port,
} in
let Edge = { source | Number, target | Number } in
let EnvVar = { key | String, value | String } in
let ConditionBranch = { label | String, predicate | String } in
let NodeConfig = {
  node_id | Number,
  kind | String,
  command | String,
  cwd | Array String,
  env | Array EnvVar,
  timeout_secs | Number,
  pipe_stdin | Bool,
  condition_branches | Array ConditionBranch | optional,
  merge_policy | String | optional,
  merge_required_inputs | Array String | optional,
} in
let Meta = { name | String, description | String, created | String, modified | String } in
let Workflow = {
  meta | Meta,
  nodes | Array Node,
  edges | Array Edge,
  configs | Array NodeConfig,
} in

let shell_node = fun node_id node_label first_port column row =>
  {
    id = node_id,
    label = node_label,
    x = column * 28,
    y = row * 10,
    input_ports = [ { id = first_port, label = "stdin", type_tag = "string" } ],
    output_ports = [
      { id = first_port + 1, label = "stdout", type_tag = "string" },
      { id = first_port + 2, label = "stderr", type_tag = "string" },
      { id = first_port + 3, label = "exit", type_tag = "exitcode" },
    ],
  }
in

let merge_node = fun node_id node_label first_port input_labels column row =>
  let n = std.array.length input_labels in
  {
    id = node_id,
    label = node_label,
    x = column * 28,
    y = row * 10,
    input_ports =
      std.array.map_with_index
        (fun i input => { id = first_port + i, label = input, type_tag = "any" })
        input_labels,
    output_ports = [ { id = first_port + n, label = "merged", type_tag = "any" } ],
  }
in

let condition_node = fun node_id node_label first_port branch_labels column row =>
  {
    id = node_id,
    label = node_label,
    x = column * 28,
    y = row * 10,
    input_ports = [ { id = first_port, label = "in", type_tag = "string" } ],
    output_ports =
      std.array.map_with_index
        (fun i lbl => { id = first_port + 1 + i, label = lbl, type_tag = "string" })
        branch_labels,
  }
in

let base_config = fun nid => {
  node_id = nid,
  command = "",
  cwd = [],
  env = [],
  timeout_secs = 120,
  pipe_stdin = true,
} in

let shell = fun nid timeout cmd =>
  base_config nid & { kind = "shell", timeout_secs | force = timeout, command | force = cmd }
in

let merge = fun nid policy inputs =>
  base_config nid & { kind = "merge", merge_policy = policy, merge_required_inputs = inputs }
in

let condition = fun nid branches =>
  base_config nid & { kind = "condition", condition_branches = branches }
in

let prologue =
  "set -eu; "
  ++ "REPO=\"${NOBLE_REPO_ROOT:-$PWD}\"; cd \"$REPO\"; "
  ++ "YOSYS=\"${YOSYS_BIN:-yosys}\"; "
  ++ "GOLD=\"tools/noble-rtl/golden_netlists.v\"; "
  ++ "GATE=\"tools/noble-rtl/noble_kernels_rtl.v\"; "
in

let pre_synth_equiv_cmd =
  prologue
  ++ "for k in noble_fnv1a_hash_u8 noble_rfc1071_cksum_u8 noble_k1_axi_stream noble_chacha20_qr_rtl; do "
  ++ "  \"$YOSYS\" -q -p \""
  ++ "    read_verilog -sv $GOLD; hierarchy -check -top golden_$k; proc; opt; async2sync; opt; rename golden_$k gold; design -stash gold; "
  ++ "    read_verilog -sv $GATE; hierarchy -check -top $k; proc; opt; async2sync; opt; rename $k gate; design -stash gate; "
  ++ "    design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
  ++ "    equiv_make gold gate equiv_$k; hierarchy -top equiv_$k; prep -top equiv_$k; "
  ++ "    equiv_simple; equiv_induct -seq 5; equiv_status -assert"
  ++ "  \"; "
  ++ "  echo \"PRE_SYNTH_EQUIV_PASS kernel=$k\"; "
  ++ "done; "
  ++ "echo \"RTL_EQUIV_STAGE_PRE_SYNTH_OK\""
in

let post_synth_ecp5_equiv_cmd =
  prologue
  ++ "WORK=\"$(mktemp -d)\"; trap 'rm -rf \"$WORK\"' EXIT; "
  ++ "printf 'strash\\n&get -n\\n&fraig\\n&put\\nmap\\n' > \"$WORK/fraig.abc\"; "
  # Kernel 1: noble_fnv1a_hash_u8 (ECP5 CCU2C + LUT4 + TRELLIS_FF via synth_ecp5)
  ++ "\"$YOSYS\" -q -p \""
  ++ "  read_verilog -sv $GOLD; hierarchy -check -top golden_noble_fnv1a_hash_u8; proc; opt; async2sync; opt; "
  ++ "  rename -hide w:xored_w w:next_hash_w; rename golden_noble_fnv1a_hash_u8 gold; design -stash gold; "
  ++ "  read_verilog -lib -specify +/ecp5/cells_sim.v +/ecp5/cells_bb.v; read_verilog -sv $GATE; "
  ++ "  hierarchy -check -top noble_fnv1a_hash_u8; proc; opt; wreduce; peepopt; opt_clean; "
  ++ "  setattr -set keep 1 w:s1_valid w:s1_byte w:s1_last w:hash_acc w:out_valid w:out_val w:out_last; "
  ++ "  synth_ecp5 -top noble_fnv1a_hash_u8 -run map_ram:; "
  ++ "  techmap -autoproc -map +/ecp5/cells_sim.v; flatten; "
  ++ "  rename -hide w:*TRELLIS_FF* w:*LUT4* w:*CCU2C* w:*PFUMX* w:*L6MUX* w:xored_w w:next_hash_w; "
  ++ "  opt; async2sync; opt; setattr -unset keep w:*; rename noble_fnv1a_hash_u8 gate; design -stash gate; "
  ++ "  design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
  ++ "  equiv_make gold gate equiv_fnv1a; hierarchy -top equiv_fnv1a; proc; opt; techmap; opt; aigmap; opt; "
  ++ "  abc -g AND -script $WORK/fraig.abc; opt; equiv_simple; equiv_induct -seq 2; equiv_status -assert"
  ++ "\"; echo \"POST_SYNTH_ECP5_EQUIV_PASS kernel=noble_fnv1a_hash_u8\"; "
  # Kernel 2: noble_rfc1071_cksum_u8
  ++ "\"$YOSYS\" -q -p \""
  ++ "  read_verilog -sv $GOLD; hierarchy -check -top golden_noble_rfc1071_cksum_u8; proc; opt; async2sync; opt; "
  ++ "  rename golden_noble_rfc1071_cksum_u8 gold; design -stash gold; "
  ++ "  read_verilog -sv $GATE; hierarchy -check -top noble_rfc1071_cksum_u8; proc; opt; "
  ++ "  setattr -set keep 1 w:acc_r w:s1_valid w:s1_raw_sum w:s1_last w:out_valid w:out_val w:out_last; "
  ++ "  synth_ecp5 -top noble_rfc1071_cksum_u8; setattr -unset keep w:*; "
  ++ "  techmap -autoproc -map +/ecp5/cells_sim.v; opt; async2sync; opt; flatten; "
  ++ "  rename noble_rfc1071_cksum_u8 gate; design -stash gate; "
  ++ "  design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
  ++ "  equiv_make gold gate equiv_rfc1071; hierarchy -top equiv_rfc1071; proc; opt; "
  ++ "  equiv_simple; equiv_induct -seq 2; equiv_status -assert"
  ++ "\"; echo \"POST_SYNTH_ECP5_EQUIV_PASS kernel=noble_rfc1071_cksum_u8\"; "
  # Kernel 3: noble_k1_axi_stream
  ++ "\"$YOSYS\" -q -p \""
  ++ "  read_verilog -sv $GOLD; hierarchy -check -top golden_noble_k1_axi_stream; proc; opt; async2sync; opt; "
  ++ "  rename golden_noble_k1_axi_stream gold; design -stash gold; "
  ++ "  read_verilog -sv $GATE; hierarchy -check -top noble_k1_axi_stream; proc; opt; "
  ++ "  setattr -set keep 1 w:s1_valid w:s1_match w:s1_last w:acc w:s2_valid w:s2_count w:s2_last w:out_valid w:out_data w:out_last; "
  ++ "  synth_ecp5 -top noble_k1_axi_stream; setattr -unset keep w:*; "
  ++ "  techmap -autoproc -map +/ecp5/cells_sim.v; opt; async2sync; opt; flatten; "
  ++ "  rename noble_k1_axi_stream gate; design -stash gate; "
  ++ "  design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
  ++ "  equiv_make gold gate equiv_k1; hierarchy -top equiv_k1; proc; opt; "
  ++ "  equiv_simple; equiv_induct -seq 2; equiv_status -assert"
  ++ "\"; echo \"POST_SYNTH_ECP5_EQUIV_PASS kernel=noble_k1_axi_stream\"; "
  # Kernel 4: noble_chacha20_qr_rtl
  ++ "\"$YOSYS\" -q -p \""
  ++ "  read_verilog -sv $GOLD; hierarchy -check -top golden_noble_chacha20_qr_rtl; proc; opt; async2sync; opt; "
  ++ "  rename golden_noble_chacha20_qr_rtl gold; design -stash gold; "
  ++ "  read_verilog -sv $GATE; hierarchy -check -top noble_chacha20_qr_rtl; proc; opt; "
  ++ "  setattr -set keep 1 w:s1_valid w:s1_last w:s1_a w:s1_b w:s1_c w:s1_d w:s2_valid w:s2_last w:s2_a w:s2_b w:s2_c w:s2_d w:s3_valid w:s3_last w:s3_a w:s3_b w:s3_c w:s3_d w:out_valid w:out_last w:out_a w:out_b w:out_c w:out_d; "
  ++ "  synth_ecp5 -top noble_chacha20_qr_rtl; setattr -unset keep w:*; "
  ++ "  techmap -autoproc -map +/ecp5/cells_sim.v; opt; async2sync; opt; flatten; "
  ++ "  rename noble_chacha20_qr_rtl gate; design -stash gate; "
  ++ "  design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
  ++ "  equiv_make gold gate equiv_chacha20; hierarchy -top equiv_chacha20; proc; opt; "
  ++ "  equiv_simple; equiv_induct -seq 5; equiv_status -assert"
  ++ "\"; echo \"POST_SYNTH_ECP5_EQUIV_PASS kernel=noble_chacha20_qr_rtl\"; "
  ++ "echo \"RTL_EQUIV_STAGE_POST_SYNTH_OK\""
in

let mutant_negative_control_cmd =
  prologue
  ++ "WORK=\"$(mktemp -d)\"; trap 'rm -rf \"$WORK\"' EXIT; "
  ++ "printf 'strash\\n&get -n\\n&fraig\\n&put\\nmap\\n' > \"$WORK/fraig.abc\"; "
  # Negative control 1: pre-synth 1-bit mutant MUST fail equiv_status -assert
  ++ "if \"$YOSYS\" -q -p \""
  ++ "  read_verilog -sv $GOLD; hierarchy -check -top golden_noble_fnv1a_hash_u8; proc; opt; async2sync; opt; rename golden_noble_fnv1a_hash_u8 gold; design -stash gold; "
  ++ "  read_verilog -sv $GOLD; hierarchy -check -top mutant_noble_fnv1a_hash_u8_1bit; proc; opt; async2sync; opt; rename mutant_noble_fnv1a_hash_u8_1bit gate; design -stash gate; "
  ++ "  design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
  ++ "  equiv_make gold gate equiv_mutant_pre; hierarchy -top equiv_mutant_pre; prep -top equiv_mutant_pre; "
  ++ "  equiv_simple; equiv_induct -seq 5; equiv_status -assert"
  ++ "\" 2>/dev/null; then "
  ++ "  echo \"RTL_EQUIV_DENIED pre-synth 1-bit mutant unexpectedly passed\"; exit 0; "
  ++ "fi; "
  ++ "echo \"MUTANT_PRE_SYNTH_REJECTED_OK\"; "
  # Negative control 2: post-synth_ecp5 1-bit mutant MUST fail equiv_status -assert
  ++ "if \"$YOSYS\" -q -p \""
  ++ "  read_verilog -sv $GOLD; hierarchy -check -top golden_noble_fnv1a_hash_u8; proc; opt; async2sync; opt; "
  ++ "  rename -hide w:xored_w w:next_hash_w; rename golden_noble_fnv1a_hash_u8 gold; design -stash gold; "
  ++ "  read_verilog -lib -specify +/ecp5/cells_sim.v +/ecp5/cells_bb.v; read_verilog -sv $GOLD; "
  ++ "  hierarchy -check -top mutant_noble_fnv1a_hash_u8_1bit; proc; opt; wreduce; peepopt; opt_clean; "
  ++ "  setattr -set keep 1 w:s1_valid w:s1_byte w:s1_last w:hash_acc w:out_valid w:out_val w:out_last; "
  ++ "  synth_ecp5 -top mutant_noble_fnv1a_hash_u8_1bit -run map_ram:; "
  ++ "  techmap -autoproc -map +/ecp5/cells_sim.v; flatten; "
  ++ "  rename -hide w:*TRELLIS_FF* w:*LUT4* w:*CCU2C* w:*PFUMX* w:*L6MUX* w:xored_w w:next_hash_w; "
  ++ "  opt; async2sync; opt; setattr -unset keep w:*; rename mutant_noble_fnv1a_hash_u8_1bit gate; design -stash gate; "
  ++ "  design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
  ++ "  equiv_make gold gate equiv_mutant_post; hierarchy -top equiv_mutant_post; proc; opt; techmap; opt; aigmap; opt; "
  ++ "  abc -g AND -script $WORK/fraig.abc; opt; equiv_simple; equiv_induct -seq 2; equiv_status -assert"
  ++ "\" 2>/dev/null; then "
  ++ "  echo \"RTL_EQUIV_DENIED post-synth_ecp5 1-bit mutant unexpectedly passed\"; exit 0; "
  ++ "fi; "
  ++ "echo \"MUTANT_POST_SYNTH_REJECTED_OK\"; "
  ++ "echo \"RTL_EQUIV_STAGE_MUTANT_OK\""
in

let summarize_verdict_cmd =
  prologue
  ++ "merged=$(cat); "
  ++ "for tag in RTL_EQUIV_STAGE_PRE_SYNTH_OK RTL_EQUIV_STAGE_POST_SYNTH_OK RTL_EQUIV_STAGE_MUTANT_OK; do "
  ++ "  case \"$merged\" in *\"$tag\"*) ;; *) echo \"RTL_EQUIV_DENIED missing $tag\"; exit 0;; esac; "
  ++ "done; "
  ++ "echo \"$merged\"; "
  ++ "echo \"RTL_EQUIV_ALL_VERDICTS status=PASS kernels=4/4 mutants_rejected=2/2\""
in

let emit_pass_cmd =
  prologue
  ++ "cat; printf '\\nNOBLE_RTL_EQUIV_WORKFLOW_PASS\\n'"
in

let fail_closed_cmd =
  prologue
  ++ "cat >&2; echo \"NOBLE_RTL_EQUIV_WORKFLOW_DENIED\" >&2; exit 1"
in

(
{
  meta = {
    name = "noble-rtl-equiv",
    description = "Formal Yosys 0.62 sequential equivalence gate comparing Lean-extracted golden netlists against synthesizable RTL and post-synth_ecp5 Lattice ECP5 gate netlists for all 4 ECP5 kernels, plus fail-closed 1-bit mutant negative controls.",
    created = "2026-12-16T00:00:00Z",
    modified = "2026-12-16T00:00:00Z",
  },
  nodes = [
    shell_node 0 "pre_synth_equiv" 0 0 0,
    shell_node 1 "post_synth_ecp5_equiv" 4 0 1,
    shell_node 2 "mutant_negative_control" 8 0 2,
    merge_node 3 "merge_equiv_verdicts" 12 [ "pre_synth", "post_synth_ecp5", "mutant_control" ] 1 1,
    shell_node 4 "summarize_verdict" 16 2 1,
    condition_node 5 "gate_equiv_verdict" 20 [ "passed", "denied" ] 3 1,
    shell_node 6 "emit_equiv_pass" 23 4 0,
    shell_node 7 "fail_closed_denied" 27 4 2,
  ],
  edges = [
    { source = 1, target = 12 },
    { source = 5, target = 13 },
    { source = 9, target = 14 },
    { source = 15, target = 16 },
    { source = 17, target = 20 },
    { source = 21, target = 23 },
    { source = 22, target = 27 },
  ],
  configs = [
    shell 0 180 pre_synth_equiv_cmd,
    shell 1 300 post_synth_ecp5_equiv_cmd,
    shell 2 180 mutant_negative_control_cmd,
    merge 3 "collect" [ "pre_synth", "post_synth_ecp5", "mutant_control" ],
    shell 4 60 summarize_verdict_cmd,
    condition 5 [
      { label = "passed", predicate = "contains:RTL_EQUIV_ALL_VERDICTS status=PASS" },
      { label = "denied", predicate = "contains:RTL_EQUIV_DENIED" },
    ],
    shell 6 60 emit_pass_cmd,
    shell 7 60 fail_closed_cmd,
  ],
} | Workflow
)
