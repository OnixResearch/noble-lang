# Native Lattice Typed Nickel Workflow DAG for Noble's Multi-Target
# Verified RSI Synthesis Fleet (`noble-synth-rsi-fleet`: BLAKE3 + UTF-8 + HTTP/1.1 + DNS).
#
# Topology (33 nodes: 24 atomic shell stages, 6 native Condition gates, 3 native Merge collectors):
#
#   [Track A: Hostile-Input RFC 3629 UTF-8 AVX2 Validator (`utf8_validate_fast`, 506 B, 8 B stack)]
#     utf8_verify_dossier -> utf8_fast_kill -> utf8_gate_fast_kill (Condition)
#       [passed] -> utf8_oracle_distill  -+
#                -> utf8_certify_pack    -+-> utf8_merge (Merge)
#                -> utf8_zen5_bench      -+
#       [killed] -> utf8_fail_killed (fail-closed exit 1)
#
#   [Track B: Fail-Closed 1-Bit Tamper Control (`utf8_neg_1bit_tamper`, offset 0x037)]
#     utf8_fast_kill -> utf8_neg_fast_kill -> utf8_neg_gate (Condition)
#       [killed] -> utf8_neg_oracle_diagnose (live Lean 4.35 `noble-proof-oracle diagnose`; cert skipped!)
#       [leaked] -> utf8_neg_fail_leaked (fail-closed exit 1)
#
#   [Track C: Verified Self-Hosted BLAKE3 Compression (`blake3_compress_v2`, 427 B EVEX)]
#     utf8_zen5_bench -> blake3_fast_kill -> blake3_gate (Condition)
#       [passed] -> blake3_certify_pack -+-> blake3_merge (Merge)
#                -> blake3_zen5_bench   -+
#       [killed] -> blake3_fail_killed (fail-closed exit 1)
#     (Serialized after `utf8_zen5_bench` so pinned Zen 5 CPU 2 benchmarks never contend.)
#
#   [Track D: RFC 9112 Strict HTTP/1.1 Anti-Smuggling Parser (`http1_req_parse.nssa`)]
#     http1_verify_dossier -> http1_fast_kill -> http1_gate (Condition)
#       [passed] -> http1_certify
#       [killed] -> http1_fail_killed (fail-closed exit 1)
#
#   [Track E: RFC 1035 Strict DNS Anti-Loop Wire Parser (`dns_wire_parse.nssa`)]
#     dns_verify_dossier -> dns_fast_kill -> dns_gate (Condition)
#       [passed] -> dns_certify
#       [killed] -> dns_fail_killed (fail-closed exit 1)
#
#   [Final Multi-Target Fleet Merge & Verdict Gate]
#     (utf8_merge, utf8_neg_oracle_diagnose, blake3_merge, http1_certify, dns_certify)
#       -> fleet_merge_all (Merge) -> fleet_merge_verdict -> fleet_gate_verdict (Condition)
#         [pass] -> fleet_verified_pass
#         [fail] -> fleet_fail_closed (exit 1)
#
# Usage:
#   nickel typecheck workflows/noble-synth-rsi-fleet.ncl
#   nickel export workflows/noble-synth-rsi-fleet.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-synth-rsi-fleet.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-synth-rsi-fleet
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-synth-rsi-fleet --allow-local-effects --output json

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
  ++ "OUT_ROOT=\"${NOBLE_SYNTH_OUT_DIR:-artifacts/noble-synth-rsi-fleet}\"; "
  ++ "NWT=\"${NOBLE_WORKFLOW_TOOLS_BIN:-noble-workflow-tools}\"; "
  ++ "if ! command -v \"$NWT\" >/dev/null 2>&1; then "
  ++ "  if [ -x \"$REPO/target/release/noble-workflow-tools\" ]; then NWT=\"$REPO/target/release/noble-workflow-tools\"; "
  ++ "  elif [ -x \"$REPO/target/debug/noble-workflow-tools\" ]; then NWT=\"$REPO/target/debug/noble-workflow-tools\"; fi; "
  ++ "fi; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let synth = fun args =>
  prologue ++ "\"$NWT\" rsi-factory synth " ++ args
in

(
{
  meta = {
    name = "noble-synth-rsi-fleet",
    description = "Wave 21 Multi-Target Verified RSI Synthesis Fleet DAG: orchestrates frozen Dual-Spec Dossier verification, live AMD Zen 5 PROT_NONE + poisoned-stack fast-kill screening, live Lean 4.35 Proof Oracle diagnosis/distillation, M1 subsumption + W^X-clean SP 800-208 LMS .npkg certification, and pinned Zen 5 benchmarks vs clang 21.1.8 -O3 -march=native across BLAKE3, RFC 3629 UTF-8 AVX2, RFC 9112 HTTP/1.1, RFC 1035 DNS, and 1-bit tamper negative control.",
    created = "2026-12-11T03:45:00Z",
    modified = "2026-12-11T03:45:00Z",
  },
  nodes = [
    # Track A: UTF-8 AVX2 validator (ports 0..30)
    shell_node     0  "utf8_verify_dossier"      0  0 0,
    shell_node     1  "utf8_fast_kill"           4  1 0,
    condition_node 2  "utf8_gate_fast_kill"      8  ["passed", "killed"] 2 0,
    shell_node     3  "utf8_oracle_distill"      11 3 0,
    shell_node     4  "utf8_certify_pack"        15 3 1,
    shell_node     5  "utf8_zen5_bench"          19 3 2,
    shell_node     6  "utf8_fail_killed"         23 3 3,
    merge_node     7  "utf8_merge"               27 ["utf8_oracle_distill", "utf8_certify_pack", "utf8_zen5_bench"] 4 1,

    # Track B: UTF-8 1-bit tamper negative control (ports 31..45)
    shell_node     8  "utf8_neg_fast_kill"       31 1 4,
    condition_node 9  "utf8_neg_gate"            35 ["killed", "leaked"] 2 4,
    shell_node     10 "utf8_neg_oracle_diagnose" 38 3 4,
    shell_node     11 "utf8_neg_fail_leaked"     42 3 5,

    # Track C: BLAKE3 EVEX verified kernel (ports 46..67)
    shell_node     12 "blake3_fast_kill"         46 4 2,
    condition_node 13 "blake3_gate"              50 ["passed", "killed"] 5 2,
    shell_node     14 "blake3_certify_pack"      53 6 2,
    shell_node     15 "blake3_zen5_bench"        57 6 3,
    shell_node     16 "blake3_fail_killed"       61 6 4,
    merge_node     17 "blake3_merge"             65 ["blake3_certify_pack", "blake3_zen5_bench"] 7 2,

    # Track D: HTTP/1.1 RFC 9112 anti-smuggling parser (ports 68..86)
    shell_node     18 "http1_verify_dossier"     68 0 6,
    shell_node     19 "http1_fast_kill"          72 1 6,
    condition_node 20 "http1_gate"               76 ["passed", "killed"] 2 6,
    shell_node     21 "http1_certify"            79 3 6,
    shell_node     22 "http1_fail_killed"        83 3 7,

    # Track E: DNS RFC 1035 anti-loop wire parser (ports 87..105)
    shell_node     23 "dns_verify_dossier"       87 0 8,
    shell_node     24 "dns_fast_kill"            91 1 8,
    condition_node 25 "dns_gate"                 95 ["passed", "killed"] 2 8,
    shell_node     26 "dns_certify"              98 3 8,
    shell_node     27 "dns_fail_killed"          102 3 9,

    # Final Fleet Merge & Verdict Gate (ports 106..126)
    merge_node     28 "fleet_merge_all"          106 [
      "utf8_verified",
      "utf8_neg_diagnosed",
      "blake3_verified",
      "http1_verified",
      "dns_verified",
    ] 8 4,
    shell_node     29 "fleet_merge_verdict"      112 9 4,
    condition_node 30 "fleet_gate_verdict"       116 ["pass", "fail"] 10 4,
    shell_node     31 "fleet_verified_pass"      119 11 4,
    shell_node     32 "fleet_fail_closed"        123 11 5,
  ],
  edges = [
    # Track A (UTF-8)
    { source = 1,  target = 4  },  # utf8_verify_dossier -> utf8_fast_kill
    { source = 5,  target = 8  },  # utf8_fast_kill -> utf8_gate_fast_kill
    { source = 9,  target = 11 },  # passed -> utf8_oracle_distill
    { source = 9,  target = 15 },  # passed -> utf8_certify_pack
    { source = 9,  target = 19 },  # passed -> utf8_zen5_bench
    { source = 10, target = 23 },  # killed -> utf8_fail_killed
    { source = 12, target = 27 },  # utf8_oracle_distill -> utf8_merge[0]
    { source = 16, target = 28 },  # utf8_certify_pack -> utf8_merge[1]
    { source = 20, target = 29 },  # utf8_zen5_bench -> utf8_merge[2]

    # Track B (UTF-8 1-bit tamper control; runs after utf8_fast_kill builds screen binary)
    { source = 5,  target = 31 },  # utf8_fast_kill -> utf8_neg_fast_kill
    { source = 32, target = 35 },  # utf8_neg_fast_kill -> utf8_neg_gate
    { source = 36, target = 38 },  # killed -> utf8_neg_oracle_diagnose
    { source = 37, target = 42 },  # leaked -> utf8_neg_fail_leaked

    # Track C (BLAKE3; serialized after utf8_zen5_bench so pinned CPU 2 benchmarks never contend)
    { source = 20, target = 46 },  # utf8_zen5_bench -> blake3_fast_kill
    { source = 47, target = 50 },  # blake3_fast_kill -> blake3_gate
    { source = 51, target = 53 },  # passed -> blake3_certify_pack
    { source = 51, target = 57 },  # passed -> blake3_zen5_bench
    { source = 52, target = 61 },  # killed -> blake3_fail_killed
    { source = 54, target = 65 },  # blake3_certify_pack -> blake3_merge[0]
    { source = 58, target = 66 },  # blake3_zen5_bench -> blake3_merge[1]

    # Track D (HTTP/1.1)
    { source = 69, target = 72 },  # http1_verify_dossier -> http1_fast_kill
    { source = 73, target = 76 },  # http1_fast_kill -> http1_gate
    { source = 77, target = 79 },  # passed -> http1_certify
    { source = 78, target = 83 },  # killed -> http1_fail_killed

    # Track E (DNS)
    { source = 88, target = 91 },  # dns_verify_dossier -> dns_fast_kill
    { source = 92, target = 95 },  # dns_fast_kill -> dns_gate
    { source = 96, target = 98 },  # passed -> dns_certify
    { source = 97, target = 102 }, # killed -> dns_fail_killed

    # Final Fleet Merge -> Verdict -> Gate
    { source = 30,  target = 106 }, # utf8_merge -> fleet_merge_all[0]
    { source = 39,  target = 107 }, # utf8_neg_oracle_diagnose -> fleet_merge_all[1]
    { source = 67,  target = 108 }, # blake3_merge -> fleet_merge_all[2]
    { source = 80,  target = 109 }, # http1_certify -> fleet_merge_all[3]
    { source = 99,  target = 110 }, # dns_certify -> fleet_merge_all[4]
    { source = 111, target = 112 }, # fleet_merge_all -> fleet_merge_verdict
    { source = 113, target = 116 }, # fleet_merge_verdict -> fleet_gate_verdict
    { source = 117, target = 119 }, # pass -> fleet_verified_pass
    { source = 118, target = 123 }, # fail -> fleet_fail_closed
  ],
  configs = [
    # Track A configs (UTF-8)
    shell 0  60  (synth "verify-dossier --target utf8 --dossier tools/noble-spec-dossier/dossiers/parse-utf8.v1.json --out-dir \"$OUT_ROOT\""),
    shell 1  90  (synth "fast-kill --target utf8 --candidate utf8_validate_fast --baseline utf8_validate_v1 --trials 5120 --out-dir \"$OUT_ROOT\""),
    condition 2 [
      { label = "passed", predicate = "contains:synth-fast-kill:passed:utf8:utf8_validate_fast" },
      { label = "killed", predicate = "contains:synth-fast-kill:killed:" },
    ],
    shell 3  60  (synth "oracle-diagnose --target utf8 --tag utf8_distill --out-dir \"$OUT_ROOT\""),
    shell 4  90  (synth "certify-and-pack --target utf8 --candidate utf8_validate_fast --baseline utf8_validate_v1 --dossier tools/noble-spec-dossier/dossiers/parse-utf8.v1.json --out-dir \"$OUT_ROOT\""),
    shell 5  120 (synth "zen5-bench --target utf8 --candidate utf8_validate_fast --baseline utf8_validate_v1 --msg-len 4096 --samples 41 --iters 4000 --out-dir \"$OUT_ROOT\""),
    shell 6  15  (prologue ++ "echo 'noble-synth-fleet:UTF8_KILLED' >&2; exit 1"),
    merge 7 "collect" ["utf8_oracle_distill", "utf8_certify_pack", "utf8_zen5_bench"],

    # Track B configs (UTF-8 1-bit tamper control)
    shell 8  60  (synth "fast-kill --target utf8 --candidate utf8_neg_1bit_tamper --baseline utf8_validate_v1 --trials 5120 --out-dir \"$OUT_ROOT\""),
    condition 9 [
      { label = "killed", predicate = "contains:synth-fast-kill:killed:" },
      { label = "leaked", predicate = "contains:synth-fast-kill:passed:" },
    ],
    shell 10 60  (synth "oracle-diagnose --target utf8 --tag utf8_neg_tamper --tamper --out-dir \"$OUT_ROOT\""),
    shell 11 15  (prologue ++ "echo 'noble-synth-fleet:TAMPER_LEAKED' >&2; exit 1"),

    # Track C configs (BLAKE3)
    shell 12 60  (synth "fast-kill --target blake3 --candidate blake3_compress_v2 --baseline blake3_compress_v1 --out-dir \"$OUT_ROOT\""),
    condition 13 [
      { label = "passed", predicate = "contains:synth-fast-kill:passed:blake3:blake3_compress_v2" },
      { label = "killed", predicate = "contains:synth-fast-kill:killed:" },
    ],
    shell 14 90  (synth "certify-and-pack --target blake3 --candidate blake3_compress_v2 --baseline blake3_compress_v1 --out-dir \"$OUT_ROOT\""),
    shell 15 120 (synth "zen5-bench --target blake3 --candidate blake3_compress_v2 --baseline blake3_compress_v1 --out-dir \"$OUT_ROOT\""),
    shell 16 15  (prologue ++ "echo 'noble-synth-fleet:BLAKE3_KILLED' >&2; exit 1"),
    merge 17 "collect" ["blake3_certify_pack", "blake3_zen5_bench"],

    # Track D configs (HTTP/1.1)
    shell 18 60  (synth "verify-dossier --target http1 --dossier tools/noble-spec-dossier/dossiers/parse-http1.v1.json --out-dir \"$OUT_ROOT\""),
    shell 19 60  (synth "fast-kill --target http1 --candidate http1_req_parse_v1 --dossier tools/noble-spec-dossier/dossiers/parse-http1.v1.json --out-dir \"$OUT_ROOT\""),
    condition 20 [
      { label = "passed", predicate = "contains:synth-fast-kill:passed:http1:http1_req_parse_v1" },
      { label = "killed", predicate = "contains:synth-fast-kill:killed:" },
    ],
    shell 21 60  (synth "certify-and-pack --target http1 --candidate http1_req_parse_v1 --dossier tools/noble-spec-dossier/dossiers/parse-http1.v1.json --out-dir \"$OUT_ROOT\""),
    shell 22 15  (prologue ++ "echo 'noble-synth-fleet:HTTP1_KILLED' >&2; exit 1"),

    # Track E configs (DNS)
    shell 23 60  (synth "verify-dossier --target dns --dossier tools/noble-spec-dossier/dossiers/parse-dns.v1.json --out-dir \"$OUT_ROOT\""),
    shell 24 60  (synth "fast-kill --target dns --candidate dns_wire_parse_v1 --dossier tools/noble-spec-dossier/dossiers/parse-dns.v1.json --out-dir \"$OUT_ROOT\""),
    condition 25 [
      { label = "passed", predicate = "contains:synth-fast-kill:passed:dns:dns_wire_parse_v1" },
      { label = "killed", predicate = "contains:synth-fast-kill:killed:" },
    ],
    shell 26 60  (synth "certify-and-pack --target dns --candidate dns_wire_parse_v1 --dossier tools/noble-spec-dossier/dossiers/parse-dns.v1.json --out-dir \"$OUT_ROOT\""),
    shell 27 15  (prologue ++ "echo 'noble-synth-fleet:DNS_KILLED' >&2; exit 1"),

    # Final Fleet Merge & Verdict Gate configs
    merge 28 "collect" [
      "utf8_verified",
      "utf8_neg_diagnosed",
      "blake3_verified",
      "http1_verified",
      "dns_verified",
    ],
    shell 29 30  (synth "merge-verdict --out-dir \"$OUT_ROOT\""),
    condition 30 [
      { label = "pass", predicate = "contains:fleet-verdict:passed" },
      { label = "fail", predicate = "contains:fleet-verdict:failed" },
    ],
    shell 31 15  (prologue ++ "echo 'noble-synth-rsi-fleet:VERIFIED_PASS'; cat \"$OUT_ROOT/fleet-verdict.json\""),
    shell 32 15  (prologue ++ "echo 'noble-synth-rsi-fleet:FAIL_CLOSED' >&2; exit 1"),
  ],
} | Workflow
)
