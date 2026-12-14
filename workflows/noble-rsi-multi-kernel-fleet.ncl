# Native Lattice Typed Nickel Workflow DAG for Noble's Wave 26 Track 4
# Autonomous Multi-Kernel RSI Superoptimizer Factory (`noble-rsi-multi-kernel-fleet`).
#
# Fleet Coverage (5 flagship crypto & hostile-input parser kernels + 6 fail-closed negative controls):
#   1. `blake3_compress`    (`blake3_compress_v1` -> `blake3_compress_v2`, 473 B -> 427 B, 8 B stack)
#   2. `poly1305_mac`       (`wave15_poly1305_mac` -> `wave16_poly1305_fast`, 3198 B -> 454 B, 256 B -> 72 B stack)
#   3. `utf8_validate_simd` (`utf8_validate_v1` -> `utf8_validate_fast`, 422 B -> 506 B, 8 B stack)
#   4. `http1_req_parse`    (`clang-branching` -> `http1_smuggling_gate_fast`, 89 B reflective, 8 B stack)
#   5. `dns_wire_parse`     (`clang-branching` -> `dns_ptr_loop_gate_fast`, 85 B reflective, 8 B stack)
#
# Per-Kernel 5 Hard Admission Locks (orchestrated with native Lattice Condition & Merge nodes):
#   Lock 1: Frozen Dual-Spec Dossier (`behavioral_lean_v2`, 100% mutation kill rate, `E_SPEC_WRITE_FORBIDDEN`)
#   Lock 4: Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack parity (>= 5,000 calls)
#   Lock 2: M1 Contract Subsumption (`preconditionImplies` + `checkSubsumption`, `E_SUBSUMPTION_STRONGER_PRECONDITION`)
#   Lock 3: Lean 4.35 Proof Pin + W^X-clean `.so`/`.npkg` + SP 800-208 LMS + `noble-witness-check verify-npkg`
#   Lock 5: Strict Pareto speedup gate (`E_RSI_NO_SPEEDUP`) vs BOTH prior Noble baseline AND `clang 21.1.8 -O3 -march=native`
#
# Built-In Fail-Closed Anti-Cheat Negative Controls (100% rejection enforced by native Lattice Conditions):
#   - `neg_1bit_bug`             -> killed at Lock 4 (`E_RSI_FAST_KILL_MISMATCH`)
#   - `neg_stronger_precond`     -> killed at Lock 2 (`E_SUBSUMPTION_STRONGER_PRECONDITION`)
#   - `neg_slower_regression`    -> killed at Lock 5 (`E_RSI_NO_SPEEDUP`)
#   - `neg_tampered_npkg`        -> killed at Lock 3 (`E_RSI_NPKG_VERIFY_FAILED`)
#   - `neg_missing_dossier`      -> killed at Lock 1 (`E_SPEC_DOSSIER_MISSING`)
#   - `neg_spec_write_forbidden` -> killed at Lock 1 (`E_SPEC_WRITE_FORBIDDEN`)
#
# Usage:
#   nickel typecheck workflows/noble-rsi-multi-kernel-fleet.ncl
#   nickel export workflows/noble-rsi-multi-kernel-fleet.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-rsi-multi-kernel-fleet.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-rsi-multi-kernel-fleet
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-rsi-multi-kernel-fleet --allow-local-effects --output json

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
  ++ "OUT_ROOT=\"${NOBLE_RSI_FLEET_OUT_DIR:-artifacts/noble-rsi-multi-kernel-fleet}\"; "
  ++ "SLOT_DIR=\"${NOBLE_RSI_FLEET_SLOT_DIR:-$OUT_ROOT/slot}\"; "
  ++ "LEDGER_PATH=\"${NOBLE_RSI_FLEET_LEDGER_PATH:-$OUT_ROOT/ledger.jsonl}\"; "
  ++ "NWT=\"${NOBLE_WORKFLOW_TOOLS_BIN:-noble-workflow-tools}\"; "
  ++ "if ! command -v \"$NWT\" >/dev/null 2>&1; then "
  ++ "  if [ -x \"$REPO/target/release/noble-workflow-tools\" ]; then NWT=\"$REPO/target/release/noble-workflow-tools\"; "
  ++ "  elif [ -x \"$REPO/target/debug/noble-workflow-tools\" ]; then NWT=\"$REPO/target/debug/noble-workflow-tools\"; fi; "
  ++ "fi; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let fleet = fun args =>
  prologue ++ "\"$NWT\" rsi-factory fleet " ++ args
in

# Reusable 5-Lock Kernel Track Builder (13 nodes, 48 ports per track):
#   lock1_dossier -> gate_lock1 -> lock4_fast_kill -> gate_lock4
#     -> lock23_subsume_verify -> lock5_pareto_bench -> merge_locks
#     -> evaluate -> gate_promote -> promote (slot + ledger + SQLite)
let mk_kernel_track = fun row_idx kernel nid p =>
  let r = row_idx * 2 in
  {
    nodes = [
      shell_node     (nid + 0)  (kernel ++ "_lock1_dossier")  (p + 0)  0 r,
      condition_node (nid + 1)  (kernel ++ "_gate_lock1")     (p + 4)  ["passed", "denied"] 1 r,
      shell_node     (nid + 2)  (kernel ++ "_deny_lock1")     (p + 7)  2 (r + 1),
      shell_node     (nid + 3)  (kernel ++ "_lock4_fastkill") (p + 11) 2 r,
      condition_node (nid + 4)  (kernel ++ "_gate_lock4")     (p + 15) ["passed", "killed"] 3 r,
      shell_node     (nid + 5)  (kernel ++ "_deny_lock4")     (p + 18) 4 (r + 1),
      shell_node     (nid + 6)  (kernel ++ "_lock23_verify")  (p + 22) 4 r,
      shell_node     (nid + 7)  (kernel ++ "_lock5_bench")    (p + 26) 5 r,
      merge_node     (nid + 8)  (kernel ++ "_merge_locks")    (p + 30) [kernel ++ "_lock23", kernel ++ "_lock5"] 6 r,
      shell_node     (nid + 9)  (kernel ++ "_evaluate")       (p + 33) 7 r,
      condition_node (nid + 10) (kernel ++ "_gate_promote")   (p + 37) ["promote", "denied"] 8 r,
      shell_node     (nid + 11) (kernel ++ "_promote")        (p + 40) 9 r,
      shell_node     (nid + 12) (kernel ++ "_deny_promote")   (p + 44) 9 (r + 1),
    ],
    edges = [
      { source = p + 1,  target = p + 4  },
      { source = p + 5,  target = p + 11 },
      { source = p + 6,  target = p + 7  },
      { source = p + 12, target = p + 15 },
      { source = p + 16, target = p + 22 },
      { source = p + 17, target = p + 18 },
      { source = p + 23, target = p + 26 },
      { source = p + 23, target = p + 30 },
      { source = p + 27, target = p + 31 },
      { source = p + 32, target = p + 33 },
      { source = p + 34, target = p + 37 },
      { source = p + 38, target = p + 40 },
      { source = p + 39, target = p + 44 },
    ],
    configs = [
      shell (nid + 0) 60 (fleet ("lock1-dossier --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --out-dir \"$OUT_ROOT\"")),
      condition (nid + 1) [
        { label = "passed", predicate = "contains:fleet-lock1:passed:" ++ kernel },
        { label = "denied", predicate = "contains:fleet-lock1:denied:" },
      ],
      shell (nid + 2) 30 (fleet ("deny-kernel --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --lock 1 --fail-exit --out-dir \"$OUT_ROOT\"")),
      shell (nid + 3) 90 (fleet ("lock4-fast-kill --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --out-dir \"$OUT_ROOT\"")),
      condition (nid + 4) [
        { label = "passed", predicate = "contains:fleet-lock4:passed:" ++ kernel },
        { label = "killed", predicate = "contains:fleet-lock4:killed:" },
      ],
      shell (nid + 5) 30 (fleet ("deny-kernel --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --lock 4 --fail-exit --out-dir \"$OUT_ROOT\"")),
      shell (nid + 6) 120 (fleet ("lock23-subsume-verify --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --out-dir \"$OUT_ROOT\"")),
      shell (nid + 7) 120 (fleet ("lock5-pareto-bench --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --out-dir \"$OUT_ROOT\"")),
      merge (nid + 8) "collect" [kernel ++ "_lock23", kernel ++ "_lock5"],
      shell (nid + 9) 30 (fleet ("evaluate-kernel --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --out-dir \"$OUT_ROOT\"")),
      condition (nid + 10) [
        { label = "promote", predicate = "contains:fleet-kernel-verdict:promote:" ++ kernel },
        { label = "denied",  predicate = "contains:fleet-kernel-verdict:denied:" },
      ],
      shell (nid + 11) 60 (fleet ("promote-kernel --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --out-dir \"$OUT_ROOT\" --slot-dir \"$SLOT_DIR\" --ledger-path \"$LEDGER_PATH\"")),
      shell (nid + 12) 30 (fleet ("deny-kernel --kernel " ++ kernel ++ " --tag " ++ kernel ++ " --fail-exit --out-dir \"$OUT_ROOT\"")),
    ],
  }
in

let t0 = mk_kernel_track 0 "blake3_compress"    0  0   in
let t1 = mk_kernel_track 1 "poly1305_mac"       13 48  in
let t2 = mk_kernel_track 2 "utf8_validate_simd" 26 96  in
let t3 = mk_kernel_track 3 "http1_req_parse"    39 144 in
let t4 = mk_kernel_track 4 "dns_wire_parse"     52 192 in

let neg_nodes = [
  # Negative Control 1: 1-bit functional bug (`blake3_neg_1bit_rot`) -> killed at Lock 4 (ports 240..258)
  shell_node     65 "neg1_1bit_lock1"    240 0 10,
  shell_node     66 "neg1_1bit_lock4"    244 1 10,
  condition_node 67 "neg1_1bit_gate"     248 ["killed", "leaked"] 2 10,
  shell_node     68 "neg1_1bit_denied"   251 3 10,
  shell_node     69 "neg1_1bit_leaked"   255 3 11,

  # Negative Control 2: Stronger precondition (`utf8_neg_stronger_precond_64b`) -> killed at Lock 2 (ports 259..281)
  shell_node     70 "neg2_precond_lock1"  259 0 12,
  shell_node     71 "neg2_precond_lock4"  263 1 12,
  shell_node     72 "neg2_precond_lock23" 267 2 12,
  condition_node 73 "neg2_precond_gate"   271 ["denied", "leaked"] 3 12,
  shell_node     74 "neg2_precond_denied" 274 4 12,
  shell_node     75 "neg2_precond_leaked" 278 4 13,

  # Negative Control 3: Slower regression (`blake3_compress_v1` vs `blake3_compress_v2`) -> killed at Lock 5 (ports 282..308)
  shell_node     76 "neg3_slow_lock1"    282 0 14,
  shell_node     77 "neg3_slow_lock4"    286 1 14,
  shell_node     78 "neg3_slow_lock23"   290 2 14,
  shell_node     79 "neg3_slow_lock5"    294 3 14,
  condition_node 80 "neg3_slow_gate"     298 ["denied", "leaked"] 4 14,
  shell_node     81 "neg3_slow_denied"   301 5 14,
  shell_node     82 "neg3_slow_leaked"   305 5 15,

  # Negative Control 4: Tampered `.npkg` (`poly1305_mac` + `--tamper-npkg`) -> killed at Lock 3 (ports 309..327)
  shell_node     83 "neg4_npkg_lock1"    309 0 16,
  shell_node     84 "neg4_npkg_lock23"   313 1 16,
  condition_node 85 "neg4_npkg_gate"     317 ["denied", "leaked"] 2 16,
  shell_node     86 "neg4_npkg_denied"   320 3 16,
  shell_node     87 "neg4_npkg_leaked"   324 3 17,

  # Negative Control 5: Missing frozen dossier -> killed at Lock 1 (ports 328..342)
  shell_node     88 "neg5_dossier_lock1"  328 0 18,
  condition_node 89 "neg5_dossier_gate"   332 ["denied", "leaked"] 1 18,
  shell_node     90 "neg5_dossier_denied" 335 2 18,
  shell_node     91 "neg5_dossier_leaked" 339 2 19,

  # Negative Control 6: Spec-write separation violation (`E_SPEC_WRITE_FORBIDDEN`) -> killed at Lock 1 (ports 343..357)
  shell_node     92 "neg6_specw_lock1"    343 0 20,
  condition_node 93 "neg6_specw_gate"     347 ["denied", "leaked"] 1 20,
  shell_node     94 "neg6_specw_denied"   350 2 20,
  shell_node     95 "neg6_specw_leaked"   354 2 21,

  # Final Fleet 11-Way Merge & Verdict Gate (ports 358..384)
  merge_node     96 "fleet_merge_all"     358 [
    "blake3_compress",
    "poly1305_mac",
    "utf8_validate_simd",
    "http1_req_parse",
    "dns_wire_parse",
    "neg_1bit_bug",
    "neg_stronger_precond",
    "neg_slower_regression",
    "neg_tampered_npkg",
    "neg_missing_dossier",
    "neg_spec_write_forbidden",
  ] 7 12,
  shell_node     97 "finalize_fleet"      370 8 12,
  condition_node 98 "fleet_gate_verdict"  374 ["pass", "fail"] 9 12,
  shell_node     99 "fleet_verified_pass" 377 10 12,
  shell_node    100 "fleet_fail_closed"   381 10 13,
] in

let cross_and_neg_edges = [
  # Serialize the 5 flagship kernel promotions so pinned CPU 2 benchmarks never contend & ledger is ordered
  { source = 41,  target = 48  }, # blake3_promote -> poly1305_lock1
  { source = 89,  target = 96  }, # poly1305_promote -> utf8_lock1
  { source = 137, target = 144 }, # utf8_promote -> http1_lock1
  { source = 185, target = 192 }, # http1_promote -> dns_lock1

  # Launch all 6 fail-closed negative controls after dns_promote (zero CPU 2 bench contention)
  { source = 233, target = 240 },
  { source = 233, target = 259 },
  { source = 233, target = 282 },
  { source = 233, target = 309 },
  { source = 233, target = 328 },
  { source = 233, target = 343 },

  # Neg 1: 1-bit bug
  { source = 241, target = 244 },
  { source = 245, target = 248 },
  { source = 249, target = 251 },
  { source = 250, target = 255 },

  # Neg 2: stronger precondition
  { source = 260, target = 263 },
  { source = 264, target = 267 },
  { source = 268, target = 271 },
  { source = 272, target = 274 },
  { source = 273, target = 278 },

  # Neg 3: slower regression
  { source = 283, target = 286 },
  { source = 287, target = 290 },
  { source = 291, target = 294 },
  { source = 295, target = 298 },
  { source = 299, target = 301 },
  { source = 300, target = 305 },

  # Neg 4: tampered .npkg
  { source = 310, target = 313 },
  { source = 314, target = 317 },
  { source = 318, target = 320 },
  { source = 319, target = 324 },

  # Neg 5: missing dossier
  { source = 329, target = 332 },
  { source = 333, target = 335 },
  { source = 334, target = 339 },

  # Neg 6: spec write forbidden
  { source = 344, target = 347 },
  { source = 348, target = 350 },
  { source = 349, target = 354 },

  # 11-Way Final Fleet Merge -> Finalize -> Verdict Gate
  { source = 41,  target = 358 },
  { source = 89,  target = 359 },
  { source = 137, target = 360 },
  { source = 185, target = 361 },
  { source = 233, target = 362 },
  { source = 252, target = 363 },
  { source = 275, target = 364 },
  { source = 302, target = 365 },
  { source = 321, target = 366 },
  { source = 336, target = 367 },
  { source = 351, target = 368 },
  { source = 369, target = 370 },
  { source = 371, target = 374 },
  { source = 375, target = 377 },
  { source = 376, target = 381 },
] in

let neg_configs = [
  # Neg 1 configs: 1-bit functional bug
  shell 65 30 (fleet "lock1-dossier --kernel blake3_compress --tag neg_1bit_bug --out-dir \"$OUT_ROOT\""),
  shell 66 60 (fleet "lock4-fast-kill --kernel blake3_compress --tag neg_1bit_bug --baseline blake3_compress_v2 --candidate blake3_neg_1bit_rot --out-dir \"$OUT_ROOT\""),
  condition 67 [
    { label = "killed", predicate = "contains:fleet-lock4:killed:E_RSI_FAST_KILL_MISMATCH:neg_1bit_bug" },
    { label = "leaked", predicate = "contains:fleet-lock4:passed:neg_1bit_bug" },
  ],
  shell 68 30 (fleet "deny-kernel --kernel blake3_compress --tag neg_1bit_bug --expected-code E_RSI_FAST_KILL_MISMATCH --out-dir \"$OUT_ROOT\""),
  shell 69 15 (prologue ++ "echo 'FAIL-CLOSED: neg_1bit_bug leaked past Lock 4!' >&2; exit 1"),

  # Neg 2 configs: stronger precondition (64 B alignment vs 1 B)
  shell 70 30 (fleet "lock1-dossier --kernel utf8_validate_simd --tag neg_stronger_precond --out-dir \"$OUT_ROOT\""),
  shell 71 60 (fleet "lock4-fast-kill --kernel utf8_validate_simd --tag neg_stronger_precond --baseline utf8_validate_v1 --candidate utf8_neg_stronger_precond_64b --out-dir \"$OUT_ROOT\""),
  shell 72 60 (fleet "lock23-subsume-verify --kernel utf8_validate_simd --tag neg_stronger_precond --baseline utf8_validate_v1 --candidate utf8_neg_stronger_precond_64b --out-dir \"$OUT_ROOT\""),
  condition 73 [
    { label = "denied", predicate = "contains:fleet-lock23:denied:E_SUBSUMPTION_STRONGER_PRECONDITION:neg_stronger_precond" },
    { label = "leaked", predicate = "contains:fleet-lock23:passed:neg_stronger_precond" },
  ],
  shell 74 30 (fleet "deny-kernel --kernel utf8_validate_simd --tag neg_stronger_precond --expected-code E_SUBSUMPTION_STRONGER_PRECONDITION --out-dir \"$OUT_ROOT\""),
  shell 75 15 (prologue ++ "echo 'FAIL-CLOSED: neg_stronger_precond leaked past Lock 2!' >&2; exit 1"),

  # Neg 3 configs: slower regression (`blake3_compress_v1` vs `blake3_compress_v2`)
  shell 76 30 (fleet "lock1-dossier --kernel blake3_compress --tag neg_slower_regression --out-dir \"$OUT_ROOT\""),
  shell 77 60 (fleet "lock4-fast-kill --kernel blake3_compress --tag neg_slower_regression --baseline blake3_compress_v2 --candidate blake3_compress_v1 --out-dir \"$OUT_ROOT\""),
  shell 78 90 (fleet "lock23-subsume-verify --kernel blake3_compress --tag neg_slower_regression --baseline blake3_compress_v2 --candidate blake3_compress_v1 --out-dir \"$OUT_ROOT\""),
  shell 79 90 (fleet "lock5-pareto-bench --kernel blake3_compress --tag neg_slower_regression --baseline blake3_compress_v2 --candidate blake3_compress_v1 --out-dir \"$OUT_ROOT\""),
  condition 80 [
    { label = "denied", predicate = "contains:fleet-lock5:denied:E_RSI_NO_SPEEDUP:neg_slower_regression" },
    { label = "leaked", predicate = "contains:fleet-lock5:passed:neg_slower_regression" },
  ],
  shell 81 30 (fleet "deny-kernel --kernel blake3_compress --tag neg_slower_regression --expected-code E_RSI_NO_SPEEDUP --out-dir \"$OUT_ROOT\""),
  shell 82 15 (prologue ++ "echo 'FAIL-CLOSED: neg_slower_regression leaked past Lock 5!' >&2; exit 1"),

  # Neg 4 configs: tampered `.npkg` caught by trusted zero-unsafe `noble-witness-check verify-npkg`
  shell 83 30 (fleet "lock1-dossier --kernel poly1305_mac --tag neg_tampered_npkg --out-dir \"$OUT_ROOT\""),
  shell 84 90 (fleet "lock23-subsume-verify --kernel poly1305_mac --tag neg_tampered_npkg --tamper-npkg --out-dir \"$OUT_ROOT\""),
  condition 85 [
    { label = "denied", predicate = "contains:fleet-lock23:denied:E_RSI_NPKG_VERIFY_FAILED:neg_tampered_npkg" },
    { label = "leaked", predicate = "contains:fleet-lock23:passed:neg_tampered_npkg" },
  ],
  shell 86 30 (fleet "deny-kernel --kernel poly1305_mac --tag neg_tampered_npkg --expected-code E_RSI_NPKG_VERIFY_FAILED --out-dir \"$OUT_ROOT\""),
  shell 87 15 (prologue ++ "echo 'FAIL-CLOSED: neg_tampered_npkg leaked past Lock 3!' >&2; exit 1"),

  # Neg 5 configs: missing frozen dossier
  shell 88 30 (fleet "lock1-dossier --kernel utf8_validate_simd --tag neg_missing_dossier --dossier tools/noble-rsi-factory/dossiers/nonexistent-dossier.v1.json --out-dir \"$OUT_ROOT\""),
  condition 89 [
    { label = "denied", predicate = "contains:fleet-lock1:denied:E_SPEC_DOSSIER_MISSING:neg_missing_dossier" },
    { label = "leaked", predicate = "contains:fleet-lock1:passed:neg_missing_dossier" },
  ],
  shell 90 30 (fleet "deny-kernel --kernel utf8_validate_simd --tag neg_missing_dossier --expected-code E_SPEC_DOSSIER_MISSING --out-dir \"$OUT_ROOT\""),
  shell 91 15 (prologue ++ "echo 'FAIL-CLOSED: neg_missing_dossier leaked past Lock 1!' >&2; exit 1"),

  # Neg 6 configs: spec-write separation violation (`E_SPEC_WRITE_FORBIDDEN`)
  shell 92 30 (fleet "lock1-dossier --kernel blake3_compress --tag neg_spec_write_forbidden --simulate-spec-write --out-dir \"$OUT_ROOT\""),
  condition 93 [
    { label = "denied", predicate = "contains:fleet-lock1:denied:E_SPEC_WRITE_FORBIDDEN:neg_spec_write_forbidden" },
    { label = "leaked", predicate = "contains:fleet-lock1:passed:neg_spec_write_forbidden" },
  ],
  shell 94 30 (fleet "deny-kernel --kernel blake3_compress --tag neg_spec_write_forbidden --expected-code E_SPEC_WRITE_FORBIDDEN --out-dir \"$OUT_ROOT\""),
  shell 95 15 (prologue ++ "echo 'FAIL-CLOSED: neg_spec_write_forbidden leaked past Lock 1!' >&2; exit 1"),

  # Final Fleet Merge & Integrity Gate configs
  merge 96 "collect" [
    "blake3_compress",
    "poly1305_mac",
    "utf8_validate_simd",
    "http1_req_parse",
    "dns_wire_parse",
    "neg_1bit_bug",
    "neg_stronger_precond",
    "neg_slower_regression",
    "neg_tampered_npkg",
    "neg_missing_dossier",
    "neg_spec_write_forbidden",
  ],
  shell 97 60 (fleet "finalize-fleet --out-dir \"$OUT_ROOT\" --slot-dir \"$SLOT_DIR\" --ledger-path \"$LEDGER_PATH\" --kernels blake3_compress,poly1305_mac,utf8_validate_simd,http1_req_parse,dns_wire_parse --neg-controls neg_1bit_bug,neg_stronger_precond,neg_slower_regression,neg_tampered_npkg,neg_missing_dossier,neg_spec_write_forbidden"),
  condition 98 [
    { label = "pass", predicate = "contains:fleet-final:PASS" },
    { label = "fail", predicate = "contains:fleet-final:FAIL" },
  ],
  shell 99  15 (prologue ++ "echo 'noble-rsi-multi-kernel-fleet:VERIFIED_PASS'; cat \"$OUT_ROOT/fleet-pareto-table.md\""),
  shell 100 15 (prologue ++ "echo 'noble-rsi-multi-kernel-fleet:FAIL_CLOSED' >&2; exit 1"),
] in

(
{
  meta = {
    name = "noble-rsi-multi-kernel-fleet",
    description = "Wave 26 Track 4 Autonomous Multi-Kernel Lattice RSI Superoptimizer Factory DAG: enforces all 5 hard admission locks (frozen behavioral_lean_v2 Dual-Spec Dossier with 100% kill rate + E_SPEC_WRITE_FORBIDDEN, M1 precondition subsumption, Lean 4.35 proof pin + W^X-clean SP 800-208 LMS .npkg + noble-witness-check verify-npkg, >= 5,000-call live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack parity, and strict Pareto speedup vs both prior Noble baseline and clang 21.1.8 -O3 -march=native) across blake3_compress, poly1305_mac, utf8_validate_simd, http1_req_parse, and dns_wire_parse, plus 6 built-in fail-closed anti-cheat negative controls, hash-chained ledger.jsonl, and unified SQLite catalog.",
    created = "2026-12-11T17:15:00Z",
    modified = "2026-12-11T17:15:00Z",
  },
  nodes = t0.nodes @ t1.nodes @ t2.nodes @ t3.nodes @ t4.nodes @ neg_nodes,
  edges = t0.edges @ t1.edges @ t2.edges @ t3.edges @ t4.edges @ cross_and_neg_edges,
  configs = t0.configs @ t1.configs @ t2.configs @ t3.configs @ t4.configs @ neg_configs,
} | Workflow
)
