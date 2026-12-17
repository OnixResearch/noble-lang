# Typed Lattice Nickel DAG for Noble's General-Purpose AArch64 Register Allocator,
# Triple-Kernel Lean 4.35 Validator (`Aarch64NativeRefine.lean`), and >= 5,000-Call
# PROT_NONE + Poisoned-Stack Differential Parity Gate (`r[A64GEN-SILICON-01]`).
#
# Execution provenance is typed honestly by host architecture:
#   - `aarch64_native_silicon`   : ONLY when running natively on an `aarch64`/`arm64` host
#   - `qemu_aarch64_emulated`    : when running on non-aarch64 host via `qemu-aarch64`
#   - `aarch64_formal_model_sim` : deterministic ISA interpreter fallback (never claims silicon)
#
# Pipeline:
#   0. detect_provenance  : classify honest execution provenance from `uname -m` + `qemu-aarch64`
#   1. aarch64_ra_parity  : >= 5,000-call PROT_NONE + poisoned-stack parity + llvm-mc 21.1.8 parity + negatives
#   2. lap_and_lean_audits: `lap-constructor-audit` (0 violations) + `lean-core-uniqueness` (0 violations)
#   3. lean_triple_kernel : isolated-tmpdir Lean 4.35 + nanoda_bin (8 MiB) + con-ron + leanchecker-paranoid
#   4. tcb_hygiene        : `cargo --offline xtask check-tcb-hygiene` (14/14 PASS)
#   5. collect (merge) -> 6. coverage -> 7. gate (condition) -> 8. success / 9. failure

let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number, label | String, x | Number, y | Number,
  input_ports | Array Port, output_ports | Array Port,
} in
let Config = {
  node_id | Number, kind | String, command | String, cwd | Array String,
  env | Array { key | String, value | String }, timeout_secs | Number, pipe_stdin | Bool,
  merge_policy | String | optional, merge_required_inputs | Array String | optional,
  condition_branches | Array { label | String, predicate | String } | optional,
} in
let Workflow = {
  meta | { name | String, description | String, created | String, modified | String },
  nodes | Array Node, edges | Array { source | Number, target | Number }, configs | Array Config,
} in
let port = fun n name ty => { id = n, label = name, type_tag = ty } in
let node = fun n name col row inputs outputs => {
  id = n, label = name, x = col * 28, y = row * 10, input_ports = inputs, output_ports = outputs,
} in
let shell = fun n name col row p => node n name col row [port p "stdin" "string"]
  [port (p + 1) "stdout" "string", port (p + 2) "stderr" "string", port (p + 3) "exit" "exitcode"] in
let config = fun n ty cmd => {
  node_id = n, kind = ty, command = cmd, cwd = [], env = [], timeout_secs = 900, pipe_stdin = true,
} in
let run = fun n cmd => config n "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd) in
({
  meta = {
    name = "noble-aarch64-parity",
    description = "General-purpose AAPCS64 regalloc + >= 5,000-call PROT_NONE poisoned-stack differential parity (honest silicon vs QEMU provenance), llvm-mc 21.1.8 parity, LAP/Lean uniqueness audits, triple-kernel Aarch64NativeRefine.lean check, and 14/14 TCB hygiene gate.",
    created = "2026-12-17T00:00:00Z",
    modified = "2026-12-17T00:00:00Z",
  },
  nodes = [
    shell 0 "detect_provenance" 0 0 0,
    shell 1 "aarch64_ra_parity" 0 1 4,
    shell 2 "lap_and_lean_audits" 0 2 8,
    shell 3 "lean_triple_kernel" 0 3 12,
    shell 4 "tcb_hygiene" 0 4 16,
    node 5 "collect" 1 2 [
      port 20 "provenance" "any",
      port 21 "ra_parity" "any",
      port 22 "audits" "any",
      port 23 "lean_tk" "any",
      port 24 "hygiene" "any",
    ] [port 25 "merged" "any"],
    shell 6 "coverage" 2 2 26,
    node 7 "gate" 3 2 [port 30 "in" "string"] [port 31 "pass" "string", port 32 "fail" "string"],
    shell 8 "success" 4 1 33,
    shell 9 "failure" 4 3 37,
  ],
  edges = [
    { source = 1, target = 20 },
    { source = 5, target = 21 },
    { source = 9, target = 22 },
    { source = 13, target = 23 },
    { source = 17, target = 24 },
    { source = 25, target = 26 },
    { source = 27, target = 30 },
    { source = 31, target = 33 },
    { source = 32, target = 37 },
  ],
  configs = [
    run 0 (
      "arch=$(uname -m); "
      ++ "if [ \"$arch\" = aarch64 ] || [ \"$arch\" = arm64 ]; then "
      ++ "  prov=aarch64_native_silicon; "
      ++ "elif command -v qemu-aarch64 >/dev/null 2>&1 || [ -x /run/current-system/sw/bin/qemu-aarch64 ]; then "
      ++ "  prov=qemu_aarch64_emulated; "
      ++ "else "
      ++ "  prov=aarch64_formal_model_sim; "
      ++ "fi; "
      ++ "echo \"host_arch=$arch provenance=$prov\" >&2; "
      ++ "echo \"provenance-ok provenance=$prov\""
    ),
    run 1 (
      "arch=$(uname -m); "
      ++ "out=$(cargo test --offline -p noble-lower --test aarch64_general_ra_tests -- --nocapture) || { echo \"$out\" >&2; exit 1; }; "
      ++ "echo \"$out\" >&2; "
      ++ "printf '%s\\n' \"$out\" | grep -Fq 'AARCH64_PARITY_GATE_PASS' || { echo missing-parity-gate >&2; exit 1; }; "
      ++ "printf '%s\\n' \"$out\" | grep -Fq 'mismatches=0' || { echo nonzero-mismatches >&2; exit 1; }; "
      ++ "printf '%s\\n' \"$out\" | grep -Fq 'A64_CORPUS_LLVM_MC_PARITY' || { echo missing-llvm-mc-parity >&2; exit 1; }; "
      ++ "if [ \"$arch\" != aarch64 ] && [ \"$arch\" != arm64 ]; then "
      ++ "  if printf '%s\\n' \"$out\" | grep -Fq 'provenance=aarch64_native_silicon'; then "
      ++ "    echo 'dishonest native silicon provenance on non-aarch64 host' >&2; exit 1; "
      ++ "  fi; "
      ++ "fi; "
      ++ "echo ra-parity-ok"
    ),
    run 2 (
      "lap_out=$(cargo run --offline -p noble-ci-gates -- lap-constructor-audit) || { echo \"$lap_out\" >&2; exit 1; }; "
      ++ "echo \"$lap_out\" >&2; "
      ++ "lean_out=$(cargo run --offline -p noble-ci-gates -- lean-core-uniqueness) || { echo \"$lean_out\" >&2; exit 1; }; "
      ++ "echo \"$lean_out\" >&2; "
      ++ "echo audits-ok"
    ),
    run 3 (
      "lean_bin=\"${NOBLE_LEAN_BIN:-$(dirname \"$(command -v lean)\")}\"; "
      ++ "export PATH=\"$lean_bin:$PATH\"; "
      ++ "tmpdir=$(mktemp -d); trap 'rm -rf \"$tmpdir\"' EXIT; "
      ++ "export LEAN_PATH=\"$tmpdir\"; "
      ++ "(cd verification/gpu-lower/proofs && \"$lean_bin/lean\" -o \"$tmpdir/Aarch64PureSem.olean\" Aarch64PureSem.lean) >&2; "
      ++ "ax_out=$(cd verification/gpu-lower/proofs && \"$lean_bin/lean\" -o \"$tmpdir/Aarch64NativeRefine.olean\" Aarch64NativeRefine.lean); "
      ++ "echo \"$ax_out\" >&2; "
      ++ "for bad in sorryAx Lean.ofReduceBool Lean.ofReduceNat Lean.trustCompiler; do "
      ++ "  if printf '%s\\n' \"$ax_out\" | grep -Fq \"$bad\"; then echo \"forbidden-axiom:$bad\" >&2; exit 1; fi; "
      ++ "done; "
      ++ "\"$lean_bin/leanexport\" Aarch64NativeRefine -- "
      ++ "Aarch64NativeRefine.a64_stp_ldp_roundtrip_arbitrary_mem "
      ++ "Aarch64NativeRefine.readMem64Le_writeMem64Le_disjoint "
      ++ "Aarch64NativeRefine.stepA64ExtLogged_write_protected_preserved "
      ++ "Aarch64NativeRefine.execA64ExtLogged_ro_preserved "
      ++ "Aarch64NativeRefine.stepA64ExtLogged_mem_change_logged "
      ++ "Aarch64NativeRefine.a64_sp_16_aligned_preserved "
      ++ "Aarch64NativeRefine.a64SpillFrameSpec_valid "
      ++ "Aarch64NativeRefine.a64_spill_callee_save_sound "
      ++ "Aarch64NativeRefine.a64BoundedLoopFrameSpec_valid "
      ++ "Aarch64NativeRefine.a64_bounded_loop_ro_sound "
      ++ "Aarch64NativeRefine.a64LinkedFrameSpec_valid "
      ++ "Aarch64NativeRefine.a64LinkedBody_valid "
      ++ "Aarch64NativeRefine.a64_linked_call_sw_sound "
      ++ "Aarch64NativeRefine.neg_callee_saved_x19_clobber_rejected "
      ++ "Aarch64NativeRefine.neg_misaligned_stack_frame_rejected "
      ++ "Aarch64NativeRefine.neg_ro_buffer_write_rejected "
      ++ "Aarch64NativeRefine.neg_linked_stack_headroom_overflow_rejected "
      ++ "Aarch64NativeRefine.neg_tampered_opcode_word_rejected "
      ++ "Aarch64NativeRefine.neg_bl_without_saved_lr_rejected "
      ++ "> \"$tmpdir/Aarch64NativeRefine.export\"; "
      ++ "printf '{\"export_file_path\":\"%s\",\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"unsafe_permit_all_axioms\":false,\"nat_extension\":true,\"string_extension\":true,\"print_success_message\":true,\"pp_to_stdout\":true,\"stack_size_bytes\":8388608}\\n' \"$tmpdir/Aarch64NativeRefine.export\" > \"$tmpdir/nanoda.json\"; "
      ++ "(ulimit -s 8192; \"$lean_bin/nanoda_bin\" \"$tmpdir/nanoda.json\") >&2; "
      ++ "\"$lean_bin/con-ron\" --verified --jobs=1 \"$tmpdir/Aarch64NativeRefine.export\" >&2; "
      ++ "\"$lean_bin/leanchecker-paranoid\" --fresh Aarch64NativeRefine >&2; "
      ++ "echo lean-tk-ok"
    ),
    run 4 (
      "hyg_out=$(cargo --offline xtask check-tcb-hygiene) || { echo \"$hyg_out\" >&2; exit 1; }; "
      ++ "echo \"$hyg_out\" >&2; "
      ++ "printf '%s\\n' \"$hyg_out\" | grep -Fq 'ALL_TCB_HYGIENE_GATES_PASSED' || exit 1; "
      ++ "echo hygiene-ok"
    ),
    (config 5 "merge" "") & {
      merge_policy = "collect",
      merge_required_inputs = ["provenance", "ra_parity", "audits", "lean_tk", "hygiene"],
    },
    run 6 (
      "result=$(cat); "
      ++ "for tag in provenance-ok ra-parity-ok audits-ok lean-tk-ok hygiene-ok; do "
      ++ "  case \"$result\" in *\"$tag\"*) ;; *) echo missing; exit 0;; esac; "
      ++ "done; echo complete"
    ),
    (config 7 "condition" "") & {
      condition_branches = [
        { label = "pass", predicate = "contains:complete" },
        { label = "fail", predicate = "contains:missing" },
      ],
    },
    run 8 "echo 'noble-aarch64-parity gate passed'",
    run 9 "echo 'noble-aarch64-parity gate missing required evidence' >&2; exit 1",
  ],
} | Workflow)
