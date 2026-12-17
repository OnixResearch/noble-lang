# Native Lattice Typed Nickel Workflow DAG for End-to-End Formal FPGA RTL,
# Post-Place-and-Route (`nextpnr-ecp5`), and Bitstream-Decompilation (`ecpunpack`)
# Equivalence Checking (`r[FPGAPNR-PNR-01]`, `r[FPGAPNR-BIT-01]`, `r[FPGAPNR-TIMING-01]`).
#
# Equivalence Chain (all untrusted EDA compilers independently checked by Yosys SAT/induction):
#   Lean 4.35 (`NobleRtlNetlistExtract.lean`)
#     == `tools/noble-rtl/golden_netlists.v`
#     == `tools/noble-rtl/noble_kernels_rtl.v`              (Node 0: pre_synth_equiv)
#     == `synth_ecp5` ECP5 gate netlist                     (Node 1: post_synth_ecp5_equiv)
#     == `nextpnr-ecp5 --write post_pnr.json` + timing      (Node 2: post_pnr_nextpnr_equiv)
#     == `decompile(ecpunpack(ecppack(out.config)))`        (Node 3: bitstream_decompile_equiv)
#
# Negative Controls (fail-closed):
#   - Pre-synth 1-bit mutant (`mutant_noble_fnv1a_hash_u8_1bit`)             (Node 4)
#   - Post-`synth_ecp5` 1-bit mutant (`mutant_noble_fnv1a_hash_u8_1bit`)     (Node 4)
#   - Post-P&R 1-wire routing swap mutant (`E_FPGA_POST_PNR_EQUIV_FAILED`)   (Node 2)
#   - Post-P&R 1-LUT-bit flip mutant (`E_FPGA_POST_PNR_EQUIV_FAILED`)        (Node 2)
#   - Bitstream 1-bit physical CRAM LUT flip in `.bit`
#     (`E_FPGA_BITSTREAM_EQUIV_FAILED`)                                      (Node 3)
#
# Topology:
#   pre_synth_equiv (Node 0)
#   post_synth_ecp5_equiv (Node 1)
#   post_pnr_nextpnr_equiv (Node 2)
#   bitstream_decompile_equiv (Node 3)
#   mutant_negative_control (Node 4)
#         |         |         |         |         |
#         +---------+---------+---------+---------+
#                             |
#                             v
#                 merge_equiv_verdicts (Merge, Node 5)
#                             |
#                             v
#                   summarize_verdict (Node 6)
#                             |
#                             v
#                   gate_equiv_verdict (Condition, Node 7)
#                       |                       |
#                   [passed]                 [denied]
#                       v                       v
#             emit_equiv_pass (Node 8)   fail_closed_denied (Node 9)
#
# Soundness & Hygiene Invariants:
#   - All 4 ECP5 kernels (`noble_fnv1a_hash_u8`, `noble_rfc1071_cksum_u8`,
#     `noble_k1_axi_stream`, `noble_chacha20_qr_rtl`) proved with 0 unproven `$equiv` cells.
#   - Static timing closure enforced (`fmax_mhz >= target_fmax_mhz`, zero `--timing-allow-fail`).
#   - Zero host-local absolute user/scratch paths; zero hardcoded `/nix/store/` paths.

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
  timeout_secs = 180,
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
  ++ "NEXTPNR=\"${NEXTPNR_ECP5_BIN:-nextpnr-ecp5}\"; "
  ++ "ECPPACK=\"${ECPPACK_BIN:-ecppack}\"; "
  ++ "ECPUNPACK=\"${ECPUNPACK_BIN:-ecpunpack}\"; "
  ++ "B3SUM=\"${B3SUM_BIN:-b3sum}\"; "
  ++ "PYTHON=\"${PYTHON3_BIN:-python3}\"; "
  ++ "GOLD=\"tools/noble-rtl/golden_netlists.v\"; "
  ++ "GATE=\"tools/noble-rtl/noble_kernels_rtl.v\"; "
  ++ "SIMLIB=\"tools/noble-rtl/ecp5_post_pnr_cells.v\"; "
  ++ "TARGET_FMAX_MHZ=\"${NOBLE_ECP5_TARGET_FMAX_MHZ:-25.0}\"; "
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

# Node 2: Post-P&R (`nextpnr-ecp5 --write post_pnr.json`) formal equivalence against
# Lean-extracted golden netlists + timing closure gate + 1-wire & 1-LUT-bit mutant controls.
# Implements r[FPGAPNR-PNR-01] and r[FPGAPNR-TIMING-01].
let post_pnr_nextpnr_equiv_cmd =
  prologue
  ++ m%"WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT;
printf 'strash\n&get -n\n&fraig\n&put\nmap\n' > "$WORK/fraig.abc";
"$PYTHON" - "$YOSYS" "$NEXTPNR" "$B3SUM" "$GOLD" "$GATE" "$SIMLIB" "$WORK" "$TARGET_FMAX_MHZ" <<'PY'
import json, os, shutil, subprocess, sys

yosys_bin, nextpnr_bin, b3sum_arg, gold_v, gate_v, simlib_v, work, target_fmax_s = sys.argv[1:9]
target_fmax = float(target_fmax_s)

b3sum_bin = shutil.which(b3sum_arg) or (b3sum_arg if os.path.isfile(b3sum_arg) else None)
if not b3sum_bin:
    print("RTL_EQUIV_DENIED E_FPGA_B3SUM_MISSING real b3sum binary is required")
    sys.exit(0)

def file_blake3(path):
    return subprocess.check_output([b3sum_bin, "--no-names", path], text=True).strip()

if not os.path.isfile("pins/fpga-toolchain.json"):
    print("RTL_EQUIV_DENIED E_FPGA_TOOL_PINS_MISSING pins/fpga-toolchain.json not found")
    sys.exit(0)
with open("pins/fpga-toolchain.json", "r", encoding="utf-8") as f:
    pins_doc = json.load(f)
profile = pins_doc.get("flake_equiv_profile", {})
for tool_key, tool_bin in [("yosys", yosys_bin), ("nextpnr_ecp5", nextpnr_bin)]:
    resolved = shutil.which(tool_bin) or tool_bin
    expected_b3 = profile.get(tool_key, {}).get("blake3", "")
    if not expected_b3 or not os.path.isfile(resolved):
        print(f"RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISSING tool={tool_key}")
        sys.exit(0)
    actual_b3 = file_blake3(resolved)
    if actual_b3 != expected_b3:
        print(f"RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISMATCH tool={tool_key} expected={expected_b3} actual={actual_b3}")
        sys.exit(0)

KERNELS = [
    ("noble_fnv1a_hash_u8",
     "w:s1_valid w:s1_byte w:s1_last w:hash_acc w:out_valid w:out_val w:out_last",
     "fraig"),
    ("noble_rfc1071_cksum_u8",
     "w:acc_r w:s1_valid w:s1_raw_sum w:s1_last w:out_valid w:out_val w:out_last",
     "std"),
    ("noble_k1_axi_stream",
     "w:s1_valid w:s1_match w:s1_last w:acc w:s2_valid w:s2_count w:s2_last w:out_valid w:out_data w:out_last",
     "std"),
    ("noble_chacha20_qr_rtl",
     "w:s1_valid w:s1_last w:s1_a w:s1_b w:s1_c w:s1_d w:s2_valid w:s2_last w:s2_a w:s2_b w:s2_c w:s2_d w:s3_valid w:s3_last w:s3_a w:s3_b w:s3_c w:s3_d w:out_valid w:out_last w:out_a w:out_b w:out_c w:out_d",
     "std"),
]

def run(cmd, check=True):
    return subprocess.run(cmd, check=check, capture_output=True, text=True)

def normalize_pnr_json(in_path, out_path):
    with open(in_path, "r", encoding="utf-8") as f:
        doc = json.load(f)
    mod = doc["modules"]["top"]
    for cell in mod["cells"].values():
        if cell["type"] == "TRELLIS_COMB":
            conns = cell["connections"]
            for p in ("A", "B", "C", "D"):
                if p not in conns or conns[p] == []:
                    conns[p] = ["1"]
            if "FCI" not in conns or conns["FCI"] == []:
                conns["FCI"] = ["0"]
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(doc, f)
    return doc

def equiv_script(kernel, pnr_norm_json, mode):
    if mode == "fraig":
        return (
            f"read_verilog -sv {gold_v}; hierarchy -check -top golden_{kernel}; proc; opt; async2sync; opt; "
            f"rename -hide w:xored_w w:next_hash_w; splitnets; rename golden_{kernel} gold; design -stash gold; "
            f"read_json {pnr_norm_json}; rename top {kernel}; "
            f"techmap -autoproc -map {simlib_v}; flatten; "
            f"rename -hide w:*TRELLIS* w:*LUT4* w:*CCU2* w:*PFUMX* w:*L6MUX* w:*nextpnr* w:*glbnet* w:*tr_io* w:xored_w w:next_hash_w; "
            f"opt; async2sync; opt; setattr -unset keep w:*; rename {kernel} gate; design -stash gate; "
            f"design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
            f"equiv_make gold gate equiv_{kernel}; hierarchy -top equiv_{kernel}; proc; opt; techmap; opt; aigmap; opt; "
            f"abc -g AND -script {work}/fraig.abc; opt; equiv_simple; equiv_induct -seq 2; equiv_status -assert"
        )
    return (
        f"read_verilog -sv {gold_v}; hierarchy -check -top golden_{kernel}; proc; opt; async2sync; opt; "
        f"splitnets; rename golden_{kernel} gold; design -stash gold; "
        f"read_json {pnr_norm_json}; rename top {kernel}; "
        f"techmap -autoproc -map {simlib_v}; flatten; opt; async2sync; opt; rename {kernel} gate; design -stash gate; "
        f"design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
        f"equiv_make gold gate equiv_{kernel}; hierarchy -top equiv_{kernel}; proc; opt; "
        f"equiv_simple; equiv_induct -seq 5; equiv_status -assert"
    )

pnr_paths = {}
for kernel, keeps, mode in KERNELS:
    synth_json = os.path.join(work, f"{kernel}_synth.json")
    pnr_json = os.path.join(work, f"{kernel}_post_pnr.json")
    pnr_norm = os.path.join(work, f"{kernel}_post_pnr_norm.json")
    rep_json = os.path.join(work, f"{kernel}_report.json")
    cfg_path = os.path.join(work, f"{kernel}.config")
    pnr_paths[kernel] = pnr_json

    if mode == "fraig":
        synth_cmd = (
            f"read_verilog -lib -specify +/ecp5/cells_sim.v +/ecp5/cells_bb.v; "
            f"read_verilog -sv {gate_v}; hierarchy -check -top {kernel}; proc; opt; wreduce; peepopt; opt_clean; "
            f"setattr -set keep 1 {keeps}; synth_ecp5 -top {kernel} -run map_ram: -json {synth_json}"
        )
    else:
        synth_cmd = (
            f"read_verilog -sv {gate_v}; hierarchy -check -top {kernel}; proc; opt; "
            f"setattr -set keep 1 {keeps}; synth_ecp5 -top {kernel} -json {synth_json}"
        )
    run([yosys_bin, "-q", "-p", synth_cmd])
    # Never pass --timing-allow-fail: fail closed if routed timing violates constraint.
    run([
        nextpnr_bin, "-q", "--85k", "--package", "CABGA756", "--speed", "6",
        "--seed", "1", "--freq", str(target_fmax), "--lpf-allow-unconstrained",
        "--json", synth_json, "--write", pnr_json, "--textcfg", cfg_path, "--report", rep_json,
    ])
    with open(rep_json, "r", encoding="utf-8") as f:
        rep = json.load(f)
    fmax_entries = rep.get("fmax", {})
    if not fmax_entries:
        print(f"RTL_EQUIV_DENIED E_FPGA_TIMING_MISSING kernel={kernel}")
        sys.exit(0)
    achieved = min(float(v["achieved"]) for v in fmax_entries.values())
    if achieved < target_fmax:
        print(f"RTL_EQUIV_DENIED E_FPGA_TIMING_VIOLATION kernel={kernel} achieved={achieved:.2f} target={target_fmax:.2f}")
        sys.exit(0)

    normalize_pnr_json(pnr_json, pnr_norm)
    res = run([yosys_bin, "-q", "-p", equiv_script(kernel, pnr_norm, mode)], check=False)
    if res.returncode != 0:
        print(f"RTL_EQUIV_DENIED E_FPGA_POST_PNR_EQUIV_FAILED kernel={kernel}")
        sys.exit(0)
    pnr_b3 = file_blake3(pnr_json)
    print(f"POST_PNR_EQUIV_PASS kernel={kernel} fmax_mhz={achieved:.2f} target_fmax_mhz={target_fmax:.2f} post_pnr_blake3={pnr_b3}")

# Negative control A: 1-wire routing swap mutant in post_pnr.json (noble_k1_axi_stream)
mut_wire_json = os.path.join(work, "k1_mut_wire.json")
with open(pnr_paths["noble_k1_axi_stream"], "r", encoding="utf-8") as f:
    mut_doc = json.load(f)
mutated_wire = False
for cname, cell in sorted(mut_doc["modules"]["top"]["cells"].items()):
    if cell["type"] == "TRELLIS_COMB" and cell.get("parameters", {}).get("MODE", "LOGIC") == "LOGIC":
        conns = cell["connections"]
        for p in ("A", "B", "C", "D"):
            if p not in conns or conns[p] == []:
                conns[p] = ["1"]
        if not mutated_wire and len(conns["C"]) == 1 and len(conns["D"]) == 1 and isinstance(conns["C"][0], int) and isinstance(conns["D"][0], int):
            initv = cell.get("parameters", {}).get("INITVAL", "0" * 16)
            # Only swap when C and D are asymmetric in INITVAL so functional behavior actually changes
            if initv[0:4] != initv[4:8] or initv[8:12] != initv[12:16]:
                conns["C"], conns["D"] = conns["D"], conns["C"]
                mutated_wire = True
    elif cell["type"] == "TRELLIS_COMB":
        conns = cell["connections"]
        for p in ("A", "B", "C", "D"):
            if p not in conns or conns[p] == []:
                conns[p] = ["1"]
        if "FCI" not in conns or conns["FCI"] == []:
            conns["FCI"] = ["0"]
if not mutated_wire:
    # Fallback: tie one live LUT input wire to constant "0" (1-wire routing fault)
    for cname, cell in sorted(mut_doc["modules"]["top"]["cells"].items()):
        if cell["type"] == "TRELLIS_COMB" and cell.get("parameters", {}).get("MODE", "LOGIC") == "LOGIC":
            conns = cell["connections"]
            for p in ("D", "C", "B", "A"):
                if isinstance(conns[p][0], int):
                    conns[p] = ["0"]
                    mutated_wire = True
                    break
        if mutated_wire:
            break
assert mutated_wire, "failed to inject 1-wire post-P&R mutant"
with open(mut_wire_json, "w", encoding="utf-8") as f:
    json.dump(mut_doc, f)
res_mw = run([yosys_bin, "-q", "-p", equiv_script("noble_k1_axi_stream", mut_wire_json, "std")], check=False)
if res_mw.returncode == 0:
    print("RTL_EQUIV_DENIED post-P&R 1-wire mutant unexpectedly passed")
    sys.exit(0)
print("MUTANT_POST_PNR_1WIRE_REJECTED_OK code=E_FPGA_POST_PNR_EQUIV_FAILED")

# Negative control B: 1-LUT-bit flip mutant in post_pnr.json (noble_fnv1a_hash_u8)
mut_lut_json = os.path.join(work, "fnv1a_mut_lut.json")
with open(pnr_paths["noble_fnv1a_hash_u8"], "r", encoding="utf-8") as f:
    mut_doc2 = json.load(f)
mutated_lut = False
for cname, cell in sorted(mut_doc2["modules"]["top"]["cells"].items()):
    if cell["type"] == "TRELLIS_COMB":
        conns = cell["connections"]
        for p in ("A", "B", "C", "D"):
            if p not in conns or conns[p] == []:
                conns[p] = ["1"]
        if "FCI" not in conns or conns["FCI"] == []:
            conns["FCI"] = ["0"]
        if not mutated_lut and cell.get("parameters", {}).get("MODE", "LOGIC") == "LOGIC":
            initv = cell.get("parameters", {}).get("INITVAL", "")
            if len(initv) == 16 and len(set(initv)) > 1:
                flipped = ("0" if initv[0] == "1" else "1") + initv[1:]
                cell["parameters"]["INITVAL"] = flipped
                mutated_lut = True
assert mutated_lut, "failed to inject 1-LUT-bit post-P&R mutant"
with open(mut_lut_json, "w", encoding="utf-8") as f:
    json.dump(mut_doc2, f)
res_ml = run([yosys_bin, "-q", "-p", equiv_script("noble_fnv1a_hash_u8", mut_lut_json, "fraig")], check=False)
if res_ml.returncode == 0:
    print("RTL_EQUIV_DENIED post-P&R 1-LUT-bit mutant unexpectedly passed")
    sys.exit(0)
print("MUTANT_POST_PNR_1LUT_REJECTED_OK code=E_FPGA_POST_PNR_EQUIV_FAILED")
print("RTL_EQUIV_STAGE_POST_PNR_OK")
PY"%
in

# Node 3: Bitstream Decompilation (`ecppack` -> `ecpunpack` -> Trellis LUT/routing
# Verilog reconstruction -> Yosys `equiv_induct`) + 1-bit `.bit` physical CRAM LUT-flip
# negative control (`E_FPGA_BITSTREAM_EQUIV_FAILED`) + `T1_RTL_HARDWARE` receipt binding.
# Implements r[FPGAPNR-BIT-01] and r[FPGAPNR-TIMING-01].
let bitstream_decompile_equiv_cmd =
  prologue
  ++ m%"WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT;
printf 'strash\n&get -n\n&fraig\n&put\nmap\n' > "$WORK/fraig.abc";
"$PYTHON" - "$YOSYS" "$NEXTPNR" "$ECPPACK" "$ECPUNPACK" "$B3SUM" "$GOLD" "$GATE" "$SIMLIB" "$WORK" "$TARGET_FMAX_MHZ" <<'PY'
import datetime, hashlib, json, os, re, shutil, subprocess, sys, time

yosys_bin, nextpnr_bin, ecppack_bin, ecpunpack_bin, b3sum_arg, gold_v, gate_v, simlib_v, work, target_fmax_s = sys.argv[1:11]
target_fmax = float(target_fmax_s)

b3sum_bin = shutil.which(b3sum_arg) or (b3sum_arg if os.path.isfile(b3sum_arg) else None)
if not b3sum_bin:
    print("RTL_EQUIV_DENIED E_FPGA_B3SUM_MISSING real b3sum binary is required (no blake2b fallback)")
    sys.exit(0)

def file_blake3(path):
    return subprocess.check_output([b3sum_bin, "--no-names", path], text=True).strip()

def file_sha256(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()

def dir_merkle_blake3(dir_path):
    entries = []
    for root, dirs, files in os.walk(dir_path):
        dirs.sort()
        files.sort()
        for fn in files:
            full = os.path.join(root, fn)
            rel = os.path.relpath(full, dir_path).replace(os.sep, "/")
            entries.append((rel, full))
    entries.sort(key=lambda x: x[0])
    paths = [p for _, p in entries]
    hashes = subprocess.check_output([b3sum_bin, "--no-names", *paths], text=True).splitlines()
    if len(hashes) != len(entries):
        raise RuntimeError("b3sum output line count mismatch during trellis_database Merkle hash")
    manifest = "".join(f"{rel}\0{h}\n" for (rel, _), h in zip(entries, hashes))
    p = subprocess.run([b3sum_bin, "--no-names"], input=manifest.encode("utf-8"), capture_output=True, check=True)
    return len(entries), p.stdout.decode("utf-8").strip()

# Resolve & verify ALL tool binaries, pytrellis.so, and trellis-database Merkle digest against
# pins/fpga-toolchain.json (`flake_equiv_profile`), failing closed on any mismatch.
if not os.path.isfile("pins/fpga-toolchain.json"):
    print("RTL_EQUIV_DENIED E_FPGA_TOOL_PINS_MISSING pins/fpga-toolchain.json not found")
    sys.exit(0)
with open("pins/fpga-toolchain.json", "r", encoding="utf-8") as f:
    pins = json.load(f)
profile = pins.get("flake_equiv_profile", {})

for tool_key, tool_bin in [
    ("yosys", yosys_bin),
    ("nextpnr_ecp5", nextpnr_bin),
    ("ecppack", ecppack_bin),
    ("ecpunpack", ecpunpack_bin),
]:
    resolved = shutil.which(tool_bin) or tool_bin
    expected_b3 = profile.get(tool_key, {}).get("blake3", "")
    if not expected_b3 or not os.path.isfile(resolved):
        print(f"RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISSING tool={tool_key}")
        sys.exit(0)
    actual_b3 = file_blake3(resolved)
    if actual_b3 != expected_b3:
        print(f"RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISMATCH tool={tool_key} expected={expected_b3} actual={actual_b3}")
        sys.exit(0)

pytrellis_dir = os.environ.get("PYTRELLIS_LIB_DIR", "")
if not pytrellis_dir:
    ep = shutil.which(ecpunpack_bin) or ecpunpack_bin
    cand = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(ep))), "lib", "trellis")
    if os.path.isdir(cand):
        pytrellis_dir = cand
pytrellis_so = os.path.join(pytrellis_dir, "pytrellis.so") if pytrellis_dir else ""
expected_pytrellis_b3 = profile.get("pytrellis", {}).get("blake3", "")
if not expected_pytrellis_b3 or not os.path.isfile(pytrellis_so):
    print("RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISSING tool=pytrellis")
    sys.exit(0)
actual_pytrellis_b3 = file_blake3(pytrellis_so)
if actual_pytrellis_b3 != expected_pytrellis_b3:
    print(f"RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISMATCH tool=pytrellis expected={expected_pytrellis_b3} actual={actual_pytrellis_b3}")
    sys.exit(0)
if pytrellis_dir not in sys.path:
    sys.path.insert(0, pytrellis_dir)

db_dir = os.environ.get("TRELLIS_DB_DIR", "")
if not db_dir:
    prof_db = profile.get("trellis_database", {}).get("nix_store_prefix", "").rstrip("/")
    if prof_db and os.path.isdir(prof_db):
        db_dir = prof_db

import pytrellis
if not db_dir:
    db_dir = pytrellis.get_database_path()
expected_db_merkle = profile.get("trellis_database", {}).get("merkle_blake3", "")
expected_db_count = int(profile.get("trellis_database", {}).get("file_count", 0))
if not expected_db_merkle or not os.path.isdir(db_dir):
    print("RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISSING tool=trellis_database")
    sys.exit(0)
actual_db_count, actual_db_merkle = dir_merkle_blake3(db_dir)
if actual_db_merkle != expected_db_merkle or (expected_db_count and actual_db_count != expected_db_count):
    print(
        f"RTL_EQUIV_DENIED E_FPGA_TOOL_PIN_MISMATCH tool=trellis_database "
        f"expected={expected_db_merkle}({expected_db_count}) actual={actual_db_merkle}({actual_db_count})"
    )
    sys.exit(0)
pytrellis.load_database(db_dir)

def run(cmd, check=True):
    return subprocess.run(cmd, check=check, capture_output=True, text=True)

REL_RE = re.compile(r"^(?:(25K|45K|85K)_)?(?:([NS])(\d+))?(?:([EW])(\d+))?_(.+)$")
HPBX_RE = re.compile(r"^G_HPBX(\d{4})$")
VPTX_RE = re.compile(r"^G_VPTX(\d{4})$")
HPRX_RE = re.compile(r"^G_HPRX(\d{4})$")

# Preload static ECP5 LFE5U-85F chip topology once across all kernels
base_chip = pytrellis.Chip("LFE5U-85F")
gd = base_chip.global_data
max_r = base_chip.get_max_row()
max_c = base_chip.get_max_col()

fc_cache = {}
zero_arc_cache = {}
for tname, tile in base_chip.tiles.items():
    tt = tile.info.type
    if tt not in fc_cache:
        tdb = pytrellis.get_tile_bitdata(pytrellis.TileLocator("ECP5", "LFE5U-85F", tt))
        fc_cache[tt] = [(fc.source, fc.sink) for fc in tdb.get_fixed_conns()]
        z = []
        for s in tdb.get_sinks():
            if s.startswith(("F0","F1","F2","F3","F4","F5","F6","F7","JDIA","JDIB")):
                mux = tdb.get_mux_data_for_sink(s)
                for src, ad in mux.arcs.items():
                    if len(ad.bits.bits) == 0:
                        z.append((s, src))
        zero_arc_cache[tt] = z

def globalise(r, c, name):
    m = HPBX_RE.match(name)
    if m:
        td = gd.get_tap_driver(r, c)
        side = "L" if td.dir == pytrellis.TapDir.LEFT else "R"
        return (r, td.col, f"{side}_HPBX{m.group(1)}")
    m = VPTX_RE.match(name)
    if m:
        q = gd.get_quadrant(r, c)
        try:
            sd = gd.get_spine_driver(q, c)
            return (sd.first, sd.second, name)
        except RuntimeError:
            return (r, c, name)
    m = HPRX_RE.match(name)
    if m:
        q = gd.get_quadrant(r, c)
        return (0, 0, f"G_{q}PCLK{int(m.group(1)[:2])}")
    if name.startswith("G_"):
        return (0, 0, name)
    if name.startswith(("L_HPBX", "R_HPBX")):
        return (r, c, name)
    m = REL_RE.match(name)
    if m:
        dev, ns, dy, ew, dx, rest = m.groups()
        if dev is not None and dev != "85K":
            return None
        nr, nc = r, c
        if ns == "N": nr -= int(dy)
        elif ns == "S": nr += int(dy)
        if ew == "E": nc += int(dx)
        elif ew == "W": nc -= int(dx)
        if nr < 0 or nr > max_r or nc < 0 or nc > max_c:
            return None
        return (nr, nc, rest)
    return (r, c, name)

def decompile_unpacked_config(unpacked_cfg_path, pnr_json_path, out_v_path, pnr_bel_json_path, top_name):
    with open(unpacked_cfg_path, "r", encoding="utf-8") as f:
        cc = pytrellis.ChipConfig.from_string(f.read())

    parent = {}
    def find(x):
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x
    def union(a, b):
        if a is None or b is None:
            return
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    # 1. Fixed metal connections across ECP5 silicon
    for tname, tile in base_chip.tiles.items():
        rc = tile.info.get_row_col()
        r, c = rc.first, rc.second
        for src, snk in fc_cache[tile.info.type]:
            union(globalise(r, c, src), globalise(r, c, snk))

    # 2. Programmed routing PIPs SOLELY from ecpunpack(bitstream)
    tile_arcs = {}
    arc_count = 0
    for tname, tcfg in cc.tiles.items():
        tile = base_chip.tiles[tname]
        rc = tile.info.get_row_col()
        r, c = rc.first, rc.second
        sinks = set()
        arc_map = {}
        for arc in tcfg.carcs:
            union(globalise(r, c, arc.source), globalise(r, c, arc.sink))
            sinks.add(arc.sink)
            arc_map[arc.sink] = arc.source
            arc_count += 1
            m = re.match(r"G_([TBLR]DCC\d+)CLKI", arc.sink)
            if m:
                dcc = m.group(1)
                union(globalise(r, c, f"G_CLKI_{dcc}"), globalise(r, c, f"G_CLKO_{dcc}"))
        tile_arcs[(r, c, tile.info.type)] = (sinks, arc_map)

    # 3. Zero-bit default mux arcs (F0..F7, JDIA/JDIB) unless overridden in unpacked.config
    for tname, tile in base_chip.tiles.items():
        z_arcs = zero_arc_cache[tile.info.type]
        if not z_arcs:
            continue
        rc = tile.info.get_row_col()
        r, c = rc.first, rc.second
        sinks, _ = tile_arcs.get((r, c, tile.info.type), (set(), {}))
        for snk, src in z_arcs:
            if snk not in sinks:
                union(globalise(r, c, src), globalise(r, c, snk))

    # Read ONLY top-level port signatures + physical PIO pad coordinates (LPF/package ballout)
    # and emit BEL-annotated normalized post_pnr.json for 1-to-1 physical silicon coordinate equiv.
    with open(pnr_json_path, "r", encoding="utf-8") as f:
        pnr_doc = json.load(f)
    pnr = pnr_doc["modules"]["top"]
    if pnr_bel_json_path is not None:
        port_names = set(pnr["ports"].keys())
        pnr["netnames"] = {k: v for k, v in pnr["netnames"].items() if k in port_names}
        for cell in pnr["cells"].values():
            if cell["type"] == "TRELLIS_COMB":
                conns = cell["connections"]
                for p in ("A", "B", "C", "D"):
                    if p not in conns or conns[p] == []:
                        conns[p] = ["1"]
                if "FCI" not in conns or conns["FCI"] == []:
                    conns["FCI"] = ["0"]
                m = re.match(r"X(\d+)/Y(\d+)/SLICE([ABCD])\.K([01])", cell["attributes"]["NEXTPNR_BEL"])
                if m and conns.get("F"):
                    bname = f"bel_comb_X{m.group(1)}_Y{m.group(2)}_{m.group(3)}{m.group(4)}"
                    pnr["netnames"][bname] = {"hide_name": 0, "bits": conns["F"], "attributes": {}}
            elif cell["type"] == "TRELLIS_FF":
                m = re.match(r"X(\d+)/Y(\d+)/SLICE([ABCD])\.FF([01])", cell["attributes"]["NEXTPNR_BEL"])
                if m and cell["connections"].get("Q"):
                    bname = f"bel_ff_X{m.group(1)}_Y{m.group(2)}_{m.group(3)}{m.group(4)}"
                    pnr["netnames"][bname] = {"hide_name": 0, "bits": cell["connections"]["Q"], "attributes": {}}
        with open(pnr_bel_json_path, "w", encoding="utf-8") as f:
            json.dump(pnr_doc, f)

    ports = pnr["ports"]
    bit_to_port = {
        b: (pn, idx, len(pi["bits"]), pi["direction"])
        for pn, pi in ports.items()
        for idx, b in enumerate(pi["bits"])
    }
    pio_map = []
    for cell in pnr["cells"].values():
        if cell["type"] == "TRELLIS_IO":
            m = re.match(r"X(\d+)/Y(\d+)/PIO([ABCD])", cell["attributes"]["NEXTPNR_BEL"])
            pname, idx, width, pdir = bit_to_port[cell["connections"]["B"][0]]
            pio_map.append((pname, idx, width, pdir, int(m.group(1)), int(m.group(2)), m.group(3)))

    # Name every active LUT/CCU2 and FF output root purely by physical silicon coordinate.
    root_to_vname = {}
    for tname, tcfg in sorted(cc.tiles.items()):
        tile = base_chip.tiles[tname]
        if tile.info.type != "PLC2":
            continue
        rc = tile.info.get_row_col()
        r, c = rc.first, rc.second
        sinks, _ = tile_arcs.get((r, c, "PLC2"), (set(), {}))
        enums = {e.name: e.value for e in tcfg.cenums}
        words = {w.name for w in tcfg.cwords}
        for sidx, sl in enumerate("ABCD"):
            mode = enums.get(f"SLICE{sl}.MODE", "LOGIC")
            for k in (0, 1):
                ki = 2 * sidx + k
                init_key = f"SLICE{sl}.K{k}.INIT"
                if (init_key in words) or (mode == "CCU2") or any(a.source == f"F{ki}" for a in tcfg.carcs) or any(f"SLICE{sl}.{p}{k}MUX" in enums for p in "ABCD"):
                    out_w = (f"F5{sl}_SLICE" if k == 0 else f"FX{sl}_SLICE") if mode == "CCU2" else f"F{ki}_SLICE"
                    rt = find(globalise(r, c, out_w))
                    root_to_vname[rt] = f"bel_comb_X{c}_Y{r}_{sl}{k}"
            if f"MUXCLK{sidx}" in sinks:
                for k in (0, 1):
                    ki = 2 * sidx + k
                    if any(a.source == f"Q{ki}" for a in tcfg.carcs) or f"SLICE{sl}.REG{k}.REGSET" in enums or f"SLICE{sl}.REG{k}.SD" in enums:
                        rt = find(globalise(r, c, f"Q{ki}_SLICE"))
                        root_to_vname[rt] = f"bel_ff_X{c}_Y{r}_{sl}{k}"

    def vnet(g):
        if g is None:
            return None
        rt = find(g)
        if rt not in root_to_vname:
            root_to_vname[rt] = f"n_{len(root_to_vname)}"
        return root_to_vname[rt]

    port_decls = [
        f"    {pi['direction']} wire {pn}" if len(pi["bits"]) == 1
        else f"    {pi['direction']} wire [{len(pi['bits'])-1}:0] {pn}"
        for pn, pi in ports.items()
    ]
    body = []
    used_nets = set()
    driven_nets = set()

    def ref(g, default="1'b0"):
        vn = vnet(g)
        if vn is None:
            return default
        used_nets.add(vn)
        return vn

    def drv(g):
        vn = vnet(g)
        used_nets.add(vn)
        driven_nets.add(vn)
        return vn

    for pname, idx, width, pdir, x, y, letter in pio_map:
        pexpr = f"{pname}[{idx}]" if width > 1 else pname
        if pdir == "input":
            body.append(f"    assign {drv(globalise(y, x, f'JPADDI{letter}_PIO'))} = {pexpr};")
        else:
            body.append(f"    assign {pexpr} = {ref(globalise(y, x, f'PADDO{letter}_PIO'))};")

    comb_count = 0
    ff_count = 0
    for tname, tcfg in sorted(cc.tiles.items()):
        tile = base_chip.tiles[tname]
        if tile.info.type != "PLC2":
            continue
        rc = tile.info.get_row_col()
        r, c = rc.first, rc.second
        sinks, arc_map = tile_arcs.get((r, c, "PLC2"), (set(), {}))
        enums = {e.name: e.value for e in tcfg.cenums}
        words = {w.name: "".join("1" if b else "0" for b in reversed(list(w.value))) for w in tcfg.cwords}

        for sidx, sl in enumerate("ABCD"):
            mode = enums.get(f"SLICE{sl}.MODE", "LOGIC")
            cemux = enums.get(f"SLICE{sl}.CEMUX", "CE")
            clkmux = enums.get(f"SLICE{sl}.CLKMUX", "CLK")
            lsr_src = arc_map.get(f"MUXLSR{sidx}", "LSR0")
            lsrmux = enums.get(f"{lsr_src}.LSRMUX", "LSR")
            srmode = enums.get(f"{lsr_src}.SRMODE", "LSR_OVER_CE")
            gsr = enums.get(f"SLICE{sl}.GSR", "ENABLED")

            fci_slice = ["FCI_SLICE", "FCOA_SLICE", "FCOB_SLICE", "FCOC_SLICE"][sidx]
            fco_slice = ["FCOA_SLICE", "FCOB_SLICE", "FCOC_SLICE", "FCO_SLICE"][sidx]
            fco_mid = f"w_fco_r{r}_c{c}_s{sl}"
            k0_emitted = False

            for k in (0, 1):
                ki = 2 * sidx + k
                init_key = f"SLICE{sl}.K{k}.INIT"
                out_wire_name = (f"F5{sl}_SLICE" if k == 0 else f"FX{sl}_SLICE") if mode == "CCU2" else f"F{ki}_SLICE"
                f_is_used = (
                    (init_key in words)
                    or (mode == "CCU2")
                    or any(a.source == f"F{ki}" for a in tcfg.carcs)
                    or any(f"SLICE{sl}.{p}{k}MUX" in enums for p in "ABCD")
                )
                if not f_is_used:
                    continue
                # ECP5 PLC2 hardware SRAM default for K0.INIT / K1.INIT is 16'hFFFF
                initval = words.get(init_key, "1" * 16)
                inj1 = enums.get(f"SLICE{sl}.CCU2.INJECT1_{k}", "YES")
                pins = {}
                for p in "ABCD":
                    mv = enums.get(f"SLICE{sl}.{p}{k}MUX", f"{p}{k}")
                    if mv == "1":
                        pins[p] = "1'b1"
                    elif mv == "0":
                        pins[p] = "1'b0"
                    else:
                        pins[p] = ref(globalise(r, c, f"{p}{ki}_SLICE"), "1'b1")
                m_mux = enums.get(f"SLICE{sl}.M{k}MUX", f"M{k}")
                m_pin = "1'b1" if m_mux == "1" else ref(globalise(r, c, f"M{ki}_SLICE"), "1'b0")

                if k == 0:
                    fci_pin = ref(globalise(r, c, fci_slice), "1'b0")
                    fco_pin = fco_mid
                    body.append(f"    wire {fco_mid};")
                    k0_emitted = True
                else:
                    fci_pin = fco_mid if k0_emitted else "1'b0"
                    fco_pin = drv(globalise(r, c, fco_slice)) if mode == "CCU2" else ""

                f_pin = drv(globalise(r, c, out_wire_name))
                if mode == "LOGIC" and k == 0 and f"F{ki}" in sinks and arc_map.get(f"F{ki}") == f"F5{sl}_SLICE":
                    f1_pin = ref(globalise(r, c, f"F{ki+1}_SLICE"), "1'b0")
                    ofx_pin = drv(globalise(r, c, f"F5{sl}_SLICE"))
                    fxa_pin, fxb_pin = "1'b0", "1'b0"
                elif mode == "LOGIC" and k == 1 and f"F{ki}" in sinks and arc_map.get(f"F{ki}") == f"FX{sl}_SLICE":
                    f1_pin = "1'b0"
                    fxa_pin = ref(globalise(r, c, f"FXA{sl}_SLICE"), "1'b0")
                    fxb_pin = ref(globalise(r, c, f"FXB{sl}_SLICE"), "1'b0")
                    ofx_pin = drv(globalise(r, c, f"FX{sl}_SLICE"))
                else:
                    f1_pin, fxa_pin, fxb_pin, ofx_pin = "1'b0", "1'b0", "1'b0", ""

                fco_conn = f", .FCO({fco_pin})" if fco_pin else ""
                ofx_conn = f", .OFX({ofx_pin})" if ofx_pin else ""
                body.append(
                    f"    TRELLIS_COMB #(.MODE(\"{mode}\"), .INITVAL(16'b{initval}), "
                    f".CCU2_INJECT1(\"{inj1}\"), .IS_Z1(1'b{k})) "
                    f"u_comb_r{r}_c{c}_{sl}{k} ("
                    f".A({pins['A']}), .B({pins['B']}), .C({pins['C']}), .D({pins['D']}), .M({m_pin}), "
                    f".FCI({fci_pin}), .F1({f1_pin}), .FXA({fxa_pin}), .FXB({fxb_pin}), "
                    f".F({f_pin}){fco_conn}{ofx_conn});"
                )
                comb_count += 1

            if f"MUXCLK{sidx}" in sinks:
                for k in (0, 1):
                    ki = 2 * sidx + k
                    q_used = any(a.source == f"Q{ki}" for a in tcfg.carcs) or f"SLICE{sl}.REG{k}.REGSET" in enums or f"SLICE{sl}.REG{k}.SD" in enums
                    if not q_used:
                        continue
                    regset = enums.get(f"SLICE{sl}.REG{k}.REGSET", "SET")
                    sd = enums.get(f"SLICE{sl}.REG{k}.SD", "1")
                    lsrmode = enums.get(f"SLICE{sl}.REG{k}.LSRMODE", "LSR")
                    clk_pin = ref(globalise(r, c, f"CLK{sidx}_SLICE"), "1'b0")
                    ce_pin = "1'b1" if cemux == "1" else ("1'b0" if cemux == "0" else ref(globalise(r, c, f"CE{sidx}_SLICE"), "1'b1"))
                    lsr_pin = ref(globalise(r, c, f"LSR{sidx}_SLICE"), "1'b0")
                    di_pin = ref(globalise(r, c, f"DI{ki}_SLICE"), "1'b0")
                    m_pin = ref(globalise(r, c, f"M{ki}_SLICE"), "1'b0")
                    q_pin = drv(globalise(r, c, f"Q{ki}_SLICE"))
                    body.append(
                        f"    TRELLIS_FF #(.GSR(\"{gsr}\"), .CEMUX(\"{cemux}\"), .CLKMUX(\"{clkmux}\"), "
                        f".LSRMUX(\"{lsrmux}\"), .SRMODE(\"{srmode}\"), .REGSET(\"{regset}\"), "
                        f".LSRMODE(\"{lsrmode}\"), .SD(\"{sd}\")) "
                        f"u_ff_r{r}_c{c}_{sl}{k} ("
                        f".CLK({clk_pin}), .CE({ce_pin}), .LSR({lsr_pin}), .DI({di_pin}), .M({m_pin}), .Q({q_pin}));"
                    )
                    ff_count += 1

    wire_decls = [f"    wire {vn};" if vn in driven_nets else f"    wire {vn} = 1'b0;" for vn in sorted(used_nets)]
    with open(out_v_path, "w", encoding="utf-8") as f:
        f.write(f"module {top_name} (\n" + ",\n".join(port_decls) + "\n);\n")
        f.write("\n".join(wire_decls) + "\n")
        f.write("\n".join(body) + "\nendmodule\n")
    return {"comb_cells": comb_count, "ff_cells": ff_count, "routing_arcs": arc_count, "nets": len(used_nets)}

def check_decompiled_vs_pnr(kernel, pnr_bel_json, decompiled_v, mode):
    script = (
        f"read_json {pnr_bel_json}; rename top gold; "
        f"techmap -autoproc -map {simlib_v}; flatten; opt; async2sync; opt; design -stash gold; "
        f"read_verilog -sv {simlib_v} {decompiled_v}; hierarchy -check -top {kernel}; proc; flatten; "
        f"opt; async2sync; opt; rename {kernel} gate; design -stash gate; "
        f"design -copy-from gold -as gold gold; design -copy-from gate -as gate gate; "
        f"equiv_make gold gate equiv_{kernel}; hierarchy -top equiv_{kernel}; proc; opt; "
        f"equiv_simple -short; equiv_induct -seq 2; equiv_status -assert"
    )
    return run([yosys_bin, "-q", "-p", script], check=False)

KERNELS = [
    ("noble_fnv1a_hash_u8",
     "w:s1_valid w:s1_byte w:s1_last w:hash_acc w:out_valid w:out_val w:out_last",
     "fraig"),
    ("noble_rfc1071_cksum_u8",
     "w:acc_r w:s1_valid w:s1_raw_sum w:s1_last w:out_valid w:out_val w:out_last",
     "std"),
    ("noble_k1_axi_stream",
     "w:s1_valid w:s1_match w:s1_last w:acc w:s2_valid w:s2_count w:s2_last w:out_valid w:out_data w:out_last",
     "std"),
    ("noble_chacha20_qr_rtl",
     "w:s1_valid w:s1_last w:s1_a w:s1_b w:s1_c w:s1_d w:s2_valid w:s2_last w:s2_a w:s2_b w:s2_c w:s2_d w:s3_valid w:s3_last w:s3_a w:s3_b w:s3_c w:s3_d w:out_valid w:out_last w:out_a w:out_b w:out_c w:out_d",
     "std"),
]

t_start = time.time()
receipt_kernels = {}
k1_artifacts = {}

for kernel, keeps, mode in KERNELS:
    tk = time.time()
    synth_json = os.path.join(work, f"{kernel}_synth.json")
    pnr_json = os.path.join(work, f"{kernel}_post_pnr.json")
    pnr_bel_json = os.path.join(work, f"{kernel}_post_pnr_bel.json")
    rep_json = os.path.join(work, f"{kernel}_report.json")
    cfg_path = os.path.join(work, f"{kernel}.config")
    bit_path = os.path.join(work, f"{kernel}.bit")
    unpacked_cfg = os.path.join(work, f"{kernel}_unpacked.config")
    decompiled_v = os.path.join(work, f"{kernel}_decompiled.v")

    if mode == "fraig":
        synth_cmd = (
            f"read_verilog -lib -specify +/ecp5/cells_sim.v +/ecp5/cells_bb.v; "
            f"read_verilog -sv {gate_v}; hierarchy -check -top {kernel}; proc; opt; wreduce; peepopt; opt_clean; "
            f"setattr -set keep 1 {keeps}; synth_ecp5 -top {kernel} -run map_ram: -json {synth_json}"
        )
    else:
        synth_cmd = (
            f"read_verilog -sv {gate_v}; hierarchy -check -top {kernel}; proc; opt; "
            f"setattr -set keep 1 {keeps}; synth_ecp5 -top {kernel} -json {synth_json}"
        )
    run([yosys_bin, "-q", "-p", synth_cmd])
    run([
        nextpnr_bin, "-q", "--85k", "--package", "CABGA756", "--speed", "6",
        "--seed", "1", "--freq", str(target_fmax), "--lpf-allow-unconstrained",
        "--json", synth_json, "--write", pnr_json, "--textcfg", cfg_path, "--report", rep_json,
    ])
    with open(rep_json, "r", encoding="utf-8") as f:
        rep = json.load(f)
    achieved = min(float(v["achieved"]) for v in rep["fmax"].values())
    if achieved < target_fmax:
        print(f"RTL_EQUIV_DENIED E_FPGA_TIMING_VIOLATION kernel={kernel} achieved={achieved:.2f}")
        sys.exit(0)

    run([ecppack_bin, cfg_path, bit_path])
    run([ecpunpack_bin, bit_path, unpacked_cfg])
    stats = decompile_unpacked_config(unpacked_cfg, pnr_json, decompiled_v, pnr_bel_json, kernel)

    res = check_decompiled_vs_pnr(kernel, pnr_bel_json, decompiled_v, mode)
    if res.returncode != 0:
        print(f"RTL_EQUIV_DENIED E_FPGA_BITSTREAM_EQUIV_FAILED kernel={kernel}")
        sys.exit(0)

    pnr_b3 = file_blake3(pnr_json)
    print(
        f"BITSTREAM_DECOMPILE_EQUIV_PASS kernel={kernel} "
        f"comb={stats['comb_cells']} ff={stats['ff_cells']} arcs={stats['routing_arcs']} "
        f"fmax_mhz={achieved:.2f} post_pnr_blake3={pnr_b3}"
    )

    receipt_kernels[kernel] = {
        "target_device": "LFE5U-85F-6CABGA756",
        "bitstream_decompile_equiv_passed": True,
        "timing_closure_passed": achieved >= target_fmax,
        "achieved_fmax_mhz": round(achieved, 2),
        "target_fmax_mhz": target_fmax,
        "timing_margin_mhz": round(achieved - target_fmax, 2),
        "decompiled_comb_cells": stats["comb_cells"],
        "decompiled_ff_cells": stats["ff_cells"],
        "decompiled_routing_arcs": stats["routing_arcs"],
        "decompiled_nets": stats["nets"],
        "bitstream_bytes": os.path.getsize(bit_path),
        "post_pnr_blake3": pnr_b3,
        "bitstream_blake3": file_blake3(bit_path),
        "bitstream_sha256": file_sha256(bit_path),
        "unpacked_config_blake3": file_blake3(unpacked_cfg),
        "decompiled_netlist_blake3": file_blake3(decompiled_v),
        "elapsed_ms": round((time.time() - tk) * 1000.0, 2),
    }
    if kernel == "noble_k1_axi_stream":
        k1_artifacts = {"bit": bit_path, "pnr_json": pnr_json, "pnr_bel": pnr_bel_json}

# Fail-closed 1-bit physical CRAM LUT-flip negative control directly on `noble_k1_axi_stream.bit`!
mut_bit = os.path.join(work, "noble_k1_axi_stream_mut1bit.bit")
mut_unpacked = os.path.join(work, "noble_k1_axi_stream_mut1bit_unpacked.config")
mut_decompiled = os.path.join(work, "noble_k1_axi_stream_mut1bit_decompiled.v")

bs = pytrellis.Bitstream.read_bit(k1_artifacts["bit"])
mut_chip = bs.deserialise_chip()
mut_cc = pytrellis.ChipConfig.from_chip(mut_chip)
tdb_plc = pytrellis.get_tile_bitdata(pytrellis.TileLocator("ECP5", "LFE5U-85F", "PLC2"))
wd_k0 = tdb_plc.get_data_for_setword("SLICEA.K0.INIT")
flipped_info = None
for tname, tcfg in sorted(mut_cc.tiles.items()):
    tile = mut_chip.tiles[tname]
    if tile.info.type != "PLC2":
        continue
    enums = {e.name: e.value for e in tcfg.cenums}
    if enums.get("SLICEA.MODE", "LOGIC") != "LOGIC":
        continue
    for w in tcfg.cwords:
        if w.name == "SLICEA.K0.INIT":
            cb = next(iter(wd_k0.bits[15].bits))
            old_v = tile.cram.bit(cb.frame, cb.bit)
            tile.cram.set_bit(cb.frame, cb.bit, not old_v)
            flipped_info = {
                "tile": tname,
                "word": "SLICEA.K0.INIT",
                "lut_entry_bit": 15,
                "cram_frame": int(cb.frame),
                "cram_bit": int(cb.bit),
                "old_val": int(old_v),
                "new_val": int(not old_v),
            }
            break
    if flipped_info:
        break

assert flipped_info is not None, "failed to locate live LOGIC LUT in .bit for 1-bit CRAM mutation"
pytrellis.Bitstream.serialise_chip(mut_chip).write_bit(mut_bit)

orig_bytes = open(k1_artifacts["bit"], "rb").read()
mut_bytes = open(mut_bit, "rb").read()
diff_bytes = sum(1 for a, b in zip(orig_bytes, mut_bytes) if a != b)

run([ecpunpack_bin, mut_bit, mut_unpacked])
decompile_unpacked_config(mut_unpacked, k1_artifacts["pnr_json"], mut_decompiled, None, "noble_k1_axi_stream")
res_mut = check_decompiled_vs_pnr("noble_k1_axi_stream", k1_artifacts["pnr_bel"], mut_decompiled, "std")
if res_mut.returncode == 0:
    print("RTL_EQUIV_DENIED 1-bit .bit LUT-flip mutant unexpectedly passed")
    sys.exit(0)
print(
    f"MUTANT_BITSTREAM_1BIT_LUT_REJECTED_OK code=E_FPGA_BITSTREAM_EQUIV_FAILED "
    f"tile={flipped_info['tile']} frame={flipped_info['cram_frame']} bit={flipped_info['cram_bit']} "
    f"bitstream_diff_bytes={diff_bytes}"
)

# NEVER emit a PASS receipt or hardcoded verdicts for other stages inside parallel Node 3!
# Emit ONLY Node 3's own verified stage evidence JSON to stdout; Node 6 merges & verifies all
# 5 stages (including Node 2 <-> Node 3 post_pnr_blake3 coupling), and Node 8 emits the
# T1_RTL_HARDWARE receipt STRICTLY AFTER Node 7 `passed` condition.
yosys_ver = run([yosys_bin, "-V"]).stdout.strip()
nextpnr_ver = run([nextpnr_bin, "--version"], check=False).stderr.strip() or run([nextpnr_bin, "--version"], check=False).stdout.strip()
ecppack_ver = run([ecppack_bin, "--version"], check=False).stdout.strip() or run([ecppack_bin, "--version"], check=False).stderr.strip()
stage3_evidence = {
    "target_fmax_mhz": target_fmax,
    "elapsed_ms": round((time.time() - t_start) * 1000.0, 2),
    "sources": {
        "lean_golden_netlists_path": gold_v,
        "lean_netlist_blake3": file_blake3(gold_v),
        "rtl_kernels_path": gate_v,
        "rtl_source_blake3": file_blake3(gate_v),
        "ecp5_cell_simlib_path": simlib_v,
        "ecp5_cell_simlib_blake3": file_blake3(simlib_v),
        "fpga_toolchain_pins_path": "pins/fpga-toolchain.json",
        "fpga_toolchain_pins_blake3": file_blake3("pins/fpga-toolchain.json"),
    },
    "toolchain_live_execution": {
        "yosys_version": yosys_ver,
        "yosys_blake3": file_blake3(shutil.which(yosys_bin) or yosys_bin),
        "nextpnr_ecp5_version": nextpnr_ver.splitlines()[0] if nextpnr_ver else "",
        "nextpnr_ecp5_blake3": file_blake3(shutil.which(nextpnr_bin) or nextpnr_bin),
        "ecppack_version": ecppack_ver.splitlines()[0] if ecppack_ver else "",
        "ecppack_blake3": file_blake3(shutil.which(ecppack_bin) or ecppack_bin),
        "ecpunpack_blake3": file_blake3(shutil.which(ecpunpack_bin) or ecpunpack_bin),
        "pytrellis_blake3": actual_pytrellis_b3,
        "trellis_database_merkle_blake3": actual_db_merkle,
        "trellis_database_file_count": actual_db_count,
        "all_tool_pins_verified": True,
        "timing_allow_fail": False,
        "nextpnr_seed": 1,
    },
    "kernels": receipt_kernels,
    "bitstream_1bit_cram_lut_flip": {
        "kernel": "noble_k1_axi_stream",
        "rejected": True,
        "error_code": "E_FPGA_BITSTREAM_EQUIV_FAILED",
        "mutation": flipped_info,
        "bitstream_differing_bytes": diff_bytes,
        "mutated_bitstream_blake3": file_blake3(mut_bit),
    },
}
print("BITSTREAM_STAGE_EVIDENCE_JSON=" + json.dumps(stage3_evidence, sort_keys=True, separators=(",", ":")))
print("RTL_EQUIV_STAGE_BITSTREAM_DECOMPILE_OK")
PY"%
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
  ++ m%"PY_SCRIPT="$(mktemp)"; trap 'rm -f "$PY_SCRIPT"' EXIT;
cat <<'PY' > "$PY_SCRIPT"
import json, re, sys

merged = sys.stdin.read()
EXPECTED_KERNELS = {
    "noble_fnv1a_hash_u8",
    "noble_rfc1071_cksum_u8",
    "noble_k1_axi_stream",
    "noble_chacha20_qr_rtl",
}

def deny(reason):
    print(f"RTL_EQUIV_DENIED {reason}")
    sys.exit(0)

if "RTL_EQUIV_DENIED" in merged:
    deny("upstream_stage_emitted_RTL_EQUIV_DENIED")

required_stage_tags = [
    "RTL_EQUIV_STAGE_PRE_SYNTH_OK",
    "RTL_EQUIV_STAGE_POST_SYNTH_OK",
    "RTL_EQUIV_STAGE_POST_PNR_OK",
    "RTL_EQUIV_STAGE_BITSTREAM_DECOMPILE_OK",
    "RTL_EQUIV_STAGE_MUTANT_OK",
]
for tag in required_stage_tags:
    if tag not in merged:
        deny(f"missing_stage_tag={tag}")

pre_synth_kernels = set(re.findall(r"PRE_SYNTH_EQUIV_PASS\s+kernel=([A-Za-z0-9_]+)", merged))
post_synth_kernels = set(re.findall(r"POST_SYNTH_ECP5_EQUIV_PASS\s+kernel=([A-Za-z0-9_]+)", merged))
post_pnr_matches = re.findall(
    r"POST_PNR_EQUIV_PASS\s+kernel=([A-Za-z0-9_]+)\s+fmax_mhz=([0-9.]+)\s+target_fmax_mhz=([0-9.]+)\s+post_pnr_blake3=([0-9a-f]{64})",
    merged,
)
bitstream_matches = re.findall(
    r"BITSTREAM_DECOMPILE_EQUIV_PASS\s+kernel=([A-Za-z0-9_]+)\s+comb=\d+\s+ff=\d+\s+arcs=\d+\s+fmax_mhz=([0-9.]+)\s+post_pnr_blake3=([0-9a-f]{64})",
    merged,
)

post_pnr_b3 = {k: h for (k, _, _, h) in post_pnr_matches}
bitstream_b3 = {k: h for (k, _, h) in bitstream_matches}
timing_ok_kernels = {k for (k, f, t, _) in post_pnr_matches if float(f) >= float(t)}

if pre_synth_kernels != EXPECTED_KERNELS:
    deny(f"pre_synth_kernels_incomplete={sorted(pre_synth_kernels)}")
if post_synth_kernels != EXPECTED_KERNELS:
    deny(f"post_synth_kernels_incomplete={sorted(post_synth_kernels)}")
if set(post_pnr_b3.keys()) != EXPECTED_KERNELS:
    deny(f"post_pnr_kernels_incomplete={sorted(post_pnr_b3.keys())}")
if set(bitstream_b3.keys()) != EXPECTED_KERNELS:
    deny(f"bitstream_kernels_incomplete={sorted(bitstream_b3.keys())}")
if timing_ok_kernels != EXPECTED_KERNELS:
    deny(f"timing_closure_incomplete={sorted(timing_ok_kernels)}")

# Cryptographic coupling: Node 2's verified post_pnr.json BLAKE3 MUST match Node 3's
# decompiled post_pnr.json BLAKE3 bit-for-bit for all 4 kernels!
for k in sorted(EXPECTED_KERNELS):
    if post_pnr_b3[k] != bitstream_b3[k]:
        deny(f"E_FPGA_PNR_BITSTREAM_CHAIN_MISMATCH kernel={k} node2={post_pnr_b3[k]} node3={bitstream_b3[k]}")

mutant_checks = {
    "pre_synth_1bit_mutant": "MUTANT_PRE_SYNTH_REJECTED_OK" in merged,
    "post_synth_ecp5_1bit_mutant": "MUTANT_POST_SYNTH_REJECTED_OK" in merged,
    "post_pnr_1wire_routing_swap": "MUTANT_POST_PNR_1WIRE_REJECTED_OK" in merged,
    "post_pnr_1lut_bit_flip": "MUTANT_POST_PNR_1LUT_REJECTED_OK" in merged,
    "bitstream_1bit_cram_lut_flip": "MUTANT_BITSTREAM_1BIT_LUT_REJECTED_OK" in merged,
}
mutants_rejected_count = sum(1 for v in mutant_checks.values() if v)
if mutants_rejected_count != 5:
    missing_m = [k for k, v in mutant_checks.items() if not v]
    deny(f"mutants_rejected={mutants_rejected_count}/5 missing={missing_m}")

ev_matches = re.findall(r"BITSTREAM_STAGE_EVIDENCE_JSON=(\{[^\n]+\})", merged)
if len(ev_matches) != 1:
    deny(f"missing_or_duplicate_bitstream_stage_evidence count={len(ev_matches)}")
stage3_ev = json.loads(ev_matches[0])
for k in sorted(EXPECTED_KERNELS):
    k_ev = stage3_ev.get("kernels", {}).get(k)
    if not k_ev or k_ev.get("post_pnr_blake3") != post_pnr_b3[k]:
        deny(f"stage3_evidence_post_pnr_mismatch kernel={k}")

verified_summary = {
    "pre_synth_equiv_passed": len(pre_synth_kernels),
    "post_synth_ecp5_equiv_passed": len(post_synth_kernels),
    "post_pnr_equiv_passed": len(post_pnr_b3),
    "bitstream_decompile_equiv_passed": len(bitstream_b3),
    "timing_closure_passed": len(timing_ok_kernels),
    "post_pnr_chain_verified": True,
    "mutants_rejected_count": mutants_rejected_count,
    "mutants_total": 5,
    "mutant_verdicts": mutant_checks,
    "stage3_evidence": stage3_ev,
}
print("VERIFIED_STAGE_SUMMARY_JSON=" + json.dumps(verified_summary, sort_keys=True, separators=(",", ":")))
print(
    f"RTL_EQUIV_ALL_VERDICTS status=PASS "
    f"kernels={len(pre_synth_kernels)}/4 "
    f"post_synth={len(post_synth_kernels)}/4 "
    f"post_pnr={len(post_pnr_b3)}/4 "
    f"bitstream_decompile={len(bitstream_b3)}/4 "
    f"timing={len(timing_ok_kernels)}/4 "
    f"mutants_rejected={mutants_rejected_count}/5"
)
PY
"$PYTHON" "$PY_SCRIPT"
"%
in

# Node 8: Executed STRICTLY AFTER Node 7 (`passed` condition). Emits T1_RTL_HARDWARE
# receipt ONLY from parsed live verdicts of all 5 verified stages (never hardcoded in Node 3).
let emit_pass_cmd =
  prologue
  ++ m%"PY_SCRIPT="$(mktemp)"; trap 'rm -f "$PY_SCRIPT"' EXIT;
cat <<'PY' > "$PY_SCRIPT"
import json, os, re, sys

inp = sys.stdin.read()
if "RTL_EQUIV_ALL_VERDICTS status=PASS" not in inp or "RTL_EQUIV_DENIED" in inp:
    sys.stderr.write("NOBLE_RTL_EQUIV_WORKFLOW_DENIED missing_verified_pass_token\n")
    sys.exit(1)

if os.environ.get("NOBLE_RTL_EMIT_RECEIPT", "") == "1":
    m = re.search(r"VERIFIED_STAGE_SUMMARY_JSON=(\{[^\n]+\})", inp)
    if not m:
        sys.stderr.write("NOBLE_RTL_EQUIV_WORKFLOW_DENIED missing_verified_stage_summary\n")
        sys.exit(1)
    vs = json.loads(m.group(1))
    assert vs["pre_synth_equiv_passed"] == 4
    assert vs["post_synth_ecp5_equiv_passed"] == 4
    assert vs["post_pnr_equiv_passed"] == 4
    assert vs["bitstream_decompile_equiv_passed"] == 4
    assert vs["timing_closure_passed"] == 4
    assert vs["post_pnr_chain_verified"] is True
    assert vs["mutants_rejected_count"] == 5

    s3 = vs["stage3_evidence"]
    mv = vs["mutant_verdicts"]
    kernels_out = {}
    for k, kv in sorted(s3["kernels"].items()):
        entry = dict(kv)
        entry["post_pnr_equiv_passed"] = True
        entry["post_pnr_chain_blake3_matched"] = True
        kernels_out[k] = entry

    receipt = {
        "schema": "noble-fpga-pnr-bitstream-equiv-receipt/v1",
        "change_id": "formal-fpga-pnr-and-bitstream-equivalence-proof",
        "requirements": ["FPGAPNR-PNR-01", "FPGAPNR-BIT-01", "FPGAPNR-TIMING-01"],
        "verification_tier": "T1_RTL_HARDWARE",
        "status": "PASS",
        "residual_assumptions": [
            "fpga_place_route_bitstream_tooling",
            "microarchitectural_side_channels",
            "pinned_external_verifier_binaries",
        ],
        "residual_assumption_notes": "Physical FPGA silicon fabrication, power/thermal/EM side-channels, SRAM SEU radiation faults, and pinned external EDA/verifier binaries remain outside the formal equivalence proof boundary.",
        "equivalence_chain": [
            "Lean 4.35 NobleRtlNetlistExtract.lean == tools/noble-rtl/golden_netlists.v",
            f"golden_netlists.v == tools/noble-rtl/noble_kernels_rtl.v ({vs['pre_synth_equiv_passed']}/4 pre-synth)",
            f"golden_netlists.v == synth_ecp5(noble_kernels_rtl.v) ({vs['post_synth_ecp5_equiv_passed']}/4 post-synth_ecp5)",
            f"golden_netlists.v == nextpnr-ecp5 --write post_pnr.json ({vs['post_pnr_equiv_passed']}/4 post-P&R)",
            f"Node2.post_pnr.json (BLAKE3-matched) == decompile(ecpunpack(ecppack(out.config))) ({vs['bitstream_decompile_equiv_passed']}/4 bitstream decompilation)",
        ],
        "workflow": "workflows/noble-rtl-equiv.ncl",
        "sources": s3["sources"],
        "toolchain_live_execution": s3["toolchain_live_execution"],
        "summary": {
            "kernels_total": len(kernels_out),
            "pre_synth_equiv_passed": vs["pre_synth_equiv_passed"],
            "post_synth_ecp5_equiv_passed": vs["post_synth_ecp5_equiv_passed"],
            "post_pnr_equiv_passed": vs["post_pnr_equiv_passed"],
            "bitstream_decompile_equiv_passed": vs["bitstream_decompile_equiv_passed"],
            "post_pnr_chain_verified": vs["post_pnr_chain_verified"],
            "timing_closure_passed": vs["timing_closure_passed"],
            "min_achieved_fmax_mhz": min(v["achieved_fmax_mhz"] for v in kernels_out.values()),
            "target_fmax_mhz": s3["target_fmax_mhz"],
            "mutants_rejected": f"{vs['mutants_rejected_count']}/{vs['mutants_total']}",
            "elapsed_ms": s3["elapsed_ms"],
        },
        "kernels": kernels_out,
        "negative_controls": {
            "pre_synth_1bit_mutant": {
                "kernel": "mutant_noble_fnv1a_hash_u8_1bit",
                "rejected": bool(mv["pre_synth_1bit_mutant"]),
                "error_code": "E_FPGA_PRE_SYNTH_EQUIV_FAILED",
            },
            "post_synth_ecp5_1bit_mutant": {
                "kernel": "mutant_noble_fnv1a_hash_u8_1bit",
                "rejected": bool(mv["post_synth_ecp5_1bit_mutant"]),
                "error_code": "E_FPGA_POST_SYNTH_EQUIV_FAILED",
            },
            "post_pnr_1wire_routing_swap": {
                "kernel": "noble_k1_axi_stream",
                "rejected": bool(mv["post_pnr_1wire_routing_swap"]),
                "error_code": "E_FPGA_POST_PNR_EQUIV_FAILED",
            },
            "post_pnr_1lut_bit_flip": {
                "kernel": "noble_fnv1a_hash_u8",
                "rejected": bool(mv["post_pnr_1lut_bit_flip"]),
                "error_code": "E_FPGA_POST_PNR_EQUIV_FAILED",
            },
            "bitstream_1bit_cram_lut_flip": s3["bitstream_1bit_cram_lut_flip"],
        },
    }
    out_receipt = "tools/noble-rtl/receipts/fpga-pnr-bitstream-equiv-receipt.json"
    with open(out_receipt, "w", encoding="utf-8") as f:
        json.dump(receipt, f, indent=2, sort_keys=True)
        f.write("\n")
    print(f"RECEIPT_WRITTEN path={out_receipt}")

print("NOBLE_RTL_EQUIV_WORKFLOW_PASS")
PY
"$PYTHON" "$PY_SCRIPT"
"%
in

let fail_closed_cmd =
  prologue
  ++ "cat >&2; echo \"NOBLE_RTL_EQUIV_WORKFLOW_DENIED\" >&2; exit 1"
in

(
{
  meta = {
    name = "noble-rtl-equiv",
    description = "Formal Yosys 0.62 sequential equivalence gate from Lean-extracted golden netlists through synthesizable RTL, post-synth_ecp5, post-P&R nextpnr-ecp5 (--write post_pnr.json + routed timing closure), and ecpunpack bitstream-to-Verilog decompilation for all 4 ECP5 kernels, plus 5/5 fail-closed mutant negative controls.",
    created = "2026-12-16T00:00:00Z",
    modified = "2026-12-17T00:00:00Z",
  },
  nodes = [
    shell_node 0 "pre_synth_equiv" 0 0 0,
    shell_node 1 "post_synth_ecp5_equiv" 4 0 1,
    shell_node 2 "post_pnr_nextpnr_equiv" 8 0 2,
    shell_node 3 "bitstream_decompile_equiv" 12 0 3,
    shell_node 4 "mutant_negative_control" 16 0 4,
    merge_node 5 "merge_equiv_verdicts" 20 [
      "pre_synth",
      "post_synth_ecp5",
      "post_pnr_nextpnr",
      "bitstream_decompile",
      "mutant_control",
    ] 1 2,
    shell_node 6 "summarize_verdict" 26 2 2,
    condition_node 7 "gate_equiv_verdict" 30 [ "passed", "denied" ] 3 2,
    shell_node 8 "emit_equiv_pass" 33 4 1,
    shell_node 9 "fail_closed_denied" 37 4 3,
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
    shell 0 180 pre_synth_equiv_cmd,
    shell 1 300 post_synth_ecp5_equiv_cmd,
    shell 2 420 post_pnr_nextpnr_equiv_cmd,
    shell 3 420 bitstream_decompile_equiv_cmd,
    shell 4 180 mutant_negative_control_cmd,
    merge 5 "collect" [
      "pre_synth",
      "post_synth_ecp5",
      "post_pnr_nextpnr",
      "bitstream_decompile",
      "mutant_control",
    ],
    shell 6 60 summarize_verdict_cmd,
    condition 7 [
      { label = "passed", predicate = "contains:RTL_EQUIV_ALL_VERDICTS status=PASS" },
      { label = "denied", predicate = "contains:RTL_EQUIV_DENIED" },
    ],
    shell 8 60 emit_pass_cmd,
    shell 9 60 fail_closed_cmd,
  ],
} | Workflow
)
