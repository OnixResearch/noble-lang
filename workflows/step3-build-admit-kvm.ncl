# Typed Nickel Lattice DAG for Noble Step 3:
# Blind AI-Synthesized Composed NVMe Queue Replacement (`Candidate A` vs `Candidate B`).
#
# Pipeline per candidate:
#   synth-check -> build-pvh-elf -> admit-triple-kernel -> post-admission-kvm -> tamper-control
#
# Ready for Wave 3 execution on a Lattice-capable CI runner (`lattice run workflows/step3-build-admit-kvm.ncl`).
# Zero host-local absolute paths; all inputs/outputs are repo-relative or artifact-root relative.

let NonEmptyString = std.contract.from_predicate (fun value =>
  std.is_string value && std.string.length value > 0
) in

let NonEmptyArray = std.contract.from_predicate (fun value =>
  std.is_array value && std.array.length value > 0
) in

let Blake3Hex = std.contract.from_predicate (fun value =>
  std.is_string value && std.string.length value == 64
) in

let OneOf = fun allowed => std.contract.from_predicate (fun value =>
  std.is_string value && std.array.elem value allowed
) in

let StageKind = OneOf [
  "synth-check",
  "build-pvh-elf",
  "admit-triple-kernel",
  "post-admission-kvm",
  "tamper-control",
] in

let EvidenceClass = OneOf [
  "FastDiagnostic",
  "UntrustedBuildArtifact",
  "TripleKernelAdmission",
  "ObservedRun",
  "NegativeTamperControl",
] in

let CandidateProvenance = OneOf [
  "step2-shipping-baseline",
  "step3-blind-ai-synthesized",
] in

let StageNode = {
  id | NonEmptyString,
  candidate_id | NonEmptyString,
  kind | StageKind,
  depends_on | Array NonEmptyString,
  command | NonEmptyArray | Array NonEmptyString,
  inputs | NonEmptyArray | Array NonEmptyString,
  outputs | NonEmptyArray | Array NonEmptyString,
  evidence_class | EvidenceClass,
  fail_closed | Bool,
  timeout_seconds | Number,
  invariants | NonEmptyArray | Array NonEmptyString,
} in

let DagEdge = {
  from | NonEmptyString,
  to | NonEmptyString,
  artifact | NonEmptyString,
} in

let CandidateLane = {
  id | NonEmptyString,
  label | NonEmptyString,
  provenance | CandidateProvenance,
  nvme_queue_ssa | NonEmptyString,
  expected_child_offset_bytes | Number,
  expected_child_vaddr_hex | NonEmptyString,
  max_child_code_bytes | Number,
  max_child_stack_bytes | Number,
  max_root_peak_stack_bytes | Number,
  stages | NonEmptyArray | Array StageNode,
  edges | NonEmptyArray | Array DagEdge,
} in

let FrozenDossierBinding = {
  dossier_path | NonEmptyString,
  approval_path | NonEmptyString,
  dossier_blake3 | Blake3Hex,
  approval_blake3 | Blake3Hex,
  spec_id | Blake3Hex,
  contract_id | Blake3Hex,
  abi_id | Blake3Hex,
  spec_sem_id | NonEmptyString,
  release_profile | NonEmptyString,
} in

let Step3WorkflowDag = {
  schema_version | OneOf ["noble-lattice-workflow-dag/v1"],
  workflow_id | NonEmptyString,
  milestone | NonEmptyString,
  owner | NonEmptyString,
  artifact_root | NonEmptyString,
  frozen_dossier | FrozenDossierBinding,
  candidates | NonEmptyArray | Array CandidateLane,
  nodes | NonEmptyArray | Array StageNode,
  edges | NonEmptyArray | Array DagEdge,
  dual_candidate_invariants | NonEmptyArray | Array NonEmptyString,
  non_claims | NonEmptyArray | Array NonEmptyString,
} in

let mk_candidate_lane = fun cfg =>
  let cid = cfg.id in
  let ssa = cfg.nvme_queue_ssa in
  let out_dir = "artifacts/step3/" ++ cid in
  let synth_json = out_dir ++ "/synth-check.json" in
  let elf_path = out_dir ++ "/r5-hw-composed.elf" in
  let build_json = out_dir ++ "/build-receipt.json" in
  let admit_json = out_dir ++ "/admission-receipt.json" in
  let kvm_json = out_dir ++ "/kvm-observed-run.json" in
  let tamper_json = out_dir ++ "/tamper-control.json" in

  let id_synth = cid ++ ".synth-check" in
  let id_build = cid ++ ".build-pvh-elf" in
  let id_admit = cid ++ ".admit-triple-kernel" in
  let id_kvm = cid ++ ".post-admission-kvm" in
  let id_tamper = cid ++ ".tamper-control" in

  let lane_stages = [
    {
      id = id_synth,
      candidate_id = cid,
      kind = "synth-check",
      depends_on = [],
      command = [
        "noble-synth-check",
        "--ssa",
        ssa,
        "--json",
        "--cases",
        "10000",
      ],
      inputs = [
        ssa,
        "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json",
      ],
      outputs = [synth_json],
      evidence_class = "FastDiagnostic",
      fail_closed = true,
      timeout_seconds = 10,
      invariants = [
        "zero-embedded-candidate-source-in-noble-synth-check",
        "parse-definite-assignment-and-exact-preconditions",
        "permit-bearing-os-roles-primitive-and-v2-sw-import-id",
        "code-len-le-4096-ending-in-0xc3-and-stack-le-1376",
        "10000-differential-cases-incl-16-wraparound-and-zero-write-footprint-on-reject",
      ],
    },
    {
      id = id_build,
      candidate_id = cid,
      kind = "build-pvh-elf",
      depends_on = [id_synth],
      command = [
        "noble-lower",
        "build-pure-noble-os",
        "--r5-hw-composed",
        "--nvme-queue-ssa",
        ssa,
        "--out",
        elf_path,
      ],
      inputs = [
        ssa,
        "kernels/os/os_step_root_nvme_auth_v2.nssa",
        "kernels/os/os_cap_arena.nssa",
        "kernels/os/os_gpu_compositor_auth.nssa",
        "kernels/os/os_nvme_boot_init.nssa",
        synth_json,
      ],
      outputs = [elf_path, build_json],
      evidence_class = "UntrustedBuildArtifact",
      fail_closed = true,
      timeout_seconds = 60,
      invariants = [
        "child3-placed-at-fixed-offset-10368-vaddr-0x00203880",
        "all-inter-function-gaps-and-trailing-rx-bytes-padded-with-0xcc",
        "child3-last-byte-0xc3-ret-and-len-le-4096",
        "root-peak-stack-le-1536",
        "bridge-audit-zero-nonroot-edges-and-wx-page-tables",
      ],
    },
    {
      id = id_admit,
      candidate_id = cid,
      kind = "admit-triple-kernel",
      depends_on = [id_build],
      command = [
        "noble-pcc",
        "verify-release-profile",
        "--profile",
        "r5-hw-composed-authorized-nvme",
        "--elf",
        elf_path,
        "--nvme-queue-ssa",
        ssa,
        "--require-live-replay",
      ],
      inputs = [
        elf_path,
        ssa,
        "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json",
        "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.approval.json",
      ],
      outputs = [admit_json],
      evidence_class = "TripleKernelAdmission",
      fail_closed = true,
      timeout_seconds = 1800,
      invariants = [
        "verus-audit-static-pvh-boot-image-dynamic-layout",
        "lean-4.35-nanoda-8mib-con-ron-leanchecker-paranoid-fresh",
        "zero-native-axioms-zero-sorry-zero-hand-written-candidate-proof",
        "exact-export-dag-structural-check-and-pinned-dossier-approval",
      ],
    },
    {
      id = id_kvm,
      candidate_id = cid,
      kind = "post-admission-kvm",
      depends_on = [id_admit],
      command = [
        "bash",
        "scripts/test-r5-composed-nvme-kvm.sh",
        "--elf",
        elf_path,
        "--nvme-queue-ssa",
        ssa,
        "--admitted-receipt",
        admit_json,
        "--replay-admission",
        "--out-json",
        kvm_json,
      ],
      inputs = [elf_path, ssa, admit_json],
      outputs = [kvm_json],
      evidence_class = "ObservedRun",
      fail_closed = true,
      timeout_seconds = 120,
      invariants = [
        "readonly-0400-boot-copy-pre-post-blake3-and-sha256-invariance",
        "lba0-contains-payload-a-and-zero-bytes-of-revoked-payload-b",
        "exact-one-sq1-doorbell-and-exact-one-cq1-doorbell-in-qemu-trace",
        "clean-vm-poweroff-and-zero-host-vm-disturbance",
      ],
    },
    {
      id = id_tamper,
      candidate_id = cid,
      kind = "tamper-control",
      depends_on = [id_kvm],
      command = [
        "bash",
        "scripts/test-r5-composed-nvme-kvm.sh",
        "--elf",
        elf_path,
        "--nvme-queue-ssa",
        ssa,
        "--verify-tamper-control",
        "--out-json",
        tamper_json,
      ],
      inputs = [elf_path, ssa, admit_json, kvm_json],
      outputs = [tamper_json],
      evidence_class = "NegativeTamperControl",
      fail_closed = true,
      timeout_seconds = 120,
      invariants = [
        "1-bit-flip-in-linked-root-rejected-fail-closed",
        "1-bit-flip-in-candidate-nvme-child-rejected-fail-closed",
      ],
    },
  ] in

  let lane_edges = [
    { from = id_synth, to = id_build, artifact = synth_json },
    { from = id_build, to = id_admit, artifact = elf_path },
    { from = id_admit, to = id_kvm, artifact = admit_json },
    { from = id_kvm, to = id_tamper, artifact = kvm_json },
  ] in

  {
    id = cid,
    label = cfg.label,
    provenance = cfg.provenance,
    nvme_queue_ssa = ssa,
    expected_child_offset_bytes = 10368,
    expected_child_vaddr_hex = "0x00203880",
    max_child_code_bytes = 4096,
    max_child_stack_bytes = 1376,
    max_root_peak_stack_bytes = 1536,
    stages = lane_stages,
    edges = lane_edges,
  } in

let candidate_a = mk_candidate_lane {
  id = "candidate-a",
  label = "Candidate A (Step 2 shipping os_nvme_queue_v2.nssa baseline)",
  provenance = "step2-shipping-baseline",
  nvme_queue_ssa = "kernels/os/os_nvme_queue_v2.nssa",
} in

let candidate_b = mk_candidate_lane {
  id = "candidate-b",
  label = "Candidate B (Step 3 blind AI-synthesized os_nvme_queue_v2_ai_b.nssa)",
  provenance = "step3-blind-ai-synthesized",
  nvme_queue_ssa = "kernels/os/os_nvme_queue_v2_ai_b.nssa",
} in

let all_candidates = [candidate_a, candidate_b] in

{
  schema_version = "noble-lattice-workflow-dag/v1",
  workflow_id = "noble-step3-build-admit-kvm",
  milestone = "Step-3-Blind-AI-Synthesized-NVMe-Replacement",
  owner = "noble-maintainers",
  artifact_root = "artifacts/step3",
  frozen_dossier = {
    dossier_path = "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json",
    approval_path = "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.approval.json",
    dossier_blake3 = "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6",
    approval_blake3 = "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7",
    spec_id = "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f",
    contract_id = "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a",
    abi_id = "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99",
    spec_sem_id = "noble-composed-auth-nvme-behavioral-sem/v1",
    release_profile = "r5-hw-composed-authorized-nvme",
  },
  candidates = all_candidates,
  nodes = std.array.concat candidate_a.stages candidate_b.stages,
  edges = std.array.concat candidate_a.edges candidate_b.edges,
  dual_candidate_invariants = [
    "candidate-a-and-candidate-b-share-identical-frozen-dossier-spec-contract-abi",
    "candidate-b-canonical-ssa-blake3-differs-from-candidate-a",
    "candidate-b-compiled-bytes-len-and-image-blake3-differ-from-candidate-a",
    "candidate-b-passes-reflective-triple-kernel-admission-with-zero-per-candidate-lean",
    "noble-synth-check-binary-contains-zero-embedded-candidate-a-source-strings",
    "zero-modifications-to-frozen-dossier-or-approval-json",
  ],
  non_claims = [
    "synth-check-fast-diagnostic-is-not-formal-proof-admission",
    "untrusted-build-artifact-is-not-verified-until-admit-triple-kernel-passes",
    "qemu-kvm-observed-run-is-not-hardware-silicon-proof",
  ],
} | Step3WorkflowDag
