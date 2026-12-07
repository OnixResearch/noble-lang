#!/usr/bin/env python3
"""Atomic Step 3 cross-A/B invariant & fail-closed negative-control verifier.

Invoked by Lattice DAG node 9 (`workflows/step3-build-admit-kvm.ncl`) and CI's
self-hosted Step 3 gate. Verifies:
  1. Both Candidate A and Blind Cross-Family AI Impl B admission receipts have
     `admitted == True`, `live_replayed == True`, identical frozen 4-layer
     behavioral identity (`spec_id`, `contract_id`, `abi_id`, `dossier_blake3`,
     `dossier_approval_blake3`), and genuinely distinct `image_blake3`,
     `admitted_os_image_digest`, `len`, `range_blake3`, and
     `canonical_ssa_blake3`.
  2. Crossed source/ELF negative controls (both directions) fail closed under
     `--require-live-replay` with exact `E_PCC_SW_BYTES_MISMATCH`.
  3. Crossed receipt substitution negative controls (both directions) fail
     closed via `scripts/test-r5-composed-nvme-kvm.sh --admitted-receipt` with
     `passed == False`, `external_receipt_digest_matched == False`, and
     `release_admitted == False`.
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile

PINNED_SPEC_ID = "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f"
PINNED_CONTRACT_ID = "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a"
PINNED_ABI_ID = "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99"
PINNED_DOSSIER_BLAKE3 = "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6"
PINNED_APPROVAL_BLAKE3 = "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-root", default=os.environ.get("NOBLE_STEP3_OUT_DIR", "artifacts/step3"))
    parser.add_argument("--pcc-bin", default=os.environ.get("NOBLE_PCC_BIN", "target/release/noble-pcc"))
    parser.add_argument("--olean-dir", default=os.environ.get("NOBLE_OLEAN_DIR", ""))
    parser.add_argument("--ssa-a", default="kernels/os/os_nvme_queue_v2.nssa")
    parser.add_argument("--ssa-b", default="kernels/os/os_nvme_queue_v2_ai_b.nssa")
    parser.add_argument("--elf-a", default="")
    parser.add_argument("--elf-b", default="")
    parser.add_argument("--admit-a", default="")
    parser.add_argument("--admit-b", default="")
    parser.add_argument("--skip-crossed-source-replay", action="store_true")
    args = parser.parse_args()

    elf_a = args.elf_a or os.path.join(args.out_root, "candidate-a", "r5-hw-composed.elf")
    elf_b = args.elf_b or os.path.join(args.out_root, "candidate-b", "r5-hw-composed.elf")
    admit_a_path = args.admit_a or os.path.join(args.out_root, "candidate-a", "admission-receipt.json")
    admit_b_path = args.admit_b or os.path.join(args.out_root, "candidate-b", "admission-receipt.json")

    with open(admit_a_path, encoding="utf-8") as fh:
        a = json.load(fh)
    with open(admit_b_path, encoding="utf-8") as fh:
        b = json.load(fh)

    assert a.get("admitted") is True and a.get("live_replayed") is True, "Candidate A not live-admitted"
    assert b.get("admitted") is True and b.get("live_replayed") is True, "Candidate B not live-admitted"

    ea, eb = a["entries"][0], b["entries"][0]
    assert ea["spec_id"] == eb["spec_id"] == PINNED_SPEC_ID
    assert ea["contract_id"] == eb["contract_id"] == PINNED_CONTRACT_ID
    assert ea["abi_id"] == eb["abi_id"] == PINNED_ABI_ID
    assert a["dossier_blake3"] == b["dossier_blake3"] == PINNED_DOSSIER_BLAKE3
    assert a["dossier_approval_blake3"] == b["dossier_approval_blake3"] == PINNED_APPROVAL_BLAKE3

    assert a["image_blake3"] != b["image_blake3"]
    assert a["admitted_os_image_digest"] != b["admitted_os_image_digest"]
    assert ea["len"] != eb["len"]
    assert ea["range_blake3"] != eb["range_blake3"]
    assert ea["canonical_ssa_blake3"] != eb["canonical_ssa_blake3"]

    if not args.skip_crossed_source_replay:
        for label, elf, ssa in [
            ("imgA_with_ssaB", elf_a, args.ssa_b),
            ("imgB_with_ssaA", elf_b, args.ssa_a),
        ]:
            cmd = [
                args.pcc_bin,
                "verify-release-profile",
                "--profile",
                "r5-hw-authorized-nvme-submit",
                "--elf",
                elf,
                "--candidate-nvme-ssa",
                ssa,
                "--require-live-replay",
            ]
            if args.olean_dir:
                cmd.extend(["--olean-dir", args.olean_dir])
            res = subprocess.run(cmd, capture_output=True, text=True)
            assert res.returncode != 0, f"{label} unexpectedly succeeded"
            doc = json.loads((res.stdout or res.stderr).strip())
            assert doc.get("admitted") is False, f"{label} unexpectedly admitted"
            assert doc.get("error_code") == "E_PCC_SW_BYTES_MISMATCH", (
                f"{label} expected E_PCC_SW_BYTES_MISMATCH, got {doc.get('error_code')!r}"
            )
            print(f"CROSSED_SOURCE_ELF_REJECTED {label}: error_code={doc['error_code']}")

    with tempfile.TemporaryDirectory(prefix="noble-step3-cross-rcpt.") as tmp:
        for label, elf, ssa, rec in [
            ("imgA_with_receiptB", elf_a, args.ssa_a, admit_b_path),
            ("imgB_with_receiptA", elf_b, args.ssa_b, admit_a_path),
        ]:
            out_json = os.path.join(tmp, f"{label}.json")
            res = subprocess.run(
                [
                    "bash",
                    "scripts/test-r5-composed-nvme-kvm.sh",
                    "--profile",
                    "r5-hw-authorized-nvme-submit",
                    "--candidate-nvme-ssa",
                    ssa,
                    "--elf",
                    elf,
                    "--admitted-receipt",
                    rec,
                    "--out-json",
                    out_json,
                ],
                capture_output=True,
                text=True,
            )
            assert res.returncode != 0, f"{label} unexpectedly succeeded"
            with open(out_json, encoding="utf-8") as fh:
                doc = json.load(fh)
            assert doc.get("passed") is False
            assert doc.get("external_receipt_digest_matched") is False
            assert doc.get("release_admitted") is False
            print(f"CROSSED_RECEIPT_REJECTED {label}: error={doc.get('admission_receipt_error')}")

    print("STEP3_LATTICE_DAG_CROSS_AB_PASS=1")
    return 0


if __name__ == "__main__":
    sys.exit(main())
