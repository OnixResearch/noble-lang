#!/usr/bin/env python3
"""Data controls for the Vermilion core coverage/provenance gate.

These tests drive the real `scripts/verify-vermilion-core.sh` runner with a
fixture-only Vermilion toolchain, plus the report builder directly, to pin the
P1 failure modes:

* one failed lowering beside one successful module -> not fully verified;
* a module with an empty obligation set -> not fully verified;
* an incomplete/extra module roster -> not fully verified;
* aggregate success never emits a literal `z3_used...=false`: unmeasured
  provenance is explicit `unknown`, and a measured `smt` winner is reported as
  `true` even when every module's obligations were kernel-checked.
"""

import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REPORT_MODULE = os.path.join(REPO_ROOT, "scripts", "lib", "vermilion_core_report.py")
RUNNER = os.path.join(REPO_ROOT, "scripts", "verify-vermilion-core.sh")

sys.path.insert(0, os.path.dirname(REPORT_MODULE))
import vermilion_core_report  # noqa: E402


FAKE_TOOL = r'''#!/usr/bin/env python3
import json, os, sys
from pathlib import Path

tool = Path(sys.argv[0]).name
args = sys.argv[1:]
config = json.loads(Path(os.environ["FAKE_VERMILION_CONFIG"]).read_text())
module = None
out = None
twin = "--twin-check" in args
i = 0
while i < len(args):
    if args[i] == "--module":
        module = args[i + 1]; i += 2; continue
    if args[i] == "--out":
        out = args[i + 1]; i += 2; continue
    if not args[i].startswith("-") and module is None and out is None:
        name = Path(args[i]).name
        if name.endswith(".ir.sexp"):
            module = name[: -len(".ir.sexp")]
        elif name.endswith(".json"):
            module = name[: -len(".json")]
    i += 1

cfg = config.get("modules", {}).get(module, {})

if tool == "rust_verify":
    Path(os.environ["VERUS_VIR_EXPORT"]).write_text("(vir fixture)\n")
    sys.exit(0)

if tool == "vermilion_direct":
    if module is None:
        Path(out).write_text("(function (id 0))\n")
        sys.exit(0)
    mode = cfg.get("lower", "ok")
    if mode == "fail":
        sys.exit(1)
    if mode == "empty":
        Path(out).write_text("(module empty)\n")
    elif "ir_text" in cfg:
        Path(out).write_text(cfg["ir_text"])
    else:
        Path(out).write_text("(function (id 0))\n(function (id 1))\n")
    sys.exit(0)

if tool == "vrml_gen":
    obligations = []
    if cfg.get("lower", "ok") != "empty":
        obligations = [
            {"namespace": "fn_a", "name": "o1", "statement_hash": "h1"},
            {"namespace": "fn_b", "name": "o2", "statement_hash": "h2"},
        ]
        if cfg.get("omit_function"):
            obligations.pop()
        if cfg.get("duplicate_name"):
            obligations[1]["name"] = obligations[0]["name"]
    Path("gen").mkdir(exist_ok=True)
    Path(f"gen/{module}.json").write_text(json.dumps({"obligations": obligations, "refused": cfg.get("refused", [])}))
    sys.exit(0)

if tool == "vrml_sync":
    sys.exit(int(cfg.get("sync") == "fail"))

if tool == "vrml_check":
    if twin:
        sys.exit(cfg.get("audit", "ok") != "ok" and 1 or 0)
    hints = cfg.get("hints", {"h1": "grind", "h2": "omega"})
    if hints is not None:
        Path(".vermilion").mkdir(exist_ok=True)
        Path(".vermilion/rung-hints.json").write_text(json.dumps(hints))
    complete = {"$message_type": "vrml_check_complete"}
    if cfg.get("check", "ok") == "fail":
        print(json.dumps({"level": "error", "message": "postcondition not satisfied",
                          "vermilion": {"obligation": "o1", "namespace": "fn_a"}}))
        print(json.dumps(complete))
        sys.exit(1)
    print(json.dumps(complete))
    sys.exit(0)

sys.exit(2)
'''


class FixtureRepo:
    def __init__(self, modules):
        self.root = tempfile.mkdtemp(prefix="vermilion-gate-fixture-")
        scripts = os.path.join(self.root, "scripts")
        os.makedirs(os.path.join(scripts, "lib"))
        shutil.copy(RUNNER, os.path.join(scripts, "verify-vermilion-core.sh"))
        shutil.copy(REPORT_MODULE, os.path.join(scripts, "lib", "vermilion_core_report.py"))
        for module in modules:
            src = os.path.join(self.root, "crates", "noble-pcc-core", "src")
            os.makedirs(src, exist_ok=True)
            with open(os.path.join(src, f"{module}.rs"), "w", encoding="utf-8") as handle:
                handle.write("pub fn fixture() {}\n")
        self.tool_root = os.path.join(self.root, "fake-vermilion")
        os.makedirs(os.path.join(self.tool_root, "bin"))
        tool_path = os.path.join(self.tool_root, "bin", "vermilion_fixture_tool")
        with open(tool_path, "w", encoding="utf-8") as handle:
            handle.write(FAKE_TOOL)
        os.chmod(tool_path, stat.S_IRWXU)
        for name in ("rust_verify", "vermilion_direct", "vrml_gen", "vrml_check", "vrml_sync"):
            os.symlink(tool_path, os.path.join(self.tool_root, "bin", name))
        self.config_path = os.path.join(self.root, "fake-config.json")

    def configure(self, modules):
        with open(self.config_path, "w", encoding="utf-8") as handle:
            json.dump({"modules": modules}, handle)

    def run(self, module_csv):
        env = dict(os.environ)
        env["FAKE_VERMILION_CONFIG"] = self.config_path
        proc = subprocess.run(
            [
                "bash",
                os.path.join(self.root, "scripts", "verify-vermilion-core.sh"),
                "--allow-unpinned-vermilion",
                "--vermilion-root",
                self.tool_root,
                "--modules",
                module_csv,
            ],
            cwd=self.root,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if proc.returncode != 0:
            raise AssertionError(f"runner failed ({proc.returncode}):\n{proc.stderr}\n{proc.stdout}")
        return json.loads(proc.stdout)

    def cleanup(self):
        shutil.rmtree(self.root, ignore_errors=True)


class VerifyVermilionCoreControls(unittest.TestCase):
    def make_fixture(self, modules):
        fixture = FixtureRepo(modules)
        self.addCleanup(fixture.cleanup)
        return fixture

    def test_failed_lowering_beside_successful_module_is_not_full_verification(self):
        fixture = self.make_fixture(["extent_math", "interval_math"])
        fixture.configure(
            {
                "extent_math": {"lower": "ok"},
                "interval_math": {"lower": "fail"},
            }
        )
        report = fixture.run("extent_math,interval_math")
        self.assertFalse(report["all_target_modules_fully_verified"])
        self.assertEqual(report["status"], "module_coverage_failed")
        by_module = {entry["module"]: entry for entry in report["modules"]}
        self.assertTrue(by_module["extent_math"]["coverage_ok"])
        self.assertFalse(by_module["interval_math"]["coverage_ok"])
        self.assertIn("lowering_failed", by_module["interval_math"]["coverage_failures"])
        self.assertEqual(
            report["lean_verified_obligation_solver_provenance"]["status"],
            "unknown",
        )

    def test_empty_module_is_not_coverage(self):
        fixture = self.make_fixture(["extent_math", "interval_math"])
        fixture.configure(
            {
                "extent_math": {"lower": "ok"},
                "interval_math": {"lower": "empty"},
            }
        )
        report = fixture.run("extent_math,interval_math")
        self.assertFalse(report["all_target_modules_fully_verified"])
        by_module = {entry["module"]: entry for entry in report["modules"]}
        self.assertIn("empty_obligation_coverage", by_module["interval_math"]["coverage_failures"])
        self.assertIn("no_audited_functions", by_module["interval_math"]["coverage_failures"])

    def test_every_lowered_function_needs_distinct_obligations(self):
        for mutation, reason in [("omit_function", "incomplete_function_coverage"),
                                 ("duplicate_name", "kernel_check_incomplete")]:
            with self.subTest(mutation=mutation):
                fixture = self.make_fixture(["extent_math"])
                fixture.configure({"extent_math": {mutation: True}})
                report = fixture.run("extent_math")
                self.assertFalse(report["all_target_modules_fully_verified"])
                self.assertIn(reason, report["modules"][0]["coverage_failures"])

    def test_incomplete_roster_is_not_full_verification(self):
        fixture = self.make_fixture(["extent_math", "interval_math"])
        fixture.configure({"extent_math": {"lower": "ok"}})
        results = os.path.join(fixture.root, "results")
        os.makedirs(results, exist_ok=True)
        # Direct report-builder control: expected two modules, one artefact set.
        meta = {
            "module": "extent_math",
            "mod_dir": os.path.join(results, "extent_math"),
            "lowering_exit": "0",
            "gen_exit": "0",
            "check_exit": "0",
            "audit_exit": "0",
        }
        mod_dir = Path(meta["mod_dir"])
        (mod_dir / "gen").mkdir(parents=True, exist_ok=True)
        (mod_dir / "extent_math.ir.sexp").write_text("(function (id 0))\n")
        (mod_dir / "gen" / "extent_math.json").write_text(
            json.dumps({"obligations": [{"namespace": "fn_a", "name": "o1"}], "refused": []})
        )
        (mod_dir / "check.json").write_text(
            json.dumps({"$message_type": "vrml_check_complete"}) + "\n"
        )
        Path(results, "extent_math.meta.json").write_text(json.dumps(meta))
        whole_ir = os.path.join(fixture.root, "whole.ir.sexp")
        Path(whole_ir).write_text("(function (id 0))\n")
        report = vermilion_core_report.build_report(
            fixture.root,
            results,
            ["extent_math", "interval_math"],
            toolchain={"ready": True, "budgets": {}},
            frontend_exit=0,
            whole_lowering_exit=0,
            whole_ir_path=whole_ir,
        )
        self.assertFalse(report["all_target_modules_fully_verified"])
        self.assertEqual(report["status"], "module_roster_mismatch")
        self.assertEqual(report["module_roster"]["missing"], ["interval_math"])
        self.assertFalse(report["module_roster"]["complete"])

    def test_measured_smt_discharge_is_never_reported_as_zero_solver_use(self):
        fixture = self.make_fixture(["extent_math"])
        fixture.configure({"extent_math": {"lower": "ok", "hints": {"h1": "smt", "h2": "omega"}}})
        report = fixture.run("extent_math")
        self.assertTrue(report["all_target_modules_fully_verified"])
        self.assertIs(report["z3_used_for_lean_verified_obligations"], True)
        provenance = report["lean_verified_obligation_solver_provenance"]
        self.assertEqual(provenance["status"], "measured_smt_discharge")
        self.assertEqual(provenance["smt_rung_winner_obligations"], 1)

    def test_unmeasured_provenance_is_explicit_unknown_not_false(self):
        fixture = self.make_fixture(["extent_math"])
        fixture.configure({"extent_math": {"lower": "ok", "hints": None}})
        report = fixture.run("extent_math")
        self.assertTrue(report["all_target_modules_fully_verified"])
        self.assertIsNone(report["z3_used_for_lean_verified_obligations"])
        self.assertIsNot(report["z3_used_for_lean_verified_obligations"], False)
        provenance = report["lean_verified_obligation_solver_provenance"]
        self.assertEqual(provenance["status"], "unknown")
        self.assertEqual(provenance["modules_unmeasured"], ["extent_math"])

    def test_empty_partial_and_foreign_hints_cannot_exclude_smt(self):
        fixture = self.make_fixture(["extent_math"])
        for hints in [{}, {"h1": "omega"}, {"h1": "omega", "foreign": "grind"}]:
            fixture.configure({"extent_math": {"hints": hints}})
            report = fixture.run("extent_math")
            self.assertEqual(report["lean_verified_obligation_solver_provenance"]["status"], "unknown")
        # A partial hint map that STILL records an `smt` winner must never be hidden.
        fixture.configure({"extent_math": {"hints": {"h1": "smt"}}})
        report = fixture.run("extent_math")
        self.assertIs(report["z3_used_for_lean_verified_obligations"], True)
        self.assertEqual(
            report["lean_verified_obligation_solver_provenance"]["status"],
            "measured_smt_discharge",
        )
        self.assertEqual(
            report["lean_verified_obligation_solver_provenance"]["smt_rung_winner_obligations"],
            1,
        )
        fixture.configure({"extent_math": {}})
        report = fixture.run("extent_math")
        self.assertEqual(report["lean_verified_obligation_solver_provenance"]["status"], "measured_no_smt_discharge")

    def test_failed_twin_sync_invalidates_module_coverage(self):
        fixture = self.make_fixture(["extent_math"])
        fixture.configure({"extent_math": {"sync": "fail"}})
        self.assertFalse(fixture.run("extent_math")["all_target_modules_fully_verified"])

    def test_failed_twin_audit_invalidates_module_coverage(self):
        fixture = self.make_fixture(["extent_math"])
        fixture.configure({"extent_math": {"lower": "ok", "audit": "fail"}})
        report = fixture.run("extent_math")
        self.assertFalse(report["all_target_modules_fully_verified"])
        module = report["modules"][0]
        self.assertFalse(module["coverage_ok"])
        self.assertIn("twin_audit_failed", module["coverage_failures"])
        self.assertIn("no_audited_functions", module["coverage_failures"])

    def test_empty_body_declared_const_allowed_but_uncovered_fn_rejected(self):
        fixture = self.make_fixture(["extent_math"])
        src_path = Path(fixture.root) / "crates" / "noble-pcc-core" / "src" / "extent_math.rs"
        src_path.write_text(
            "pub const LITERAL_C: u64 = 42;\n"
            "pub const SHIFT_C: u32 = 1u32 << 0;\n"
            "pub fn fn_a() {}\n"
            "pub fn fn_b() {}\n"
            "pub fn uncovered_fn() {}\n",
            encoding="utf-8",
        )
        # 1) Empty-body IR for declared `const LITERAL_C` alongside 2 covered fns -> PASS.
        ir_with_const = (
            '(function (id "lib" ("extent_math") "LITERAL_C")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body\n  ))\n'
            '(function (id "lib" ("extent_math") "fn_a")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body (ensures x)))\n'
            '(function (id "lib" ("extent_math") "fn_b")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body (ensures y)))\n'
        )
        fixture.configure({"extent_math": {"ir_text": ir_with_const}})
        report = fixture.run("extent_math")
        self.assertTrue(report["all_target_modules_fully_verified"])
        mod = report["modules"][0]
        self.assertEqual(mod["lowered_functions"], 3)
        self.assertEqual(mod["zero_obligation_consts"], 1)
        self.assertEqual(mod["obligation_bearing_functions"], 2)

        # 2) Empty-body IR for non-const `uncovered_fn` MUST fail closed.
        ir_with_uncovered_fn = (
            '(function (id "lib" ("extent_math") "uncovered_fn")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body\n  ))\n'
            '(function (id "lib" ("extent_math") "fn_a")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body (ensures x)))\n'
            '(function (id "lib" ("extent_math") "fn_b")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body (ensures y)))\n'
        )
        fixture.configure({"extent_math": {"ir_text": ir_with_uncovered_fn}})
        report = fixture.run("extent_math")
        self.assertFalse(report["all_target_modules_fully_verified"])
        self.assertIn("incomplete_function_coverage", report["modules"][0]["coverage_failures"])

        # 3) Non-empty-body IR for `const SHIFT_C` missing obligations MUST fail closed.
        ir_with_nonempty_const = (
            '(function (id "lib" ("extent_math") "SHIFT_C")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body (assert x)))\n'
            '(function (id "lib" ("extent_math") "fn_a")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body (ensures x)))\n'
            '(function (id "lib" ("extent_math") "fn_b")\n'
            '  (typarams)\n  (binders)\n  (requires)\n  (body (ensures y)))\n'
        )
        fixture.configure({"extent_math": {"ir_text": ir_with_nonempty_const}})
        report = fixture.run("extent_math")
        self.assertFalse(report["all_target_modules_fully_verified"])
        self.assertIn("incomplete_function_coverage", report["modules"][0]["coverage_failures"])


if __name__ == "__main__":
    unittest.main()
