#!/usr/bin/env python3
"""Data controls for the reviewed Verus property pins.

The aggregate Verus gate (`verify-verus.sh`) can stay green when a reviewed
postcondition is weakened: the function still verifies, the count still
passes.  These tests pin the independent reviewed-property checker and also
run the real script end to end against a fixture crate plus a fake Verus that
reports `success=true, verified=455, errors=0`, proving the aggregate cannot
mask contract drift, a missing pin, or a stale roster.
"""

import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HELPER = os.path.join(REPO_ROOT, "scripts", "verus-reviewed-properties.py")
VERIFY = os.path.join(REPO_ROOT, "scripts", "verify-verus.sh")

LIB_RS = "pub mod core;\n"
CORE_RS = """\
pub fn checked(x: u64) -> u64
    requires
        x <= 100,
    ensures
        result <= 100,
{
    x
}
"""

FAKE_VERUS = r'''#!/usr/bin/env python3
import json
FUNCTION = "lib::core::checked"
print(json.dumps({
    "verification-results": {
        "is-verifying-entire-crate": True,
        "success": True,
        "verified": 455,
        "errors": 0,
        "encountered-error": False,
        "encountered-vir-error": False,
    },
    "func-details": {FUNCTION: {"failed_proof_notes": [], "obligation_proof_notes": []}},
}))
'''


class Fixture:
    def __init__(self):
        self.root = tempfile.mkdtemp(prefix="verus-pins-fixture-")
        self.scripts = os.path.join(self.root, "scripts")
        os.makedirs(self.scripts)
        shutil.copy(HELPER, os.path.join(self.scripts, "verus-reviewed-properties.py"))
        with open(VERIFY, encoding="utf-8") as handle:
            verify_text = handle.read()
        verify_text = re.sub(
            r"REQUIRED_FUNCS=\(\n.*?\n\)",
            'REQUIRED_FUNCS=(\n    "lib::core::checked"\n)',
            verify_text,
            flags=re.S,
        )
        with open(os.path.join(self.scripts, "verify-verus.sh"), "w", encoding="utf-8") as handle:
            handle.write(verify_text)
        os.chmod(os.path.join(self.scripts, "verify-verus.sh"), stat.S_IRWXU)
        src = os.path.join(self.root, "crates", "noble-pcc-core", "src")
        os.makedirs(src)
        with open(os.path.join(src, "lib.rs"), "w", encoding="utf-8") as handle:
            handle.write(LIB_RS)
        with open(os.path.join(src, "core.rs"), "w", encoding="utf-8") as handle:
            handle.write(CORE_RS)
        self.core_rs = os.path.join(src, "core.rs")
        self.fake_verus = os.path.join(self.root, "fake-verus")
        with open(self.fake_verus, "w", encoding="utf-8") as handle:
            handle.write(FAKE_VERUS)
        os.chmod(self.fake_verus, stat.S_IRWXU)
        self.pins = os.path.join(self.scripts, "verus-reviewed-properties.json")
        self.print_pins()

    def print_pins(self):
        proc = subprocess.run(
            [
                sys.executable,
                os.path.join(self.scripts, "verus-reviewed-properties.py"),
                "print-pins",
                "--repo-root",
                self.root,
                "--require",
                "lib::core::checked",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        with open(self.pins, "w", encoding="utf-8") as handle:
            handle.write(proc.stdout)

    def check(self, extra_requires=("lib::core::checked",), pins=None):
        args = [
            sys.executable,
            os.path.join(self.scripts, "verus-reviewed-properties.py"),
            "check",
            "--repo-root",
            self.root,
            "--pins",
            pins or self.pins,
        ]
        for name in extra_requires:
            args += ["--require", name]
        return subprocess.run(args, capture_output=True, text=True)

    def run_gate(self):
        env = dict(os.environ)
        env["VERUS_BIN"] = self.fake_verus
        return subprocess.run(
            ["bash", os.path.join(self.scripts, "verify-verus.sh"), "--allow-unpinned-verus"],
            cwd=self.root,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )

    def cleanup(self):
        shutil.rmtree(self.root, ignore_errors=True)


class ReviewedPropertyControls(unittest.TestCase):
    def make_fixture(self):
        fixture = Fixture()
        self.addCleanup(fixture.cleanup)
        return fixture

    def test_matching_properties_pass(self):
        fixture = self.make_fixture()
        proc = fixture.check()
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(json.loads(proc.stdout)["status"], "match")
        gate = fixture.run_gate()
        self.assertEqual(gate.returncode, 0, gate.stdout + gate.stderr)

    def test_weakened_postcondition_fails_even_when_aggregate_passes(self):
        fixture = self.make_fixture()
        weakened = CORE_RS.replace("result <= 100", "result <= 1000")
        self.assertNotEqual(weakened, CORE_RS)
        with open(fixture.core_rs, "w", encoding="utf-8") as handle:
            handle.write(weakened)
        proc = fixture.check()
        self.assertEqual(proc.returncode, 12, proc.stdout + proc.stderr)
        report = json.loads(proc.stdout)
        self.assertEqual(report["status"], "drift")
        drifted = report["errors"][0]["drifted"][0]
        self.assertEqual(drifted["function"], "lib::core::checked")
        self.assertIn("ensures", [change["field"] for change in drifted["changes"]])
        # The real gate still runs the fake Verus to success; the independent
        # pin check must reject the drift anyway.
        gate = fixture.run_gate()
        self.assertNotEqual(gate.returncode, 0, gate.stdout + gate.stderr)
        self.assertIn("E_VERUS_REVIEWED_PROPERTY_DRIFT", gate.stderr)

    def test_strengthened_precondition_also_requires_review(self):
        fixture = self.make_fixture()
        strengthened = CORE_RS.replace("x <= 100,", "x <= 50,")
        with open(fixture.core_rs, "w", encoding="utf-8") as handle:
            handle.write(strengthened)
        proc = fixture.check()
        self.assertEqual(proc.returncode, 12, proc.stdout + proc.stderr)

    def test_incomplete_reviewed_roster_fails(self):
        fixture = self.make_fixture()
        # Drop the pin while keeping the required obligation.
        with open(fixture.pins, encoding="utf-8") as handle:
            pins = json.load(handle)
        pins["functions"] = {}
        with open(fixture.pins, "w", encoding="utf-8") as handle:
            handle.write(json.dumps(pins))
        proc = fixture.check()
        self.assertEqual(proc.returncode, 10, proc.stdout + proc.stderr)
        gate = fixture.run_gate()
        self.assertNotEqual(gate.returncode, 0, gate.stdout + gate.stderr)
        self.assertIn("E_VERUS_REVIEWED_ROSTER_INCOMPLETE", gate.stderr)

    def test_unexpected_pin_fails_closed(self):
        fixture = self.make_fixture()
        with open(fixture.pins, encoding="utf-8") as handle:
            pins = json.load(handle)
        pins["functions"]["lib::core::ghost"] = pins["functions"]["lib::core::checked"]
        with open(fixture.pins, "w", encoding="utf-8") as handle:
            handle.write(json.dumps(pins))
        proc = fixture.check()
        self.assertEqual(proc.returncode, 11, proc.stdout + proc.stderr)

    def test_missing_source_function_is_unextractable(self):
        fixture = self.make_fixture()
        with open(fixture.core_rs, "w", encoding="utf-8") as handle:
            handle.write("pub fn other() -> u64 { 0 }\n")
        proc = fixture.check()
        self.assertEqual(proc.returncode, 13, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
