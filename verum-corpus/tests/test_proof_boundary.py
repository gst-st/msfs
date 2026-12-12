import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("boundary", ROOT / "scripts/check_proof_boundary.py")
boundary = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boundary)


class BoundaryTests(unittest.TestCase):
    def setUp(self):
        self.audit = json.loads((ROOT / "audit-reports/proof-honesty.json").read_bytes())

    def test_inventory_and_replay_bindings(self):
        records = boundary.check_inventory(self.audit, self.audit)
        self.assertGreaterEqual(boundary.check_packages(ROOT, records), 35)

    def test_swapping_flagged_and_unflagged_keeps_counts_but_fails(self):
        changed = copy.deepcopy(self.audit)
        a, b = [next(x for x in changed["rows"] if x["kind"] == k and x["file"].startswith("proofs/"))
                for k in ("theorem-axiom-only", "theorem-multi-step")]
        a["kind"], b["kind"] = b["kind"], a["kind"]
        with self.assertRaisesRegex(ValueError, "new flagged"):
            boundary.check_inventory(self.audit, changed)

    def test_unbound_level_and_wrong_declaration_fail(self):
        folder = ROOT / "proofs/principal-rebuild"
        cases = json.loads((folder / "replay-report.json").read_bytes())["cases"]
        name = cases[0]["declaration"]
        with self.assertRaisesRegex(ValueError, "missing or duplicate"):
            boundary.check_cases(folder / "principal.vr", name, cases[1:])
        cases[0]["source"]["declaration"] = "another_statement"
        with self.assertRaisesRegex(ValueError, "bad span"):
            boundary.check_cases(folder / "principal.vr", name, cases)
