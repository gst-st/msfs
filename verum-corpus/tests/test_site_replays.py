"""Integrity checks for retained evidence. Native replay is still required for certification."""
import hashlib
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1]
SUITES = {
    "principal-rebuild": ("principal-rebuild", "principal.vr"),
    "restricted-idem": ("restricted-idem-sites", "minimal_points.vr"),
    "restricted-idem-descent": ("restricted-idem-descent", "descent.vr"),
    "rebuilt-powerset-descent": ("rebuilt-powerset-descent", "rebuild.vr"),
    "equal-minima-lift": ("equal-minima-lift", "lift.vr"),
    "common-factor-nerve": ("common-factor-nerve", "nerve.vr"),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


class SiteReplayTests(unittest.TestCase):
    def test_sites_and_negative_controls(self):
        en, ru = [(ROOT.parent / f"paper-{lang}/paper.tex").read_bytes() for lang in ("en", "ru")]
        for package, (label, filename) in SUITES.items():
            with self.subTest(package=package):
                folder = ROOT / "proofs" / package
                report = json.loads((folder / "replay-report.json").read_bytes())
                source = (folder / filename).read_bytes()
                self.assertEqual(report["source_sha256"], sha(source))
                self.assertEqual(report["paper_sha256"], sha(en))
                anchor = rf"\label{{prop:{label}}}".encode()
                for text in (en, ru):
                    self.assertEqual(text.count(anchor), 1)
                start = en.rindex(rb"\begin{proposition}", 0, en.index(anchor))
                stop = en.index(rb"\end{proof}", en.index(anchor)) + len(rb"\end{proof}")
                self.assertEqual(report["proposition_and_proof_sha256"], sha(en[start:stop]))

                names = re.findall(r"^public theorem (\w+)\(", source.decode(), re.M)
                self.assertTrue(names)
                self.assertEqual(len(names), len(set(names)))
                self.assertCountEqual(
                    [(c["declaration"], c["universe"]) for c in report["cases"]],
                    [(name, level) for name in names for level in range(3)],
                )
                for case in report["cases"]:
                    level = case["universe"]
                    code = re.sub(rb"\bType\b", f"Type({level})".encode(), source) if level else source
                    record = case["source"]
                    self.assertEqual(record["declaration"], case["declaration"])
                    self.assertEqual(record["sha256"], sha(code))
                    span = record["span"]
                    declaration = code[span["start"]:span["end"]]
                    self.assertEqual(span["sha256"], sha(declaration))
                    self.assertIn(f"theorem {case['declaration']}(".encode(), declaration)
                    self.assertIs(case["independent_typecheck"], True)
                    self.assertIs(case["native"]["accepted"], True)
                    mutation = case["mutation"]
                    self.assertEqual(mutation["diagnostic"]["code"], "ill_typed_source")
                    self.assertNotEqual(mutation["source"]["sha256"], record["sha256"])
                    if package != "restricted-idem":
                        self.assertIs(case["exact_independent_source_terms"], True)
                        kernel = case["standalone_kernel"]
                        self.assertEqual(kernel["outcome"], "accepted")
                        self.assertEqual(kernel["mutation"]["outcome"], "rejected")
                        self.assertNotEqual(kernel["mutation"]["judgment_sha256"], case["judgment_sha256"])
