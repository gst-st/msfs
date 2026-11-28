#!/usr/bin/env python3
"""Replay the three AFN-T source proofs in a supplied native Verum worker."""
import argparse
import json
import re
from tempfile import TemporaryDirectory
from pathlib import Path

from verify_source_membership import PROFILE, ROOT, replay, require, sha
from verify_wave1_proofs import TRACK_B_FILES, verify_correspondence


def worker_term(term):
    """Encode a reference de Bruijn term in the worker's native judgment format."""
    tag, *args = term
    if tag == "Var":
        return {tag: args[0]}
    if tag == "Universe":
        return {tag: {"Concrete": args[0]}}
    if tag == "Refl":
        return {tag: worker_term(args[0])}
    if tag in ("Pi", "App", "Lam"):
        return {tag: [worker_term(arg) for arg in args]}
    fields = {
        "Id": ("ty", "lhs", "rhs"),
        "J": ("motive", "base", "scrutinee"),
        "IdElim": ("motive", "base", "scrutinee"),
    }[tag]
    return {tag: {key: worker_term(value) for key, value in zip(fields, args, strict=True)}}


MUTATIONS = {
    "afnt_alpha_zero_id_refutation": ("exact(naive_pi4(x, hx, id_x))", "exact(x)"),
    "lawvere_diagonal_fixed_point": ("rewrite(h_assoc1);", "rewrite < h_assoc1;"),
    "dual_afnt_route1a_retraction_refutation": (
        "exact(naive_pi4_tilde(e, id_e, in_sse, id_equiv))", "exact(e)"
    ),
}


def checked_source(checker, request):
    report = replay(checker, request)
    source = request["source"].encode("utf-8")
    ident = report["source"]
    require(report["profile"] == request["profile"], "Unexpected source replay profile")
    require(ident["declaration"] == request["declaration"], "Worker checked a different declaration")
    require(ident["sha256"] == sha(source), "Worker checked a different source")
    span = ident["span"]
    begin, end = span["start"], span["end"]
    require(0 <= begin < end <= len(source) and sha(source[begin:end]) == span["sha256"],
            "Wrong declaration span in worker response")
    return report


def run(checker):
    binary_hash = sha(checker.read_bytes())
    manifest_path = ROOT / "proofs/afnt-alpha-id/correspondence.json"
    manifest_bytes = manifest_path.read_bytes()
    correspondence = verify_correspondence(ROOT, strict_paper_sha=True)
    require(manifest_path.read_bytes() == manifest_bytes, "Correspondence manifest changed during verification")
    manifest = json.loads(manifest_bytes)
    builders = dict(TRACK_B_FILES)
    cases = []
    for item in manifest["formalizations"]:
        source_bytes = (ROOT / item["path"]).read_bytes()
        require(sha(source_bytes) == item["sha256"], f"Source changed after review: {item['path']}")
        source = source_bytes.decode("utf-8")
        name = item["declaration"]
        original, changed = MUTATIONS[name]
        require(source.count(original) == 1, f"Expected exactly one mutation site in {name}")
        for level in (0, 1, 2):
            text = re.sub(r"\bType\b", f"Type({level})", source) if level else source
            request = {"profile": PROFILE, "source": text, "declaration": name}
            result = checked_source(checker, request)
            require(result["status"] == "verified", f"{name} at level {level}: {result.get('diagnostic')}")
            require(result["native"]["accepted"], f"No native acceptance for {name} at level {level}")
            expected = builders[item["path"]](level)
            judgment = result["judgment"]
            require(judgment["statement"] == worker_term(expected["claimed_type"]), "Statement mismatch")
            for key in ("term", "claimed_type"):
                require(judgment["certificate"][key] == worker_term(expected[key]), f"Oracle mismatch: {key}")

            altered = text.replace(original, changed)
            negative = checked_source(checker, dict(request, source=altered))
            diagnostic = negative.get("diagnostic") or {}
            typed_rejection = diagnostic.get("code") == "ill_typed_source" and diagnostic.get("stage") == "elaboration"
            require(negative["status"] == "rejected" and typed_rejection and negative["judgment"] is None and negative["native"] is None,
                    f"Expected typed rejection for mutated {name} at level {level}: {negative['status']}")
            cases.append({
                "declaration": name, "universe": level, "source_sha256": result["source"]["sha256"],
                "elaborator": result["elaborator"], "native": result["native"], "exact_independent_oracle": True,
                "mutation": {"original": original, "replacement": changed, "sha256": negative["source"]["sha256"],
                             "status": negative["status"], "diagnostic": diagnostic},
            })

    require(sha(checker.read_bytes()) == binary_hash, "Worker executable changed during replay")
    return {"profile": "msfs-afnt-source-replay/1", "checker_binary_sha256": binary_hash,
            "paper_sha256": manifest["source"]["sha256"], "correspondence": correspondence, "cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    report = run(args.checker.resolve(strict=True))
    # Concurrent readers see either the old report or the complete new report.
    with TemporaryDirectory(dir=args.report.parent) as directory:
        temporary = Path(directory) / "report.json"
        temporary.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        temporary.replace(args.report)
    print(f"{len(report['cases'])} native source/oracle matches and typed mutation rejections.")
