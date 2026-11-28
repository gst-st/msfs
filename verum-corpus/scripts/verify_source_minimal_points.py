#!/usr/bin/env python3
"""Replay the reachability lemmas for paper-en/paper.tex, prop:restricted-idem-sites."""
import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from verify_source_afnt import checked_source
from verify_wave1_proofs import expect_universe, check
from verify_source_membership import PROFILE, ROOT, require, sha


MUTATIONS = {
    "minimal_point_representation": ("minimal(point(seed(x)), incoming)", "incoming"),
    "minimal_point_unique_label": ("minimal(point(c), second)", "second"),
    "predecessor_of_minimal_point": (
        "point_minimal(y, compose(y, x, point(b), incoming, in_point))", "incoming"
    ),
    "comparison_preserves_minimality": ("right_arrow(y, left(x), incoming)", "inverse_unit"),
    "covered_points_are_minimal": (
        "reverse_points(a, b, compose(point(a), x, point(b), seed_edge, incoming))",
        "compose(point(a), x, point(b), seed_edge, incoming)",
    ),
}


def kernel_term(node):
    """Decode exactly the dependent-function fragment used by these five proofs."""
    (tag, payload), = node.items()
    if tag == "Var":
        return (tag, payload)
    if tag == "Universe" and set(payload) == {"Concrete"}:
        return (tag, payload["Concrete"])
    if tag in {"Pi", "Lam", "App"}:
        left, right = payload
        return (tag, kernel_term(left), kernel_term(right))
    raise ValueError(f"Unsupported constructor in minimal-point proof: {tag}")


def check_reachability_judgment(declaration, level, judgment):
    statement = kernel_term(judgment["statement"])
    expect_universe((), statement)
    check((), kernel_term(judgment["certificate"]["term"]), statement)
    return {}


def run(checker, source, paper, *, anchor=rb"\label{prop:restricted-idem-sites}",
        profile="msfs-restricted-idem-source-replay/1", mutations=MUTATIONS,
        check_judgment=check_reachability_judgment):
    checker_digest = sha(checker.read_bytes())
    require(paper.count(anchor) == 1, f"Expected exactly one proposition anchor {anchor!r}")
    start = paper.rindex(rb"\begin{proposition}", 0, paper.index(anchor))
    end = paper.index(rb"\end{proof}", paper.index(anchor)) + len(rb"\end{proof}")
    cases = []
    names = re.findall(r"^public theorem (\w+)\(", source, re.MULTILINE)
    require(names == list(mutations), "Unexpected theorem inventory or order")
    for level in (0, 1, 2):
        text = re.sub(r"\bType\b", f"Type({level})", source) if level else source
        for name, (original, replacement) in mutations.items():
            request = {"profile": PROFILE, "source": text, "declaration": name}
            verified = checked_source(checker, request)
            require(verified["status"] == "verified" and verified["native"]["accepted"],
                    f"{name}@{level} failed native admission: {verified.get('diagnostic')}")
            judgment = verified["judgment"]
            require(judgment["statement"] == judgment["certificate"]["claimed_type"],
                    f"Statement/certificate mismatch in {name}@{level}")
            span = verified["source"]["span"]
            declaration = text.encode()[span["start"]:span["end"]].decode()
            evidence = check_judgment(declaration, level, judgment)
            proof = re.split(r"^proof (?:=|by)\s+", declaration, maxsplit=1, flags=re.MULTILINE)[1]
            require(proof.count(original) == text.count(original) == 1,
                    f"Expected one named mutation site in the proof of {name}")
            rejected = checked_source(checker, dict(request, source=text.replace(original, replacement)))
            diagnostic = rejected.get("diagnostic") or {}
            require(rejected["status"] == "rejected" and diagnostic.get("code") == "ill_typed_source"
                    and diagnostic.get("stage") == "elaboration" and rejected["judgment"] is None
                    and rejected["native"] is None, f"Expected typed rejection of {name}@{level}: {diagnostic}")
            cases.append({"declaration": name, "universe": level, "source": verified["source"],
                          "elaborator": verified["elaborator"], "native": verified["native"],
                          "judgment_sha256": sha(json.dumps(judgment, sort_keys=True, separators=(",", ":")).encode()),
                          "independent_typecheck": True, **evidence, "mutation": {"original": original, "replacement": replacement,
                          "source": rejected["source"], "diagnostic": diagnostic}})
    require(sha(checker.read_bytes()) == checker_digest, "Worker changed during replay")
    return {"profile": profile, "checker_binary_sha256": checker_digest,
            "source_sha256": sha(source.encode()), "paper_sha256": sha(paper),
            "proposition_and_proof_sha256": sha(paper[start:end]), "cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--source", type=Path, default=ROOT / "proofs/restricted-idem/minimal_points.vr")
    parser.add_argument("--report", type=Path, help="Write source, judgment digests and mutation diagnostics as JSON")
    args = parser.parse_args()
    report = run(args.checker.resolve(strict=True), args.source.read_bytes().decode("utf-8"),
                 (ROOT.parent / "paper-en/paper.tex").read_bytes())
    if args.report:
        with TemporaryDirectory(dir=args.report.parent) as directory:
            temporary = Path(directory) / "report.json"
            temporary.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
            temporary.replace(args.report)
    print(f"{len(report['cases'])} native admissions and {len(report['cases'])} typed mutation rejections.")
