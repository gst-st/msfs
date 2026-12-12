#!/usr/bin/env python3
"""Replay the conditional Verum lemmas for restricted-stage descent, rebuilding and site comparisons."""
import argparse
import copy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_source_afnt import worker_term
from verify_source_membership import ROOT, require, sha
from verify_source_minimal_points import run as replay_lemmas
from verify_wave1_proofs import check, expect_universe, parse_and_compile_vr_text


MUTATIONS = {
    "observed_point_arrow_reflects_label": ("restrict_arrow(point(b), point(c), candidate)", "candidate"),
    "comparison_transports_matching_pair": ("rewrite(agree);", ""),
    "matching_glue_round_trip": ("rewrite(b_restrict_glue);", ""),
    "equal_restrictions_erase_global_distinction": ("rewrite(same_family);", ""),
}


REBUILD_MUTATIONS = {
    "restriction_preserves_inverse_equation": ("rewrite(global_inverse);", ""),
    "gluing_reflects_inverse_equation": ("rewrite(local_inverse);", ""),
    "compared_minima_reflect_completed_class": ("rewrite(first_collision);", ""),
    "kernel_quotient_injects_through_minima": (
        "reflected(representative(a), representative(b), same_first)", "same_first"),
}

LIFT_MUTATIONS = {
    "inverse_hom_composition": ("rewrite(forward_law);", ""),
    "inverse_hom_unit": ("rewrite < forward_unit;", ""),
    "reflect_gauge_by_conjugation": ("preserve_back(send(f), h)", "h"),
    "transported_sieve_closed": ("rewrite(inverse_law);", ""),
    "reflect_cover_on_sieve": ("preserve_cover(direct(s), h)", "h"),
    "reflect_endomorphism_square": ("rewrite(target_square);", ""),
    "retract_transfers_probe_cover": ("rewrite < split;", ""),
}

NERVE_MUTATIONS = {
    "factor_through_observed_class": ("rewrite(inverse_at_x);", ""),
    "common_arrow_identifies_atom_paths": ("rewrite(factor_j);", ""),
    "comparison_transports_entire_face": ("send_arrow(p(i), witness, face(i, h))", "face(i, h)"),
}

PRINCIPAL_MUTATIONS = {
    "principal_restriction_lift": ("rewrite < restriction_law;", ""),
    "principal_encode_natural": ("rewrite(assoc_natural);", ""),
    "principal_decode_encode": ("rewrite(unique_x);", ""),
    "principal_encode_decode_at": ("rewrite < natural_m;", ""),
    "principal_encode_id_at": ("rewrite(id_after_lift);", ""),
    "principal_encode_comp_at": ("rewrite(selected_image);", ""),
    "principal_test_pull_arrow": ("rewrite(recover_m);", ""),
}

SUITES = {
    "descent": ("prop:restricted-idem-descent", "msfs-restricted-idem-descent-replay/1",
                "restricted-idem-descent/descent.vr", MUTATIONS),
    "rebuild": ("prop:rebuilt-powerset-descent", "msfs-rebuilt-powerset-descent-replay/1",
                "rebuilt-powerset-descent/rebuild.vr", REBUILD_MUTATIONS),
    "lift": ("prop:equal-minima-lift", "msfs-equal-minima-lift-replay/1",
             "equal-minima-lift/lift.vr", LIFT_MUTATIONS),
    "nerve": ("prop:common-factor-nerve", "msfs-common-factor-nerve-replay/1",
              "common-factor-nerve/nerve.vr", NERVE_MUTATIONS),
    "principal": ("prop:principal-rebuild", "msfs-principal-rebuild-replay/1",
                  "principal-rebuild/principal.vr", PRINCIPAL_MUTATIONS),
}


def kernel_replay(kernel, judgment):
    payload = json.dumps(judgment, sort_keys=True, separators=(",", ":")).encode()
    process = subprocess.run([str(kernel)], input=payload, capture_output=True, timeout=30)
    verdict = json.loads(process.stdout)
    require(verdict["profile"] == "verum-native/1", "Unexpected native proof profile")
    return process.returncode, verdict, sha(payload)


def verify_judgment(kernel, declaration, level, judgment):
    # The independent parser sets its universe from the argument. Restore its
    # input notation from the exact declaration span returned by Verum.
    if level:
        declaration = declaration.replace(f"Type({level})", "Type")
    reference = parse_and_compile_vr_text(declaration, level)
    statement = reference["claimed_type"]
    expect_universe((), statement)
    check((), reference["term"], statement)
    require(worker_term(statement) == judgment["statement"], "Independent statement mismatch")
    require(worker_term(reference["term"]) == judgment["certificate"]["term"], "Independent proof mismatch")

    status, admitted, _ = kernel_replay(kernel, judgment)
    require(status == 0 and admitted["accepted"] is True and admitted["outcome"] == "accepted"
            and admitted["diagnostic"] is None, "Standalone kernel failed to admit the source judgment")

    # Keep the statement, claimed type and every outer lambda. Substitute the
    # final hypothesis for the body: each lemma needs a genuine derivation.
    negative = copy.deepcopy(judgment)
    body = negative["certificate"]["term"]
    while "Lam" in body:
        body = body["Lam"][1]
    require(body != {"Var": 0}, "Kernel control left the proof unchanged")
    body.clear()
    body["Var"] = 0
    status, rejected, digest = kernel_replay(kernel, negative)
    diagnostic = rejected["diagnostic"] or {}
    require(status == 1 and rejected["accepted"] is False and rejected["outcome"] == "rejected"
            and diagnostic.get("code") == "type_mismatch" and diagnostic.get("stage") == "substitution"
            and admitted["checker"] == rejected["checker"], "Expected native type mismatch for changed body")
    return {"exact_independent_source_terms": True, "standalone_kernel": {
        "checker": admitted["checker"], "outcome": admitted["outcome"],
        "mutation": {"body": {"Var": 0}, "judgment_sha256": digest,
                     "outcome": rejected["outcome"], "diagnostic": diagnostic}}}


def run(checker, kernel, source, paper, suite="descent"):
    label, profile, _, mutations = SUITES[suite]
    kernel_digest = sha(kernel.read_bytes())
    report = replay_lemmas(checker, source, paper, anchor=rf"\label{{{label}}}".encode(),
                           profile=profile, mutations=mutations,
                           check_judgment=lambda text, level, j: verify_judgment(kernel, text, level, j))
    require(sha(kernel.read_bytes()) == kernel_digest, "Standalone kernel changed during replay")
    report["standalone_kernel_binary_sha256"] = kernel_digest
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", required=True, type=Path, help="verum-source-replay executable")
    parser.add_argument("--kernel", required=True, type=Path, help="verum-proof executable")
    parser.add_argument("--suite", choices=SUITES, default="descent")
    parser.add_argument("--source", type=Path, help="Override the selected suite's Verum source")
    parser.add_argument("--paper", type=Path, default=ROOT.parent / "paper-en/paper.tex")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    source = args.source or ROOT / "proofs" / SUITES[args.suite][2]
    result = run(args.checker.resolve(strict=True), args.kernel.resolve(strict=True),
                 source.read_bytes().decode("utf-8"), args.paper.read_bytes(), args.suite)
    if args.report:
        with TemporaryDirectory(dir=args.report.parent) as directory:
            temporary = Path(directory) / "report.json"
            temporary.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
            temporary.replace(args.report)
    count = len(result["cases"])
    print(f"{count} independent source matches and native admissions, "
          f"{count} source mutations and {count} kernel term mutations rejected.")
