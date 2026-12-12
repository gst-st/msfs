"""Check declaration identities and evidence, separately from CLI summary counts.

Retained records are integrity evidence. Only fresh source/kernel replay checks
proof terms. A heuristic label never authorizes or invalidates a theorem.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def require(value, reason):
    if not value:
        raise ValueError(reason)


def rows(data):
    indexed = {(r["file"], r["name"]): r["kind"] for r in data["rows"]}
    require(len(indexed) == len(data["rows"]), "duplicate declaration in audit")
    counts = Counter(k.replace("-", "_") for k in indexed.values())
    totals = data["totals"]
    require(all(totals.get(k) == v for k, v in counts.items()) and
            all(counts[k] == v for k, v in totals.items()), "row/counter mismatch")
    return indexed


def check_inventory(snapshot, live):
    old, new = rows(snapshot), rows(live)
    require(new.keys() == old.keys(), f"declaration drift: {new.keys() ^ old.keys()}")
    for key, kind in new.items():
        if kind in {"axiom-placeholder", "theorem-axiom-only"}:
            require(old[key] == kind, f"new flagged declaration: {key}")
    return new


def check_cases(path, name, cases):
    data = path.read_bytes()
    matches = [c for c in cases if c["declaration"] == name]
    require(sorted(c["universe"] for c in matches) == [0, 1, 2], f"missing or duplicate level: {name}")
    for case in matches:
        level = case["universe"]
        text = re.sub(rb"\bType\b", f"Type({level})".encode(), data) if level else data
        digest = hashlib.sha256(text).hexdigest()
        source = case.get("source")
        if source is not None:
            span = source["span"]
            start, end = span["start"], span["end"]
            require(0 <= start < end <= len(text), f"bad declaration span: {name}")
            fragment = text[start:end]
            require(source["declaration"] == name and
                    re.search(rb"\btheorem\s+" + re.escape(name.encode()) + rb"\s*\(", fragment) and
                    hashlib.sha256(fragment).hexdigest() == span["sha256"], f"bad span: {name}")
        recorded = source["sha256"] if source is not None else case["source_sha256"]
        require(recorded == digest, f"stale source: {name} at {level}")
        native = case["native"]
        require(native["accepted"] is True and native["diagnostic"] is None and
                (case.get("independent_typecheck") is True or case.get("exact_independent_oracle") is True),
                f"missing acceptance: {name} at {level}")


def check_packages(root, inventory):
    seen = set()
    for path in sorted((root / "proofs").rglob("*.vr")):
        report = json.loads((path.parent / "replay-report.json").read_bytes())
        cases = report.get("cases", report.get("source_elaborations"))
        for name in re.findall(r"^public theorem (\w+)\(", path.read_text(), re.M):
            key = (str(path.relative_to(root)), name)
            require(key not in seen and inventory.get(key) in {"theorem-multi-step", "theorem-axiom-only"},
                    f"missing, repeated or non-theorem: {key}")
            check_cases(path, name, cases)
            seen.add(key)
    expected = {key for key in inventory if key[0].startswith("proofs/")}
    require(seen == expected, f"unaccounted proof declarations: {seen ^ expected}")
    return len(seen)


if __name__ == "__main__":
    snapshot = json.loads((ROOT / "audit-reports/proof-honesty.json").read_bytes())
    indexed = check_inventory(snapshot, json.loads(Path(sys.argv[1]).read_bytes()))
    count = check_packages(ROOT, indexed)
    print(f"Checked audit identities and retained records for {count} proofs at three levels.")
