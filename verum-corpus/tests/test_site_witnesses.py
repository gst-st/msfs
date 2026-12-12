"""Independent finite checks of the five B2-4 witness predicates.

The Verum theorems are conditional on equality tables. Read those tables,
require a unique value for each field, and search all label and object maps
on the five fixed marked posets. This does not enumerate arbitrary sites.
"""
from itertools import combinations, product
from pathlib import Path
import re
import unittest


SOURCE = Path(__file__).resolve().parents[1] / "src/theorems/msfs/wave2_meta_stabilization.vr"
WITNESSES = ("is_toy_idem_valid", "is_idem_not1", "is_idem_not2",
             "is_idem_not3", "is_idem_not4")
FIELDS = {"num_cls1", "num_cls2", "base_size", "rank_bound", "actual_rank"}
FIELDS.update(f"{p}_{i}{j}" for p in ("hom", "wmg") for i, j in product(range(3), repeat=2))
FIELDS.update(f"second_{i}{j}" for i, j in combinations(range(4), 2))
FIELDS.update(f"{p}_{i}" for p in ("cl", "r_meta", "l") for i in range(3))
FIELDS.update(f"u_{i}" for i in range(4))


def unique_body(code, pattern):
    results = re.findall(pattern, code, re.S)
    if len(results) != 1:
        raise ValueError(f"expected exactly one declaration matching {pattern}")
    return results[0]


def read_table(code, name):
    """Accept only a full conjunction of integer equalities and the diagonal helper."""
    def body(fn):
        return unique_body(code, rf"public pure fn {fn}\s*\(m: FiniteSiteModel3\)"
                                 r"\s*-> Bool\s*\{([^{}]*)\}")

    fields = {}
    clauses = body(name).split("&&")
    for clause in clauses:
        terms = body("is_diag_3x3").split("&&") if clause.strip() == "is_diag_3x3(m)" else [clause]
        for term in terms:
            match = re.fullmatch(r"\s*m\.(\w+)\s*==\s*(0|[1-9][0-9]*)\s*", term)
            if not match or match[1] in fields:
                raise ValueError(f"{name} has a duplicate or unsupported constraint {term!r}")
            fields[match[1]] = int(match[2])
    if fields.keys() != FIELDS:
        raise ValueError(f"{name} fields differ by {fields.keys() ^ FIELDS}")
    return fields


def relations(m, first):
    size = m["num_cls1" if first else "num_cls2"]
    pairs = list(product(range(size), repeat=2))
    if first:
        return tuple({(i, j) for i, j in pairs if m[f"{k}_{i}{j}"]} for k in ("hom", "wmg"))
    return tuple({(i, j) for i, j in pairs
                  if i == j or (i < j and m[f"second_{i}{j}"] >= threshold)}
                 for threshold in (1, 2))


def marked_components(marked):
    """Undirected transitive closure, independent of Verum's two-edge bound."""
    paths = marked | {(y, x) for x, y in marked}
    while True:
        extended = paths | {(x, z) for x, y in paths for a, z in paths if a == y}
        if extended == paths:
            return paths
        paths = extended


def right_ore(objects, arrows, marked):
    return all(any((d, x) in marked and (d, y) in arrows for d in objects)
               for x, z in arrows for y, t in marked if z == t)


def label_test(cl, r, arrows, marked, connected):
    return (all(x <= y for x, y in zip(r, cl))
            and all(f[x] <= f[y] for f in (r, cl) for x, y in arrows)
            and all(f[x] == f[y] for f in (r, cl) for x, y in marked)
            and all(r[x] != r[y] or (x, y) in connected
                    for x, y in combinations(range(len(r)), 2)))


def inverse_maps(l, u):
    return (all(u[y] == x for x, y in enumerate(l))
            and all(l[x] == y for y, x in enumerate(u)))


def isomorphism(l, u, first, second):
    return inverse_maps(l, u) and all({(l[x], l[y]) for x, y in a} == b
                                     for a, b in zip(first, second))


class TestSiteWitnesses(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code = re.sub(r"//[^\n]*", "", SOURCE.read_text(encoding="utf-8"))
        cls.tables = [read_table(cls.code, name) for name in WITNESSES]

    def test_schema_and_theorem_hypotheses(self):
        schema = unique_body(self.code, r"public type FiniteSiteModel3 is\s*\{([^{}]*)\};")
        declarations = schema.strip().removesuffix(",").split(",")
        self.assertEqual(len(declarations), 42)
        self.assertCountEqual([field.strip() for field in declarations],
                              [f"{name}: Int" for name in FIELDS])
        for theorem, indices in (
            ("joint_realizable", [0]), ("clauses_independent", range(1, 5)),
        ):
            contracts = unique_body(self.code, rf"public theorem wave2_b2_idem_{theorem}"
                                               r"\s*\([^)]*\)\s*requires\s+([^{}]*?)\bproof\s*\{")
            requires, ensures = contracts.split("ensures")
            premises, results = [], []
            for i in indices:
                variable = f"m{i}" if i else "mv"
                premises.append(f"{WITNESSES[i]}({variable})")
                results.append(f"valid_finite_site_model3({variable})")
                for bit in range(1, 5):
                    sign = "!" if bit == i else ""
                    results.append(f"{sign}sat_idem{bit}({variable})")
            self.assertCountEqual([part.strip() for part in requires.split("&&")], premises)
            self.assertCountEqual([part.strip() for part in ensures.split("&&")], results)

    def test_exact_assignments_and_relations(self):
        for name, m in zip(WITNESSES, self.tables):
            with self.subTest(witness=name):
                self.assertEqual(len(m), 42)
                self.assertIn(m["num_cls1"], range(1, 4))
                self.assertIn(m["num_cls2"], range(1, 5))
                self.assertIn(m["base_size"], range(1, 5))
                self.assertGreaterEqual(min(m["actual_rank"], m["rank_bound"]), 0)
                # Check padding cells too. Every first-stage bit and second-stage
                # code must be legal even if the corresponding object is unused.
                for field, value in m.items():
                    if field.startswith(("hom_", "wmg_")):
                        self.assertIn(value, (0, 1), field)
                    if field.startswith("second_"):
                        self.assertIn(value, (0, 1, 2), field)
                for key, count, bound in (("cl", 3, "base_size"), ("r_meta", 3, "base_size"),
                                          ("l", 3, "num_cls2"), ("u", 4, "num_cls1")):
                    for i in range(count):
                        self.assertIn(m[f"{key}_{i}"], range(m[bound]))
                padded = dict(m, num_cls1=3, num_cls2=4)
                for first, size in ((True, 3), (False, 4)):
                    arrows, marked = relations(padded, first)
                    self.assertLessEqual({(i, i) for i in range(size)}, marked)
                    self.assertLessEqual(marked, arrows)
                    self.assertTrue(all(x <= y for x, y in arrows))
                    for rel in (arrows, marked):
                        self.assertTrue(all((x, z) in rel for x, y in rel
                                            for a, z in rel if a == y))

    def test_each_bit_and_all_map_choices_on_supplied_sites(self):
        label_trials = pair_trials = 0
        for index, m in enumerate(self.tables):
            with self.subTest(witness=WITNESSES[index]):
                x, y = range(m["num_cls1"]), range(m["num_cls2"])
                first, second = relations(m, True), relations(m, False)
                connected = marked_components(first[1])
                cl = tuple(m[f"cl_{i}"] for i in x)
                r = tuple(m[f"r_meta_{i}"] for i in x)
                l = tuple(m[f"l_{i}"] for i in x)
                u = tuple(m[f"u_{i}"] for i in y)
                valid_labels = set()
                for candidate in product(range(m["base_size"]), repeat=len(x)):
                    label_trials += 1
                    if label_test(cl, candidate, *first, connected):
                        valid_labels.add(candidate)
                valid_pairs = set()
                for forward in product(y, repeat=len(x)):
                    for backward in product(x, repeat=len(y)):
                        pair_trials += 1
                        if isomorphism(forward, backward, first, second):
                            valid_pairs.add((forward, backward))
                bits = (m["actual_rank"] <= m["rank_bound"], right_ore(x, *first),
                        r in valid_labels, (l, u) in valid_pairs)
                self.assertEqual(bits, tuple(j != index for j in range(1, 5)))
                self.assertEqual(len(valid_labels), (1, 1, 1, 0, 1)[index])
                self.assertEqual(len(valid_pairs), (2, 2, 1, 2, 0)[index])
        self.assertEqual((label_trials, pair_trials), (21, 1506))

    def test_common_target_does_not_identify_classes(self):
        m = self.tables[3]
        arrows, marked = relations(m, True)
        self.assertEqual({y for x, y in arrows if x != y}, {2})
        self.assertTrue(all((i, 2) in arrows for i in range(3)))
        self.assertEqual({m[f"r_meta_{i}"] for i in range(3)}, {0})
        self.assertNotIn((0, 1), marked_components(marked))

    def test_inverse_object_maps_can_miss_an_arrow(self):
        m = self.tables[4]
        l = tuple(m[f"l_{i}"] for i in range(m["num_cls1"]))
        u = tuple(m[f"u_{i}"] for i in range(m["num_cls2"]))
        self.assertTrue(inverse_maps(l, u))
        first, second = relations(m, True), relations(m, False)
        self.assertEqual(second[0] - first[0], {(0, 1)})
        self.assertFalse(isomorphism(l, u, first, second))

    def test_incomplete_or_contradictory_tables_are_rejected(self):
        start = self.code.index("public pure fn is_toy_idem_valid")
        predicate = self.code[start:]
        for replacement in ("", "&& m.actual_rank == 1 && m.actual_rank == 2",
                            "&& m.actual_rank == 1 || true"):
            altered = self.code[:start] + predicate.replace("&& m.actual_rank == 1", replacement, 1)
            with self.assertRaises(ValueError):
                read_table(altered, WITNESSES[0])


if __name__ == "__main__":
    unittest.main()
