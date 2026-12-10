"""Genuine shared declarations and ordinary bounded parser predicates."""
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("binding_shared", ROOT / "scripts/check-lra-hypothesis-binding.py")
assert SPEC and SPEC.loader
HB = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(HB)

class SharedTermTests(unittest.TestCase):
    def test_genuine_current_shared_terms_match_original_query(self):
        fixture = json.loads((ROOT / "scripts/tests/fixtures/lra-current-shared-excerpt-v1.json").read_text())
        query = ROOT / fixture["instance"]
        self.assertEqual(hashlib.sha256(query.read_bytes()).hexdigest(), fixture["instance_sha256"])
        source = "\n".join(fixture["declarations"])
        accepted, detail, nodes = HB.bind_structural(source, query)
        self.assertTrue(accepted, detail)
        self.assertEqual(nodes, fixture["matched_nodes"])

    def test_alias_application_is_left_associative(self):
        self.assertEqual(HB.lean_expr("let _s0 := f a; let _s1 := _s0 b; g _s1 _s0"),
                         ["g", ["f", "a", "b"], ["f", "a"]])
        self.assertEqual(HB.lean_expr("(let _s0 := f a; _s0) b"), ["f", "a", "b"])

    def test_incomplete_recursive_and_unsupported_bindings_decline(self):
        for text in ["let _s0 := _s0; _s0", "let _s0 := _s1; _s0",
                     "let _s0 := a; let _s0 := b; _s0", "let arbitrary := a; arbitrary",
                     "let _s0 := a", "let _s0 := a;", "(f a", "f a)", "_s0", "f; a"]:
            with self.subTest(text=text):
                with self.assertRaises(HB.Unsupported):
                    HB.lean_expr(text)

    def test_expanded_nodes_are_admitted_before_downstream_traversal(self):
        term = "let _s0 := f a; g _s0 _s0"
        self.assertEqual(HB.lean_expr(term, max_nodes=5), ["g", ["f", "a"], ["f", "a"]])
        with self.assertRaises(HB.Unsupported):
            HB.lean_expr(term, max_nodes=4)

    def test_construction_work_refusal_preserves_positive_control(self):
        term = "let _s0 := f a; g _s0 _s0"
        self.assertEqual(HB.lean_expr(term), ["g", ["f", "a"], ["f", "a"]])
        with self.assertRaises(HB.Unsupported):
            HB.lean_expr(term, max_work=2)
        with self.assertRaises(HB.Unsupported):
            HB.lean_expr("a", max_work=0)

    def test_shared_aliases_do_not_widen_closed_logic_grammar(self):
        for operator in ["Or", "Iff"]:
            expr = HB.lean_expr(f"let _s0 := {operator} a b; _s0")
            self.assertIsNone(HB._eq_nodes(expr))

    def test_depth_refusal_is_supported_instead_of_recursion_failure(self):
        self.assertEqual(HB.lean_expr("(" * 20 + "a" + ")" * 20), "a")
        with self.assertRaises(HB.Unsupported):
            HB.lean_expr("(" * 140 + "a" + ")" * 140)

    def test_argument_controls_change_genuine_shared_type_trees(self):
        fixture = json.loads((ROOT / "scripts/tests/fixtures/lra-current-shared-excerpt-v1.json").read_text())
        checked = 0
        for line in fixture["declarations"]:
            match = HB.AXIOM_LINE.match(line)
            if not match or not match.group(1).startswith(HB.ATTESTATION_HYP_PREFIXES):
                continue
            original = match.group(2).strip()
            for kind in ("swap-arguments", "drop-argument"):
                changed = HB.mutate_structural(original, kind)
                self.assertIsNotNone(changed)
                self.assertNotEqual(HB.lean_expr(changed), HB.lean_expr(original))
                checked += 1
        self.assertEqual(checked, 4)
