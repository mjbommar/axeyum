"""Current genuine carrier declarations and ordinary sort/parser predicates."""
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("binding_current", ROOT / "scripts/check-lra-hypothesis-binding.py")
assert SPEC and SPEC.loader
HB = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(HB)

class CurrentCarrierTests(unittest.TestCase):
    def test_genuine_current_creal_declarations_bind_original_query(self):
        fixture = json.loads((ROOT / "scripts/tests/fixtures/lra-current-carrier-excerpt-v1.json").read_text())
        query = ROOT / fixture["instance"]
        self.assertEqual(hashlib.sha256(query.read_bytes()).hexdigest(), fixture["instance_sha256"])
        source = "\n".join(fixture["declarations"])
        carriers, hypotheses, unaccounted = HB.read_module(source)
        self.assertEqual(unaccounted, [])
        self.assertEqual(set(carriers.values()), {"CReal"})
        self.assertEqual([carrier for _, carrier, _ in hypotheses], ["CReal", "CReal"])
        sorts, assertions = HB.read_query(query)
        self.assertEqual(len(assertions), 2)
        phi, hypotheses, allowed, detail = HB.check_instance(source, [0, 1], sorts, assertions)
        self.assertIsNotNone(phi, detail)
        self.assertEqual(len(hypotheses), 2)
        self.assertEqual(HB.verify_binding(phi, hypotheses, allowed, carriers, sorts), [])

    def test_constructed_real_sort_substitution_remains_numeric(self):
        self.assertTrue(HB.sort_compatible("CReal", "Real"))
        self.assertTrue(HB.sort_compatible("CReal", "Int"))
        for declared in [None, "Bool", "Nat", "RealBogus"]:
            self.assertFalse(HB.sort_compatible("CReal", declared))
        self.assertFalse(HB.sort_compatible("Int", "Real"))

    def test_supported_relation_heads_are_explicit(self):
        for carrier in ["CReal", "Int", "Real"]:
            self.assertEqual(HB.rendered_route_carrier(f"{carrier}.lt {carrier}.zero {carrier}.one", "Real"), carrier)
            self.assertEqual(HB.rendered_route_carrier(f"Eq.{{1}} {carrier} {carrier}.zero {carrier}.one", "Real"), carrier)
        self.assertEqual(HB.rendered_route_carrier("Eq.{1} (Unknown Nat) left right", "Real"), "Real")

    def test_route_carrier_vocabulary_rejects_other_types(self):
        for carrier in ["Real", "CReal", "Int"]:
            self.assertTrue(HB.supported_route_carrier("axeyum.reconstruct.lra.x.", carrier))
        for carrier in ["Nat", "Bool", "Unknown", "CReal.extra"]:
            self.assertFalse(HB.supported_route_carrier("axeyum.reconstruct.lra.x.", carrier))
        self.assertFalse(HB.supported_route_carrier("axeyum.reconstruct.dio.x.", "CReal"))
        self.assertFalse(HB.supported_route_carrier("unknown.", "Real"))

    def test_genuine_current_int_declarations_bind_original_query(self):
        fixture = json.loads((ROOT / "scripts/tests/fixtures/lra-current-int-carrier-excerpt-v1.json").read_text())
        query = ROOT / fixture["instance"]
        self.assertEqual(hashlib.sha256(query.read_bytes()).hexdigest(), fixture["instance_sha256"])
        source = "\n".join(fixture["declarations"])
        carriers, hypotheses, unaccounted = HB.read_module(source)
        self.assertEqual(unaccounted, [])
        self.assertEqual(set(carriers.values()), {"Int"})
        self.assertEqual([carrier for _, carrier, _ in hypotheses], ["Int", "Int"])
        sorts, assertions = HB.read_query(query)
        self.assertEqual(len(assertions), 1)
        phi, hypotheses, allowed, detail = HB.check_instance(source, [0], sorts, assertions)
        self.assertIsNotNone(phi, detail)
        self.assertEqual(len(hypotheses), 2)
        self.assertEqual(HB.verify_binding(phi, hypotheses, allowed, carriers, sorts), [])

    def test_genuine_loadplan_binding_fits_connected_search_budget(self):
        fixture = json.loads((ROOT / "scripts/tests/fixtures/lra-current-loadplan-excerpt-v1.json").read_text())
        query = ROOT / fixture["instance"]
        self.assertEqual(hashlib.sha256(query.read_bytes()).hexdigest(), fixture["instance_sha256"])
        source = "\n".join(fixture["declarations"])
        carriers, raw, unaccounted = HB.read_module(source)
        self.assertEqual(unaccounted, [])
        sorts, assertions = HB.read_query(query)
        self.assertEqual(len(assertions), 90)
        hypotheses = [(name, carrier, HB.lean_atom(ty, carrier)) for name, carrier, ty in raw]
        self.assertEqual(len(hypotheses), 14)
        pool, allowed = {}, set()
        for index in fixture["indices"]:
            for atom in assertions[index]:
                if atom not in allowed:
                    pool.setdefault(HB.signature(atom), []).append((atom, index))
                    allowed.add(atom)
        inputs = [(name, atom) for name, _, atom in hypotheses]
        phi, _, detail = HB.bind(inputs, carriers, pool, sorts, budget=10_000)
        self.assertIsNotNone(phi, detail)
        self.assertEqual(HB.verify_binding(phi, hypotheses, allowed, carriers, sorts), [])
        refused, _, detail = HB.bind(inputs, carriers, pool, sorts, budget=1)
        self.assertIsNone(refused)
        self.assertIn("exhausted", detail)
