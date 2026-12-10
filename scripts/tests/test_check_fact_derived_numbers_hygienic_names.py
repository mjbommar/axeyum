"""Focused control for exported hygienic names in footprint accounting."""
import unittest

from scripts.tests.test_check_fact_derived_numbers import DN


class ExportedNames(unittest.TestCase):
    def test_exported_hygienic_name_is_a_kernel_declaration(self) -> None:
        footprint = [
            "wrapped._@.Mathlib.Topology.Defs.Filter.2998874748._hygCtx._hyg.2",
            "Classical.choice",
            "lean4export-3.1.0-stream-faithfulness",
        ]
        self.assertEqual(DN.declaration_count(footprint), 2)


if __name__ == "__main__":
    unittest.main()
