"""Negative controls for the source census. No external corpora required."""
import json
from pathlib import Path
import runpy
import unittest

summarize = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-inputs.py"))["summarize"]


compare = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-compare-inputs.py"))["compare"]


matrix = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-matrix.py"))["matrix"]


class Census(unittest.TestCase):
    def setUp(self):
        self.files = {"a": ["FP", "FP-fullspan"], "b": ["corpus/example"]}
        self.rows = [
            dict(path=path, populations=names, revision="r", binary_sha256="1" * 64,
                 jobs=5, timeout_s=12, parse="typed", commands={"check-sat": 1},
                 logics=["FP"], parser_checks=1, parser_logic="FP", declared_status=None, bytes=42, wall_ns=1, sha256="2" * 64)
            for path, names in self.files.items()
        ]

    def aggregate(self, rows):
        return summarize(self.files, map(json.dumps, rows))

    def test_overlapping_paths_and_hashes(self):
        result = self.aggregate(self.rows)
        self.assertEqual(result["counts"], {"typed": 2})
        self.assertEqual(result["duplicates"], {"2" * 64: ["a", "b"]})
        self.assertEqual(len(result["populations"]), 3)
        self.assertEqual(result["commands_by_declarations"]['["FP"]']["check-sat"], 2)

    def test_incomplete_duplicate_mixed_or_corrupt(self):
        a, b = self.rows
        for rows in ([a], [a, a], [a, dict(b, revision="other")], [a, dict(b, jobs=1)],
                     [a, dict(b, populations=[])], [a, dict(b, parser_checks=0)],
                     [a, dict(b, sha256="abc")], [a, dict(b, parse="invented")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.aggregate(rows)

    def test_matrix_counts_and_rejections(self):
        members = {"command": {"assert"}, "Sort": {"Bool"}, "Op": {"Eq"}, "TermNode": {"Symbol"}}
        cell = ["assert", "Bool", "Eq", 1]
        rows = [dict(r, commands={"assert": 1}, parser_checks=0, coverage=True,
                     typed_coverage=[cell]) for r in self.rows]
        self.assertTrue(self.aggregate(rows)["coverage"])
        self.assertEqual(list(matrix(map(json.dumps, rows), members)),
                         [("FP", "assert", "Bool", "Eq", 2, 1, 2)])
        for cells in ([], [cell, cell], [cell[:3] + [0]], [["pop", *cell[1:]]],
                      [["assert", "Bool", "absent", 1]]):
            with self.subTest(cells=cells), self.assertRaises(ValueError):
                list(matrix([json.dumps(dict(rows[0], typed_coverage=cells))], members))
        with self.assertRaises(ValueError):
            self.aggregate([rows[0], self.rows[1]])

    def test_cross_run_join(self):
        a, b = self.rows
        def paired(first, second):
            return compare(self.files, [map(json.dumps, [first, b]), map(json.dumps, [second, b])])
        slow = dict(a, parse="timeout", reader_retry=dict(a, parse="reader_only"))
        self.assertEqual(paired(slow, a)["unresolved"], [])
        self.assertEqual(paired(a, slow)["unresolved"], ["a"])
        self.assertEqual(paired(slow, slow)["unresolved"], ["a"])
        self.assertEqual(paired(a, dict(a, parse="unsupported"))["unresolved"], ["a"])
        for change in (dict(sha256="a" * 64), dict(bytes=11), dict(logics=["UF"]),
                       dict(parser_logic="UF"), dict(declared_status="sat")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                paired(a, dict(a, **change))

    def test_retry_never_replaces_failure(self):
        a, b = self.rows
        retry = dict(b, parse="reader_only")
        failed = dict(b, parse="timeout", reader_retry=retry)
        self.assertEqual(self.aggregate([a, failed])["worker_failures"], ["b"])
        retry["path"] = "a"
        with self.assertRaises(ValueError):
            self.aggregate([a, failed])


if __name__ == "__main__":
    unittest.main()
