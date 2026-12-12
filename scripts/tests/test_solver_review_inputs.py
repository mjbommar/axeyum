"""Negative controls for the source census. No external corpora required."""
import json
from pathlib import Path
import runpy
import unittest

summarize = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-inputs.py"))["summarize"]


class Census(unittest.TestCase):
    def setUp(self):
        self.files = {"a": ["FP", "FP-fullspan"], "b": ["corpus/example"]}
        self.rows = [
            dict(path=path, populations=names, revision="r", binary_sha256="1" * 64,
                 jobs=5, timeout_s=12, parse="typed", commands={"check-sat": 1},
                 logics=["FP"], parser_checks=1, sha256="2" * 64)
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
