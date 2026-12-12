"""Fail closed on incomplete, inconsistent or misattributed trial blocks."""
from copy import deepcopy
from pathlib import Path
import runpy
import unittest

audit = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-pairs.py"))["audit"]


class TrialBlocks(unittest.TestCase):
    def setUp(self):
        self.rows = []
        for i, enabled in enumerate([False, True, True, False]):
            trace = dict(schema_version=3, partial=False, attempts=[
                dict(outcome="decided", verdict="sat", route="qf-bv", elapsed_ns=3)])
            self.rows.append(dict(path="a", sha256="f"*64, index=i, block=0, timeout_ms=3000,
                                  verdict="sat", flat_model_replay="passed", attribution=enabled,
                                  trace=trace if enabled else None, solve_ns=15, replay_ns=2,
                                  decider_verdict="sat" if enabled else None))

    def check(self, rows):
        return audit("a", "f"*64, rows)

    def test_cannot_lose_or_reorder_a_trial(self):
        self.assertEqual(self.check(self.rows), "sat-flat-passed")
        for rows in ([], self.rows[:-1], self.rows[::-1], [self.rows[0]]*4):
            with self.assertRaises(ValueError):
                self.check(rows)

    def test_corruption_fails(self):
        for key, value in (("flat_model_replay", "rejected"), ("decider_verdict", "unsat"),
                           ("sha256", "bad"), ("solve_ns", -1), ("replay_ns", None),
                           ("timeout_ms", 1), ("attribution", False)):
            rows = deepcopy(self.rows)
            rows[1][key] = value
            with self.assertRaises(ValueError):
                self.check(rows)
        for key, value in (("partial", True), ("schema_version", 4), ("attempts", [])):
            rows = deepcopy(self.rows)
            rows[1]["trace"][key] = value
            with self.assertRaises(ValueError):
                self.check(rows)
        self.rows[1]["trace"]["attempts"][0]["verdict"] = "unsat"
        with self.assertRaises(ValueError):
            self.check(self.rows)

    def test_missing_replay_and_rejection_are_different(self):
        for status in ("rejected", "error", "unavailable"):
            for row in self.rows:
                row["flat_model_replay"] = status
                row["reason"] = "bad model" if status == "error" else None
                row["replay_ns"] = None if status == "unavailable" else 2
            self.assertEqual(self.check(self.rows), "sat-flat-" + status)

    def test_residual_decision_on_unknown_fails_even_when_summary_is_empty(self):
        for row in self.rows:
            row.update(verdict="unknown", decider_verdict=None, reason=dict(kind="Timeout", detail="deadline"),
                       flat_model_replay="unavailable", replay_ns=None)
        with self.assertRaises(ValueError):
            self.check(self.rows)
        for row in self.rows[1:3]:
            row["trace"]["attempts"] = [dict(outcome="probe", route="qf-bv", elapsed_ns=3, detail="bv")]
        self.assertEqual(self.check(self.rows), "unknown")

    def test_earlier_conflict_cannot_hide_behind_the_last_decision(self):
        attempts = self.rows[1]["trace"]["attempts"]
        attempts.insert(0, dict(attempts[0]))
        self.assertEqual(self.check(self.rows), "sat-flat-passed")
        attempts[0]["verdict"] = "unsat"
        with self.assertRaises(ValueError):
            self.check(self.rows)

    def test_typed_attempts_and_reasons(self):
        for step in [dict(outcome="declined", reason="budget"),
                     dict(outcome="probe", verdict="sat", detail="x"),
                     dict(outcome="declined", reason="incomplete", kind="fake", detail="x")]:
            rows = deepcopy(self.rows)
            rows[1]["trace"]["attempts"].insert(0, dict(step, route="probe", elapsed_ns=0))
            with self.assertRaises(ValueError):
                self.check(rows)
        for row in self.rows:
            row.update(verdict="unknown", decider_verdict=None, flat_model_replay="unavailable",
                       replay_ns=None, reason={"kind": "Other", "detail": "no route"})
        for row in self.rows[1:3]:
            row["trace"]["attempts"] = [dict(route="qf-bv", elapsed_ns=0,
                outcome="declined", reason="not-applicable")]
        self.assertEqual(self.check(self.rows), "unknown")
        for reason in (None, {}, {"kind": "Timeout", "detail": ""}, {"kind": "fake", "detail": "x"}):
            self.rows[0]["reason"] = reason
            with self.assertRaises(ValueError):
                self.check(self.rows)
