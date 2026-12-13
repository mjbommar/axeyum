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
                                  verdict="sat", reason=None, flat_model_replay="passed", attribution=enabled,
                                  trace=trace if enabled else None, solve_ns=15, replay_ns=2,
                                  decider_verdict="sat" if enabled else None))

    def check(self, rows):
        return audit("a", "f"*64, rows)

    def test_source_words_are_distinct_and_require_a_missing_flat_pair(self):
        def checked(rows):
            return audit("a", "f"*64, rows, source_words=True)

        with self.assertRaises(ValueError):
            checked(self.rows)
        for row in self.rows:
            row.update(source_word_replay=None, source_word_replay_ns=None)
        self.assertEqual(checked(self.rows), "sat-flat-passed")
        with self.assertRaises(ValueError):
            self.check(self.rows)
        for row in self.rows:
            row.update(source_word_replay="passed", source_word_replay_ns=1)
        with self.assertRaises(ValueError):
            checked(self.rows)
        for row in self.rows:
            row.update(flat_model_replay="unavailable", replay_ns=None)
        for outcome in ("passed", "rejected", "unavailable"):
            for row in self.rows:
                row["source_word_replay"] = outcome
            self.assertEqual(checked(self.rows), "sat-source-word-" + outcome)
        for changes in (dict(source_word_replay="passed"), dict(source_word_replay=None),
                        dict(source_word_replay_ns=-1), dict(source_word_replay_ns=True),
                        dict(source_word_replay_ns=None), dict(source_word_replay="anything")):
            corrupt = deepcopy(self.rows)
            corrupt[1].update(changes)
            with self.assertRaises(ValueError):
                checked(corrupt)

    def test_worker_is_independent_of_solver_environment(self):
        from unittest.mock import patch
        module = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-pairs.py"))
        with patch.dict("os.environ", {"AXEYUM_MODEL_PREFERENCE": "zero",
                                       "AXEYUM_UNKNOWN_LEVER": "on", "PATH": "/bin"}, clear=True):
            self.assertEqual(module["worker_environment"](), {"PATH": "/bin"})

    def test_solver_limit_names_are_checked_separately(self):
        for name in ("timeout", "resource-limit", "memory-limit", "node-budget", "encoding-budget"):
            rows = deepcopy(self.rows)
            rows[1]["trace"]["attempts"].insert(0, dict(
                route="early", elapsed_ns=1, outcome="declined", reason="budget", name=name, detail="x"))
            self.assertEqual(self.check(rows), "sat-flat-passed")

    def test_cannot_lose_or_reorder_a_trial(self):
        self.assertEqual(self.check(self.rows), "sat-flat-passed")
        for rows in ([], self.rows[:-1], self.rows[::-1], [self.rows[0]]*4):
            with self.assertRaises(ValueError):
                self.check(rows)

    def test_corruption_fails(self):
        for key, value in (("flat_model_replay", "rejected"), ("decider_verdict", "unsat"),
                           ("sha256", "bad"), ("solve_ns", -1), ("replay_ns", None),
                           ("reward", 1), ("timeout_ms", 1), ("attribution", False)):
            rows = deepcopy(self.rows)
            rows[1][key] = value
            with self.assertRaises(ValueError):
                self.check(rows)
        for key, value in (("partial", True), ("schema_version", 4), ("attempts", []), ("features", False), ("reward", 1)):
            rows = deepcopy(self.rows)
            rows[1]["trace"][key] = value
            with self.assertRaises(ValueError):
                self.check(rows)
        self.rows[1]["trace"]["attempts"][0]["verdict"] = "unsat"
        with self.assertRaises(ValueError):
            self.check(self.rows)

    def test_duplicate_json_keys_fail(self):
        import json
        unique = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-pairs.py"))["unique_fields"]
        with self.assertRaises(ValueError):
            json.loads('{"trace":{"partial":true,"partial":false}}', object_pairs_hook=unique)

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
                     dict(outcome="declined", reason="budget", name="backend", detail="x"),
                     dict(outcome="declined", reason="unsupported", name="fake", detail="x"),
                     dict(outcome="declined", reason="verifier-rejected", name="other", detail="x"),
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


class FeedbackAudit(unittest.TestCase):
    @staticmethod
    def report(*runs):
        summarize = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-feedback.py"))["summarize"]
        return summarize(runs)

    def block(self, path="a", verdict="sat"):
        category = "sat-flat-passed" if verdict == "sat" else "unsat-unchecked"
        decision = dict(outcome="decided", route="qf-bv", verdict=verdict, elapsed_ns=3)
        return dict(path=path, sha256="a"*64, category=category,
                    rows=[dict(verdict=verdict, solve_ns=3, timeout_ms=1,
                               trace=dict(attempts=[decision])) for _ in range(4)])

    def test_source_word_success_is_not_flat_replay_or_a_preference(self):
        source = dict(self.block(), category="sat-source-word-passed")
        repeat = deepcopy(source)
        repeat["rows"][0]["solve_ns"] = 77
        counts = self.report([source], [repeat])["counts"]
        self.assertEqual(counts, {"always_source_word_replayed_sat": 1})
        counts = self.report([repeat], [self.block()])["counts"]
        self.assertEqual(counts, {"evidence_changed": 1})
        rejected = dict(source, category="sat-source-word-rejected")
        self.assertEqual(self.report([source], [rejected])["counts"]["replay_failure"], 1)

    def test_copied_observations_keep_identity(self):
        identity = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-feedback.py"))["observation_id"]
        block = self.block()
        self.assertEqual(identity([block]), identity([dict(block, revision="changed")]))
        changed = deepcopy(block)
        changed["rows"][0]["solve_ns"] = 77
        self.assertNotEqual(identity([block]), identity([changed]))

    def test_unregistered_trust_step_fails_the_evidence_join(self):
        script = Path(__file__).parents[1] / "solver-review-feedback-evidence.py"
        parse = runpy.run_path(str(script))["trust_steps"]
        self.assertEqual(
            parse("[TrustStep { id: BitBlast, certified: false }]", {"BitBlast"}),
            [{"id": "BitBlast", "certified": False}],
        )
        with self.assertRaisesRegex(ValueError, "unregistered trust IDs: FutureReduction"):
            parse("[TrustStep { id: FutureReduction, certified: true }]", {"BitBlast"})

    def test_replay_is_never_a_preference(self):
        base = self.block()
        repeat = deepcopy(base)
        repeat["rows"][0]["solve_ns"] = 77
        result = self.report([base], [repeat])
        self.assertFalse(result["training_approved"])
        self.assertFalse(result["route_credit"])
        self.assertEqual(result["human_preferences"], 0)
        self.assertEqual(result["counts"]["stable_single_route_replay"], 1)

    def test_a_copied_subject_cannot_borrow_independence_from_the_run(self):
        base = self.block()
        other = dict(self.block("other"), sha256="b" * 64)
        independent = deepcopy(other)
        independent["rows"][0]["solve_ns"] = 77
        result = self.report([base, other], [deepcopy(base), independent])
        self.assertEqual(result["counts"]["reused_trial_block"], 1)
        self.assertEqual(result["counts"]["stable_single_route_replay"], 1)
        self.assertEqual(result["exceptions"][0]["paths"], ["a"])

    def test_late_replay_keeps_correctness_but_loses_stable_route_credit(self):
        baseline = self.block()
        repeat = deepcopy(baseline)
        repeat["rows"][0]["solve_ns"] = 1_000_001
        counts = self.report([baseline], [repeat])["counts"]
        self.assertEqual(counts, {"always_replayed_sat": 1, "late_decision": 1})
        repeat["rows"][0]["solve_ns"] = 1_000_000
        counts = self.report([baseline], [repeat])["counts"]
        self.assertEqual(counts, {"always_replayed_sat": 1, "stable_single_route_replay": 1})

    def test_missing_subjects_do_not_count_as_stable_across_runs(self):
        base = self.block()
        other = dict(self.block("other"), sha256="b" * 64)
        result = self.report([base], [other])
        self.assertEqual(result["counts"]["missing_run_observation"], 2)
        self.assertNotIn("stable_single_route_replay", result["counts"])

    def test_duplicate_content_never_counts_twice(self):
        blocks = [self.block(), self.block("b")]
        result = self.report(blocks, blocks)
        self.assertEqual(result["distinct_inputs"], 1)
        self.assertEqual(result["counts"]["always_replayed_sat"], 1)
        self.assertEqual(result["counts"]["duplicate_input"], 1)
        self.assertNotIn("stable_single_route_replay", result["counts"])

    def test_contradictions_and_replay_failures_are_alarms(self):
        result = self.report([self.block()], [self.block(verdict="unsat")])
        self.assertEqual(result["counts"]["contradiction"], 1)
        bad = self.block()
        bad["category"] = "sat-flat-rejected"
        result = self.report([self.block()], [bad])
        self.assertEqual(result["counts"]["replay_failure"], 1)

    def test_earlier_attempt_changes_with_stable_decider(self):
        other = self.block()
        other["rows"][1]["trace"]["attempts"].insert(
            0, dict(outcome="declined", route="early", reason="not-applicable", elapsed_ns=1))
        counts = self.report([self.block()], [other])["counts"]
        self.assertEqual(counts["attempt_sequence_changed"], 1)
        self.assertNotIn("decider_changed", counts)
        self.assertNotIn("stable_single_route_replay", counts)

    def test_verifier_rejection_and_nested_decisions_are_visible(self):
        other = self.block()
        trail = other["rows"][1]["trace"]["attempts"]
        trail.insert(0, dict(outcome="declined", route="early", reason="verifier-rejected"))
        trail.append(dict(trail[-1], route="outer"))
        result = self.report([self.block()], [other])
        self.assertEqual(result["counts"]["verifier_rejection"], 1)
        self.assertEqual(result["counts"]["decider_changed"], 1)
        self.assertEqual(result["counts"]["nested_decisions"], 1)
        self.assertNotIn("stable_single_route_replay", result["counts"])


    def test_endpoint_decision_changes_require_consistency_within_each_run(self):
        decided = self.block()
        unknown = dict(self.block(), category="unknown")
        for row in unknown["rows"]:
            row.update(verdict="unknown", reason={"kind": "Timeout"}, trace={"attempts": []})
        gain = self.report([unknown], [decided])
        self.assertEqual(gain["counts"]["decision_gained"], 1)
        self.assertEqual(gain["exceptions"][0]["verdicts_by_run"], [["unknown"], ["sat"]])
        self.assertEqual(self.report([decided], [unknown])["counts"]["decision_lost"], 1)

        mixed = self.report([unknown, dict(decided, path="duplicate")], [decided])
        self.assertNotIn("decision_gained", mixed["counts"])

        opposite = self.report([unknown], [self.block(verdict="unsat")], [decided])
        self.assertEqual(opposite["counts"]["contradiction"], 1)
        self.assertNotIn("decision_gained", opposite["counts"])
