"""Negative controls for the live binding and session contract comparison."""

import gzip
import json
import runpy
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

review = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-sessions.py"))
check = review["check_contract"]
cores = review["check_cores"]


class SessionEvidence(unittest.TestCase):
    def test_per_check_feedback_rejects_replay_and_query_mutations(self):
        script = Path(__file__).parents[1] / "solver-review-session-feedback.py"
        feedback = runpy.run_path(str(script))
        source = feedback["BASE"] / "observations.json"
        benchmark = json.loads(gzip.decompress(feedback["BENCHMARK"].read_bytes()))
        summarize = feedback["summarize"]
        self.assertEqual(summarize(json.loads(source.read_bytes()), benchmark)["check_count"], 6)
        for verdict in ("sat", "unsat"):
            for field in ("retained", "fresh", "on_true", "on_false", "query_sha256"):
                observations = json.loads(source.read_bytes())
                row = next(r for r in observations["rows"] if r["session_verdict"] == verdict)
                target = row if field == "query_sha256" else row["evidence"]
                target[field] = "changed"
                with self.subTest(verdict=verdict, field=field), self.assertRaises(ValueError):
                    summarize(observations, benchmark)

    def test_missing_fixture_or_prefix_is_not_a_match(self):
        path = review["ROOT"] / "docs/plan/smtlib-session-contract-v1.json"
        manifest = json.loads(path.read_bytes())
        for key in ("fixture", "prefix", "category"):
            data = review["load_snapshot"]("session-contract")
            if key == "fixture":
                data["observations"].pop()
            elif key == "prefix":
                data["observations"][0]["events"].pop()
            else:
                data["observations"][0]["expected"][0] = "unsat"
            with self.subTest(key=key), self.assertRaises(ValueError):
                list(review["contract_rows"](manifest, data))

    def test_changed_response_or_unstable_repeat_fails(self):
        for answers in [([], []), ([], [("success", None, None, None, None)])]:
            with (
                patch.dict(check.__globals__, responses=Mock(side_effect=answers)),
                self.assertRaises(ValueError),
            ):
                check()

    def test_invalid_or_missing_cores_fail(self):
        for labels in [[], ["big"], ["big", "big"], ["a", "foreign"]]:
            invalid = [
                SimpleNamespace(kind="check-sat", status="unsat"),
                SimpleNamespace(kind="unsat-core", values=labels),
            ]
            with (
                self.subTest(labels=labels),
                patch.dict(cores.__globals__, call=lambda *_args, reply=invalid: reply),
                self.assertRaises(ValueError),
            ):
                cores()

    def test_empty_trial_archive_fails(self):
        with (
            patch.dict(cores.__globals__, load_snapshot=lambda _name: {"trials": []}),
            self.assertRaises(ValueError),
        ):
            cores()
