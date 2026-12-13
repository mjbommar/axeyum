"""Reject stale checks even if another evidence path succeeded."""
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

driver = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-evidence.py"))
acceptable = driver["acceptable"]


class EvidenceControls(unittest.TestCase):
    def test_probe_retains_stage_times_and_distinguishes_timeout_sources(self):
        import subprocess

        probe = driver["probe"]
        fields = ["unknown", "unscanned", "12", "0", "3", "retained", "fresh",
                  "changed", "[]", "8", "2", "lra-dpll-farkas-enumeration", "timeout",
                  "wall-clock timeout"]

        def check(fields):
            stdout = ("\t".join(fields) + "\n").encode()
            with patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, stdout)):
                return probe("worker", "report", b"", skip_fragment_scan=True)

        report = check(fields)
        self.assertEqual((report["produce_ns"], report["fresh_ns"], report["changed_ns"]), (12, 8, 2))
        self.assertEqual((report["status"], report["unknown_kind"]), ("returned", "timeout"))
        self.assertEqual(report["producer"], "lra-dpll-farkas-enumeration")
        self.assertEqual(report["unknown_detail"], "wall-clock timeout")
        decided = check(["unsat-uncertified", *fields[1:-2], "", ""])
        self.assertIsNone(decided["unknown_kind"])
        self.assertIsNone(decided["unknown_detail"])
        for index, bad in ((0, "unsat-uncertified"), (9, "-1"), (11, ""), (12, "invalid")):
            broken = fields.copy()
            broken[index] = bad
            with self.subTest(index=index), self.assertRaises(ValueError):
                check(broken)
        with patch("subprocess.run", side_effect=subprocess.TimeoutExpired("worker", 90)):
            worker = probe("worker", "report", b"")
        self.assertEqual(worker["status"], "timeout")
        self.assertNotIn("unknown_kind", worker)

    def test_feedback_keeps_export_elapsed_separate_from_report_costs(self):
        observation = runpy.run_path(
            str(Path(__file__).parents[1] / "solver-review-feedback-evidence.py")
        )["evidence_observation"]
        report = dict(elapsed_ns=100, produce_ns=50, scan_ns=0, retained_ns=10,
                      fresh_ns=20, changed_ns=5, producer="auto-solve", unknown_kind=None)
        row = dict(path="query", report=report, proof=dict(elapsed_ns=200))
        timings = observation(row)["timing_ns"]
        self.assertEqual(timings["unattributed_worker_ns"], 15)
        self.assertEqual(timings["proof_export_worker_ns"], 200)
        legacy = {k: v for k, v in report.items() if k not in {"fresh_ns", "changed_ns"}}
        self.assertIsNone(observation(row | {"report": legacy})["timing_ns"]["unattributed_worker_ns"])
        with self.assertRaisesRegex(ValueError, "stages exceed worker"):
            observation(row | {"report": report | {"fresh_ns": 40}})

    def test_each_result_matters(self):
        report = dict(status="returned", kind="unsat-drat", retained="Ok(Verified)",
                      fresh="Ok(Verified)", changed="Ok(Failed)")
        proof = dict(status="returned", availability="present", plain="true",
                     arithmetic="false", damaged="false")
        self.assertTrue(acceptable(report, proof))
        for change in (dict(status="timeout"), dict(status="error"), dict(kind="sat-model"),
                       dict(fresh="Ok(Failed)"), dict(retained="Ok(Failed)"),
                       dict(changed="Ok(Verified)"), dict(changed="Err(parse)")):
            self.assertFalse(acceptable(report | change, proof))
        for change in (dict(status="timeout"), dict(status="error"), dict(damaged="true"),
                       dict(plain="false")):
            self.assertFalse(acceptable(report, proof | change))

    def test_absence_requires_explicit_no_check(self):
        for kind, reason in (("unknown", "Undecided"), ("unsat-uncertified", "UncertifiedUnsat")):
            missing = f"Ok(NothingToCheck({reason}))"
            report = dict(status="returned", kind=kind, retained=missing, fresh=missing, changed=missing)
            self.assertTrue(acceptable(report, dict(status="absent")))
            for field in ("retained", "fresh", "changed"):
                self.assertFalse(acceptable(report | {field: "Ok(Verified)"}, dict(status="absent")))

    def test_source_absence_has_a_different_subject(self):
        gap = "Ok(NothingToCheck(UnfaithfulSubject))"
        report = dict(status="returned", kind="unsat-uncertified", fragment="source",
                      retained=gap, fresh=gap, changed="Ok(NothingToCheck(UncertifiedUnsat))")
        self.assertTrue(acceptable(report, dict(status="absent")))
        self.assertFalse(acceptable(report | dict(fragment="QfBv"), dict(status="absent")))
        self.assertFalse(acceptable(report | dict(changed=gap), dict(status="absent")))

class SweepControls(unittest.TestCase):
    def test_report_formats_remain_valid_without_accepting_mixed_telemetry(self):
        import gzip
        import json
        from tempfile import TemporaryDirectory

        read = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-evidence-summary.py"))["read"]
        root = Path("bench-results/solver-review-c/joint/small-array-source-replay")
        archive = root / "lra-evidence-deadline-release-pairs.jsonl.gz"
        reports = []
        for name in ("quant-portable-release-unsat.jsonl.gz", "evidence-attribution-release-unsat.jsonl.gz"):
            with gzip.open(root / name, "rt") as f:
                reports.append([json.loads(next(f)), json.loads(next(f))])
        legacy, instrumented = reports
        expected = {row["path"]: row["sha256"] for row in legacy}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "reports.jsonl"

            def check(rows):
                path.write_text("".join(json.dumps(row) + "\n" for row in rows))
                return read(path, expected, False, archive)

            self.assertEqual(list(check(legacy)), list(expected))
            self.assertEqual(list(check(instrumented)), list(expected))
            first, second = instrumented
            for report in (
                legacy[1]["report"],
                second["report"] | {"unknown_kind": "timeout"},
                second["report"] | {"fresh_ns": -1},
                {k: v for k, v in second["report"].items() if k != "producer"},
            ):
                with self.assertRaises(ValueError):
                    check([first, second | {"report": report}])

    def test_incomplete_or_stale_direct_sweep(self):
        import json
        from tempfile import TemporaryDirectory

        summary = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-evidence-summary.py"))
        read = summary["read"]
        rows = [json.loads(line) for line in Path("bench-results/solver-review-c/clausal.jsonl").read_text().splitlines()[:2]]
        expected = {row["path"]: row["sha256"] for row in rows}
        first, second = rows
        with TemporaryDirectory() as root:
            path = Path(root) / "sample.jsonl"

            def check(sample):
                path.write_text("".join(json.dumps(row) + "\n" for row in sample))
                return read(path, expected, True)

            self.assertEqual(list(check(rows)), list(expected))
            for sample in ([first], [first, first], [first, second | dict(revision="other")],
                           [first, second | dict(sha256="stale")],
                           [first, second | dict(archive_sha256="other")],
                           [first, second | dict(controls_ok=False)]):
                with self.assertRaises(ValueError):
                    check(sample)
            for key, bad in (("verified", "false"), ("changed", "true"), ("lrat", "Some(false)"),
                             ("gutted", "Ok(true)"), ("damaged", "Some(Ok(true))")):
                with self.subTest(key=key), self.assertRaises(ValueError):
                    check([first, second | dict(clausal=second["clausal"] | {key: bad})])


class JointControls(unittest.TestCase):
    def test_memory_and_outcomes_are_bound_to_the_timed_input(self):
        from contextlib import redirect_stdout
        import gzip
        from io import StringIO
        import json

        joint = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-joint.py"))
        root = Path("bench-results/solver-review-c/joint")
        with gzip.open(root / "sessions.jsonl.gz", "rt") as f:
            block = json.loads(next(f))
        with gzip.open(root / "sessions-rss.jsonl.gz", "rt") as f:
            memory = json.loads(next(f))

        def compare(rows):
            with redirect_stdout(StringIO()):
                joint["summarize"]([block], [block], rows)

        compare([memory])
        for rows in ([], [memory, memory], [memory | dict(peak_kib=0)],
                     [memory | dict(binary_sha256="other")], [memory | dict(rows=[])],
                     [memory | dict(sha256="other")]):
            with self.assertRaises(ValueError):
                compare(rows)
        for verdict in ("error", "unknown"):
            self.assertEqual(joint["score"](dict(verdict=verdict, timeout_ms=3000)), 6_000_000_000)


class QuantifiedControls(unittest.TestCase):
    def test_rejected_model_and_changed_route_stay_out(self):
        import gzip
        import json

        controls = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-quant-controls.py"))
        with gzip.open(controls["root"] / "after.jsonl.gz", "rt") as stream:
            rows = list(map(json.loads, stream))
        self.assertEqual(sorted(controls["expected"]), sorted(Path(r["path"]).stem for r in rows))
        for row in rows:
            controls["audit"](row)
            step = next(step for step in reversed(row["rows"][1]["trace"]["attempts"])
                        if step["outcome"] == "decided")
            step["route"] = "q:other"
            with self.assertRaises(ValueError):
                controls["audit"](row)
        with gzip.open(controls["root"] / "before.jsonl.gz", "rt") as stream:
            rejected = [r for r in map(json.loads, stream) if r["category"] == "sat-flat-rejected"]
        self.assertEqual(len(rejected), 5)
        for row in rejected:
            with self.assertRaises(ValueError):
                controls["audit"](row)


class FragmentControls(unittest.TestCase):
    def test_stale_module_and_mismatched_class_are_rejected(self):
        import json

        fragments = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-fragments.py"))
        root = Path("bench-results/solver-review-c/joint")
        report = json.loads((root / "unsat.jsonl").read_text().splitlines()[0])
        row = json.loads((root / "modules.jsonl").read_text().splitlines()[0])
        classes = {"ArrayAxiom": "TheoryReconstruction"}
        fragments["check"](row, report, classes)
        for mismatch in (dict(changed="accepted"), dict(sha256="other"),
                         dict(outcome="timeout"), dict(outcome="StructuralAttestation"),
                         dict(module_bytes=0), dict(module_sha256=""), dict(outcome="unfaithful")):
            with self.assertRaises(ValueError):
                fragments["check"](row | mismatch, report, classes)
