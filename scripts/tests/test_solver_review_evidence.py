"""Reject stale checks even if another evidence path succeeded."""
from pathlib import Path
import runpy
import unittest

acceptable = runpy.run_path(str(Path(__file__).parents[1] / "solver-review-evidence.py"))["acceptable"]


class EvidenceControls(unittest.TestCase):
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
