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
