"""Check strict reader vocabulary against the Rust producer and damaged traces."""
from pathlib import Path
import re
import runpy
import unittest

root = Path(__file__).resolve().parents[2]
review = runpy.run_path(str(root / "scripts/solver-review-outcomes.py"))
audit = review["pairs"]["audit_attempt"]
declines = review["pairs"]["DECLINES"]


class Outcomes(unittest.TestCase):
    def test_renderer_matches_reader(self):
        source = (root / "crates/axeyum-solver/src/route_trace.rs").read_text()
        backend = (root / "crates/axeyum-solver/src/backend.rs").read_text()
        for reason, group in review["payloads"].items():
            body = source.split(f"impl {group} {{", 1)[1].split("\n}", 1)[0]
            names = set()
            for variant, value in re.findall(
                    rf'{group}::(\w+)(?:\(_\))? => (?:\{{\s*)?("[a-z-]+"|UnknownKind::\w+\.wire_name\(\))',
                    body):
                if value.startswith('"'):
                    name = value.strip('"')
                else:
                    self.assertEqual(value, f"UnknownKind::{variant}.wire_name()")
                    name = review["wire"](variant)
                    self.assertIn(f'Self::{variant} => "{name}"', backend)
                self.assertEqual(review["wire"](variant), name)
                names.add(name)
            self.assertEqual(names, declines[reason])

    def test_unknown_kinds_match_strict_reader(self):
        source = (root / "crates/axeyum-solver/src/backend.rs").read_text()
        body = source.split("impl UnknownKind {", 1)[1].split("\n}", 1)[0]
        pairs = re.findall(r'Self::(\w+) => "([a-z-]+)"', body)
        self.assertEqual({variant for variant, _ in pairs}, review["pairs"]["KINDS"])
        self.assertEqual({wire for _, wire in pairs}, review["pairs"]["WIRE_KINDS"])
        for variant, wire in pairs:
            self.assertEqual(review["wire"](variant), wire)

    def test_decline_mutations(self):
        for reason, names in declines.items():
            for name in names:
                step = dict(route="route", outcome="declined", elapsed_ns=1,
                            reason=reason, name=name, detail="detail")
                audit(step, None)
                for damaged in (dict(step, name=name + "-unknown"),
                                {k: v for k, v in step.items() if k != "name"},
                                dict(step, verdict="sat")):
                    with self.assertRaises(ValueError):
                        audit(damaged, None)

    def test_repeated_attempts_and_scoped_names(self):
        steps = [dict(route="route", outcome="declined", elapsed_ns=1,
                      reason=reason, name="backend", detail="detail")
                 for reason in ("unsupported", "verifier-rejected")]
        trial = dict(attribution=True, verdict="unknown", reason=dict(kind="Other"),
                     trace=dict(attempts=steps * 2))
        events, paths = review["count"]([dict(rows=[trial, trial])])
        for group in ("UnsupportedDetail", "VerifierRejected"):
            self.assertEqual(events[group, "backend"], 4)
            self.assertEqual(paths[group, "backend"], 1)
        self.assertEqual(events["UnknownKind", "other"], 2)
        self.assertEqual(events["RouteOutcome", "declined"], 8)


if __name__ == "__main__":
    unittest.main()
