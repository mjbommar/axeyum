#!/usr/bin/env python3
"""Delete one guard at a time and require each deletion to kill a test.

A guard nobody can remove is decoration.  This harness copies a generator into
a scratch tree, applies one textual mutation (each of which removes exactly one
guard), runs that generator's test module, and reports which tests died.

Usage::

    python3 scripts/tests/mutation_controls.py            # every gated suite
    python3 scripts/tests/mutation_controls.py adr-index  # one of them
    python3 scripts/tests/mutation_controls.py self-demo  # all four outcomes, live

# A mutation check must not report a result it did not measure

Measured 2026-08-18 against the harness as it stood: a mutation that makes the
subject *fail to compile* was reported as ``killed 0``, and counted toward
coverage.  So was a suite that executed **zero** tests -- the
``#![cfg(feature = "full")]`` trap, which is `already documented in CLAUDE.md
<../../CLAUDE.md>`_ as printing ``running 0 tests ... ok`` and exiting 0.  Both
present as "the run was not clean", which the old classifier read as "a test
died".  Every ``exactly one test died`` in this repository's history rests on the
mutant having been built and run, and nothing checked either.

So the outcome of a mutation is now one of a closed set, and only the first two
are *measurements*:

``killed N``
    built, ran the baseline's tests, N of them died.  The only outcome that
    supports a coverage claim.
``SURVIVED``
    built, ran the baseline's tests, none died.  A real finding: the guard is
    not load-bearing.  Previously indistinguishable from the two below.
``DID NOT BUILD``
    the mutation broke the subject.  Not a result.
``DID NOT RUN``
    it built, but the suite executed zero tests -- or a different number from
    the baseline, which means the mutation changed *collection* rather than
    behaviour.  Not a result.
``NOT APPLIED`` / ``AMBIGUOUS ANCHOR``
    the anchor text is absent, matches nothing new, or matches in more than one
    place so nobody can say which copy was mutated.  Not a result.
``INCONSISTENT``
    the run's two independent kill counts -- the ``FAIL:``/``ERROR:`` headers and
    the summary line -- disagree, or the exit status contradicts both.  The
    harness cannot say what happened, so it says that.

Exit status is 0 only when every mutation is ``killed N``.  Survivors and
unmeasured mutations are counted and printed **separately**: "the guard is not
tested" and "the harness could not tell" are different failures and the fix for
one is not the fix for the other.

The subject is never mutated in place.  Every run works on a scratch copy in a
``TemporaryDirectory``, so a killed process cannot leave a mutated tree behind,
and the restore after each mutation is verified byte-for-byte rather than
assumed.

This is a control, not a gate: it rewrites a scratch copy of the repository, so
it is run deliberately rather than from `scripts/check.sh`.
"""

from __future__ import annotations

import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]

# (subject path, runner, [(mutation name, find, replace[, file mutated]), ...])
#
# The runner is either a test-module name -- `python3 -m unittest <module>` --
# or a `Cargo(...)`.  A mutation's optional FOURTH element names the file it
# edits when that is not the subject, which is how a control can be mutated to
# check the control.
SUITES: dict[str, tuple[str, "str | Unittest | Cargo", list[tuple[str, ...]]]] = {
    "artifact-gate-provenance": (
        "scripts/check-artifact-gate-provenance.py",
        "scripts.tests.test_artifact_gate_provenance",
        [
            (
                "absolute / out-of-repo citation guard",
                '        if raw.startswith("/") or not candidates:',
                "        if False:",
            ),
            (
                "cited script exists nowhere",
                "        if name not in live and name not in archived:",
                "        if False:",
            ),
            (
                "cited script is archived, so cannot run in place",
                "        if name in archived:",
                "        if False:",
            ),
            (
                "spelled directory disagrees with the file's location",
                '        if prefix.strip("/") and f"scripts/{name}" not in candidates:',
                "        if False:",
            ),
            (
                "live script invoking an archived sibling",
                "        if name in archived and name not in live:",
                "        if False:",
            ),
            (
                "artifact-citation vacuity floor",
                "    if floors and artifact_citations < MIN_ARTIFACT_CITATIONS:",
                "    if False:",
            ),
            (
                "sibling-reference vacuity floor",
                "    if floors and sibling_references < MIN_SIBLING_REFERENCES:",
                "    if False:",
            ),
        ],
    ),
    "settled-fact-statements": (
        "scripts/check-settled-fact-statements.py",
        "scripts.tests.test_settled_fact_statements",
        [
            (
                "unamended-drift guard",
                "        if amendment is None:",
                "        if False:",
            ),
            # Re-anchored for S1 (ADR-0763): the drift branch moved into
            # `evaluate()` and rustfmt-style rewrapping changed the line shape.
            # The guard is the same one and still kills exactly this test.
            (
                "amendment must describe THIS change",
                '                amendment["from_sha256"] != pin["statement_sha256"]',
                "                False",
            ),
            (
                "amendment must carry a reason",
                '        missing = [k for k in ("fact_id", "from_sha256", "to_sha256", "reason") if not row.get(k)]',
                '        missing = [k for k in ("fact_id", "from_sha256", "to_sha256") if not row.get(k)]',
            ),
            (
                "silent-retraction guard",
                "        if fact_id not in amendments:",
                "        if False:",
            ),
            (
                "empty-manifest fail-closed",
                "    if not isinstance(pins, list) or not pins:",
                "    if False:",
            ),
            (
                "no-settled-facts fail-closed",
                "    if not out:",
                "    if False:",
            ),
        ],
    ),
    # `development-without-train rule` kills SIX tests and that is structural,
    # not a suite defect (ADR-1563). Three of the six are the grandfather
    # controls, and a grandfather has no meaning outside the rule it excuses:
    # delete the rule and there is nothing left for an exemption to be right or
    # wrong about. A fourth is `test_development_fact_in_extension_manifest_
    # is_seen` (ADR-1570), which is ALSO a dev-only-rule test -- its own
    # dedicated mutant below (multi-manifest read) still isolates to exactly
    # that one test, which is the property that matters here. The three
    # grandfather mutants each kill exactly one, which is the number that says
    # whether the re-derivation works.
    "development-partition": (
        "scripts/check-development-partition.py",
        "scripts.tests.test_development_partition",
        [
            (
                "development-without-train rule",
                "        if dev_only:\n"
                "            # ADR-1563.",
                "        if False:\n"
                "            # ADR-1563.",
            ),
            (
                "generic string walk, not applicability.fact_ids only",
                "        referenced = {s for s in _strings(operation) if s in partitions}",
                '        referenced = {\n            s\n            for s in operation.get("applicability", {}).get("fact_ids", [])\n            if s in partitions\n        }',
            ),
            (
                "recorded-amendment exemption",
                '        touched_dev = {f for f in referenced if partitions[f] == "development"} - exempt',
                '        touched_dev = {f for f in referenced if partitions[f] == "development"}',
            ),
            (
                "nursery/policy agreement guard",
                "    if disagreements:",
                "    if False:",
            ),
            (
                "empty-development fail-closed",
                "    if not development:",
                "    if False:",
            ),
            (
                "generality ratchet",
                "    if covered < MULTI_TARGET_FLOOR:",
                "    if False:",
            ),
            (
                "empty-registry fail-closed",
                "    if not isinstance(registry, list) or not registry:",
                "    if False:",
            ),
            # ADR-1563. The grandfather excuses an operation that CANNOT be
            # retired, so each of its two re-derived properties has to be
            # removable and each removal has to be visible in exactly one test.
            (
                "a grandfather may not cover live development work",
                "    unsettled = sorted(f for f in touched_dev if statuses.get(f) not in SETTLED)",
                "    unsettled = []",
            ),
            (
                "a grandfather holds only while its targets PIN the operation",
                "    unpinned = sorted(f for f in touched_dev if op_id not in bindings.get(f, set()))",
                "    unpinned = []",
            ),
            (
                "a grandfather that excuses nothing is itself a violation",
                "    for stale in sorted((set(GRANDFATHERED_OPERATIONS) & registry_ids)\n"
                "                        - grandfathers_considered):",
                "    for stale in []:",
            ),
            # ADR-1570. Reverting to the single-file read this gate shipped
            # with must kill exactly `test_development_fact_in_extension_
            # manifest_is_seen` -- the test that pins the defect measured
            # 2026-09-02: `authoritative-mathlib-nat-bit-constructor-family-v1`
            # closed four development facts visible ONLY in
            # `nursery-v2-extension.json`, invisible to a `nursery-v1.json`-only
            # reader. No other test in this suite builds an extension-only
            # fixture, so nothing else should die.
            (
                "every nursery manifest is read, not nursery-v1.json alone",
                'MANIFEST_GLOBS = ("nursery-v1.json", "nursery-v*-extension.json")',
                'MANIFEST_GLOBS = ("nursery-v1.json",)',
            ),
        ],
    ),
    "python-coverage": (
        "scripts/gen-python-coverage.py",
        "scripts.tests.test_gen_python_coverage",
        [
            (
                "pub(crate) is not public",
                '            if matched is not None and matched.group("restrict") is None:',
                "            if matched is not None:",
            ),
            (
                "cfg(test) modules are not public surface",
                '        skip_here = any("cfg(test)" in a.replace(" ", "") for a in pending)',
                "        skip_here = False",
            ),
            (
                "a method is referenced only when its OWNING type is",
                '        if owner in names and (bare in binding["calls"] or bare in names):  # type: ignore[operator]',
                '        if bare in binding["calls"] or bare in names:  # type: ignore[operator]',
            ),
            (
                "a backticked keyword is not an item",
                "                        if name not in NOT_AN_ITEM",
                "                        if True",
            ),
            (
                "empty-inventory fail-closed",
                '        raise CoverageError(f"{INVENTORY_DIR} produced zero rows -- the parser or the tables changed")',
                "        pass",
            ),
            (
                "no-crates fail-closed",
                '        raise CoverageError("no crates found under crates/ -- wrong ROOT?")',
                "        pass",
            ),
            (
                "a deferral must carry a reason",
                "        if not isinstance(reason, str) or not reason.strip():",
                "        if False:",
            ),
            (
                "claim guard",
                "    if unreferenced > 0 and claims:",
                "    if False:",
            ),
            (
                "claim-guard polarity: a denial is not a claim",
                "                if NOT_A_CLAIM.search(line):",
                "                if False:",
            ),
            (
                "--check staleness guard",
                "        if _normalise(current) == _normalise(content):",
                "        if True:",
            ),
            (
                "git_commit is normalised, not compared",
                '    return re.sub(r\'"git_commit": "[^"]*"\', \'"git_commit": "<normalised>"\', text)',
                "    return text",
            ),
        ],
    ),
    "adr-index": (
        "scripts/gen-adr-index.py",
        "scripts.tests.test_gen_adr_index",
        [
            (
                "heading-shape guard",
                "    if heading is None:\n        raise AdrError(",
                "    if False:\n        raise AdrError(",
            ),
            (
                "front-matter stop",
                "        if field is None:\n            break",
                "        if field is None:\n            index += 1\n            continue",
            ),
            (
                "Status-required guard",
                '    if "Status" not in front:\n        raise AdrError(f"{path.name}: no \'Status:\' line in its front matter")',
                '    if "Status" not in front:\n        front["Status"] = ""',
            ),
            (
                "pipe-in-cell guard",
                '        if "|" in cell:',
                "        if False:",
            ),
            (
                "empty-directory guard",
                "    if not adrs:",
                "    if False and not adrs:",
            ),
            (
                "filename sort tiebreak",
                '    return (adr["number"], adr["path"])',
                '    return (adr["number"], "")',
            ),
            (
                "preamble own-index guard",
                '    if "## Index" in preamble:',
                "    if False:",
            ),
            (
                "preamble h1 guard",
                '    if not body or not body[0].startswith("# "):',
                "    if False:",
            ),
            (
                "--check staleness guard",
                "        if current != rendered:",
                "        if False:",
            ),
            (
                "remote-collision: non-numbered filename is skipped, not crashed",
                "        if match is None:\n            continue",
                "        if False:\n            continue",
            ),
            (
                "remote-collision: BOTH sides must have a file the other lacks",
                "        if local_only and remote_only:",
                "        if True:",
            ),
            (
                "check-remote: unresolvable ref is SKIPPED before comparing",
                "    if commit is None:",
                "    if False:",
            ),
            (
                "check-remote: staleness is measured, not assumed fresh",
                "    stale = age is None or age > max_staleness_hours * 3600.0",
                "    stale = False",
            ),
            (
                "check-remote: a found collision fails the gate",
                "    if collisions:",
                "    if False:",
            ),
            (
                "--check-remote CLI flag actually routes to check_remote",
                "    if args.check_remote:\n        return check_remote(",
                "    if False:\n        return check_remote(",
            ),
        ],
    ),
    "plan": (
        "scripts/gen-plan.py",
        "scripts.tests.test_gen_plan",
        [
            (
                "lane-heading guard",
                '    if not heading.startswith("# "):',
                "    if False:",
            ),
            (
                "lane unknown-section guard",
                "            if name not in SECTIONS:",
                "            if False:",
            ),
            (
                "lane repeated-section guard",
                "            if name in contributions:",
                "            if False:",
            ),
            (
                "text-before-first-marker guard",
                "            if line.strip():",
                "            if False:",
            ),
            (
                "landed-row shape guard",
                "            if row is None:",
                "            if False:",
            ),
            (
                "landed-row ordering tiebreak",
                '    return (_negated_date(str(row["date"])), str(row["lane"]), int(row["ordinal"]))',
                '    return (_negated_date(str(row["date"])), "", 0)',
            ),
            (
                "empty-global guard",
                "    if not global_parts:",
                "    if False:",
            ),
            (
                "unknown-placeholder guard",
                "            if section not in SECTIONS:",
                "            if False:",
            ),
            (
                "repeated-placeholder guard",
                "            if section in seen:",
                "            if False:",
            ),
            (
                "missing-placeholder guard",
                "        if name not in seen:",
                "        if False:",
            ),
            (
                "plan-heading guard",
                '    if not body or not body[0].startswith("# "):',
                "    if False:",
            ),
            (
                "required-plan-marker guard",
                "        if marker not in rendered:",
                "        if False:",
            ),
            (
                "--check staleness guard",
                "        if current != rendered:",
                "        if False:",
            ),
        ],
    ),
    "fact-derived-numbers-hygienic-name": (
        "scripts/check-fact-derived-numbers.py",
        "scripts.tests.test_check_fact_derived_numbers_hygienic_names",
        [("exported hygienic declaration name classification", 'DECLARATION = re.compile(r"^[A-Za-z_][A-Za-z0-9_@.\']*$")', 'DECLARATION = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\']*$")')],
    ),
    "fact-derived-numbers": (
        "scripts/check-fact-derived-numbers.py",
        "scripts.tests.test_check_fact_derived_numbers",
        [
            (
                "empty-literal claim vs a non-empty array",
                'if c.kind == "empty-literal" and total != 0:',
                "if False:",
            ),
            (
                "no-axiom prose vs a named declaration",
                'if c.kind == "no-axiom" and decls != 0:',
                "if False:",
            ),
            (
                "count in `supports` vs the array",
                'if c.kind == "count" and c.where.endswith(".supports") and c.asserted != decls:',
                "if False:",
            ),
            (
                "count in `notes` vs the array",
                'if c.kind == "count" and c.where.endswith(".notes") and c.asserted != decls:',
                "if False:",
            ),
            (
                "--expect-axioms flag vs the array",
                'if c.kind == "expect-axioms" and c.asserted != total:',
                "if False:",
            ),
            (
                "unchecked-claim ceiling",
                "if len(unchecked) > ceiling:",
                "if False:",
            ),
            (
                "anchored-slot floor (reader liveness)",
                "if reading.anchored_slots < floor:",
                "if False:",
            ),
        ],
    ),
    # Cargo-backed: every run rebuilds the isolated kernel preludes, so the
    # first `run()` in the scratch tree pays a cold build and the rest reuse it.
    # Slower than the pure-Python suites and worth it -- the guards here are what
    # stop the project's headline trust number from moving unobserved.
    "lean-axiom-ledger": (
        "scripts/gen-lean-axiom-ledger.py",
        "scripts.tests.test_lean_axiom_ledger",
        [
            ("EXPECTED_PRELUDES drops creal", '    "creal",\n', ""),
            ("EXPECTED_PRELUDES drops complex", '    "complex",\n', ""),
            ("EXPECTED_PRELUDES drops rat", '    "rat",\n', ""),
            (
                "rise reported as REGRESSION",
                "if isinstance(was, int) and now > was:",
                "if False:",
            ),
            (
                "fall reported as IMPROVEMENT",
                "elif isinstance(was, int) and now < was:",
                "elif False:",
            ),
            ("coverage-lost branch", "if after is None:", "if False:"),
            ("coverage-added branch", "if before is None:", "if False:"),
            (
                "kind-reshape branch",
                '            else:\n                failures.append(\n'
                '                    f"{STALE} -- RESHAPED: `{prelude}` trusted surface is still "',
                '            elif False:\n                failures.append(\n'
                '                    f"{STALE} -- RESHAPED: `{prelude}` trusted surface is still "',
            ),
            (
                "unexplained-drift catch-all",
                "    if not failures:\n        failures.append(\n"
                '            f"{STALE}; committed {json.dumps(committed, sort_keys=True)} vs "\n'
                '            f"measured {json.dumps(derived, sort_keys=True)}"\n        )\n',
                "",
            ),
            (
                "non-object measurement guard",
                "if not isinstance(committed, dict):",
                "if False:",
            ),
            (
                "--accept-rename refuses an unmeasured target",
                "            if key not in admitted:\n                raise LedgerError(",
                "            if False:\n                raise LedgerError(",
            ),
            (
                "--accept-rename prefix does not capture a longer name",
                'elif name.startswith(f"{old}."):',
                "elif name.startswith(old):",
            ),
            (
                "--accept-rename OLD=NEW argument shape",
                "    if not separator or not old or not new:",
                "    if False:",
            ),
            # REMOVED 2026-08-18. This one was listed with the note "not
            # independently isolable: without the flag `measure()` fails
            # cross-check and the whole suite dies at setUpClass. Listed so the
            # control records that, rather than leaving it untested-looking."
            # It did not record that -- it recorded a KILL. Deleting the flag
            # sabotages the FIXTURE, so the run reported `Ran 0 tests` with an
            # error on `setUpClass`, and the old classifier read a non-zero exit
            # as a death: this suite's "11 guards, no survivors" was 10 measured
            # and one never run, in the control guarding the project's headline
            # trust number. The four-outcome harness now calls it
            # `DID NOT RUN` -- which is the truth, and a permanently unmeasurable
            # entry is worse than an absent one, so it is gone rather than red.
            #
            # It is not a guard deletion and no test module can make it one: every
            # test here depends on the fixture the flag builds. If the flag is to
            # be falsifiable it needs an assertion about the COMMAND, in a class
            # with no `setUpClass` -- and even then the surviving `Ran N` would
            # differ from the baseline. That is work for the lane that owns
            # `gen-lean-axiom-ledger.py`.
        ],
    ),
    "lra-hypothesis-binding": (
        "scripts/check-lra-hypothesis-binding.py",
        "scripts.tests.test_check_lra_hypothesis_binding",
        [
            (
                # `bind`'s search moved into `_bind_monomial` when the degree-2
                # fragment landed; the guard is the same one, and the find-string
                # carries the two lines after it so it cannot drift onto the
                # sort check immediately below.
                "injectivity of the renaming",
                "            if target in next_used:\n                ok = False\n                break\n            if not sort_compatible",
                "            if False:\n                ok = False\n                break\n            if not sort_compatible",
            ),
            (
                "sort-soundness of the renaming",
                "            if not sort_compatible(carriers.get(factor), sorts.get(target)):\n                ok = False\n                break\n            next_phi = {**next_phi, factor: target}",
                "            if False:\n                ok = False\n                break\n            next_phi = {**next_phi, factor: target}",
            ),
            (
                "search completeness (all permutations, not the first)",
                "                found = extend(rest, next_phi, next_used, origins + (origin,))\n                if found is not None:\n                    return found",
                "                return extend(rest, next_phi, next_used, origins + (origin,))",
            ),
            (
                "unaccounted-axiom guard",
                "    if unaccounted:\n        return (None, [], set(), \"; \".join(unaccounted))",
                "    if False:\n        return (None, [], set(), \"; \".join(unaccounted))",
            ),
            (
                "carrier declaration admission and exact type retention",
                '            if not supported_route_carrier(prefix, ty):\n                unaccounted.append(\n                    f"{name} declares type `{ty}`, not a supported route carrier {sorted(allowed)}"\n                )\n            else:\n                carriers[name] = ty',
                '            carriers[name] = carrier_hit',
            ),
            (
                "re-check of whatever the search returned",
                "    problems = verify_binding(phi, hypotheses, allowed, carriers, sorts)\n    if problems:",
                "    problems = verify_binding(phi, hypotheses, allowed, carriers, sorts)\n    if False:",
            ),
            (
                "re-check: every renamed hypothesis is a query atom",
                "        if _rename(atom, phi) not in allowed:",
                "        if False:",
            ),
            (
                "re-check: injectivity",
                "        if target in seen:",
                "        if False:",
            ),
            (
                "both orientations of an equality reach the pool",
                '            out.append(canonical("=", flipped, -const))',
                "            pass",
            ),
            (
                "an equality is not sign-normalized by variable NAME",
                "    return (rel, tuple(sorted(ints.items())), k)",
                '    if rel == "=":\n'
                "        _ordered = sorted(ints.items())\n"
                "        _lead = _ordered[0][1] if _ordered else k\n"
                "        if _lead < 0:\n"
                "            ints = {v: -c for v, c in ints.items()}\n"
                "            k = -k\n"
                "    return (rel, tuple(sorted(ints.items())), k)",
            ),
            (
                "a disjunction entails neither disjunct",
                '    if (head == "and" and polarity) or (head == "or" and not polarity):',
                '    if head in ("and", "or"):',
            ),
            (
                "a disequality entails neither bound",
                '    if head == "=" and polarity and len(args) >= 2:',
                '    if head == "=" and len(args) >= 2:',
            ),
            (
                "an unknown rendered leaf is not a fresh variable",
                "        if expr.startswith(QUERY_NAMESPACE):\n            return ({(expr,): Fraction(1)}, Fraction(0))",
                "        if True:\n            return ({(expr,): Fraction(1)}, Fraction(0))",
            ),
            (
                "an `Eq` at the wrong sort is not an equality between query terms",
                "        if expr[1] != carrier:\n            raise Unsupported(",
                "        if False:\n            raise Unsupported(",
            ),
            (
                "a `let`-bound non-arithmetic name is not a fresh variable",
                "            if bound is OPAQUE:\n                raise Unsupported(",
                "            if False:\n                raise Unsupported(",
            ),
            (
                "attestation: the hypothesis vocabulary is closed",
                "            if token not in allowed:",
                "            if False:",
            ),
            (
                # Both this guard and the next are duplicated in
                # `bind_structural`, so the find-string carries the following
                # line: without it `str.replace` hits whichever copy comes first
                # in the file and the mutation silently controls the wrong one.
                # THREE copies exist -- `bind_structural`, `bind_anchored`,
                # `classify_attestation` -- and the context above matched TWO, so
                # `replace(…, 1)` silently mutated `bind_anchored`: the same copy
                # the `anchor:` control below already drives, leaving
                # `classify_attestation`'s untested under a label that claimed
                # otherwise. Found 2026-08-18 by AMBIGUOUS ANCHOR. The message
                # text is what makes this one unique.
                "attestation: no axiom beyond the opaque sort",
                '            if (name, ty) != ATTESTATION_SORT_AXIOM:\n                return (\n                    False,\n                    f"`{name} : {ty}` is not the opaque sort `\u03b1 : Sort (1)`, so this "',
                '            if False:\n                return (\n                    False,\n                    f"`{name} : {ty}` is not the opaque sort `\u03b1 : Sort (1)`, so this "',
            ),
            (
                "attestation: a truncated multi-line type is refused",
                'if ty.count("(") != ty.count(")"):\n            # A type that spilled',
                "if False:\n            # A type that spilled",
            ),
            (
                "attestation: an `atom`/`prop` declares the opaque type it claims",
                "            if ty != declared:",
                "            if False:",
            ),
            (
                "attestation: a `func` is a function over the opaque sort",
                "            if not _is_opaque_function_type(ty):",
                "            if False:",
            ),
            (
                "attestation: a module with no hypothesis is not one",
                '    if not hypotheses:\n        return (False, "the module declares no hypothesis axiom at all", 0)',
                "    if False:\n        pass",
            ),
            (
                # Was `_is_self_refuting`'s own `inner[2] == inner[3]`; the
                # predicate moved into `_is_refl_provable` when it was widened
                # past the one shape anybody had looked at, and the guard is the
                # same one: `Not (Eq τ t t)` is `rfl`, `Not (Eq τ a b)` is not.
                "self-refutation: a reflexive EQUALITY is recognized",
                '    if head in EQ_HEADS and len(expr) == 4:\n        return expr[2] == expr[3]',
                "    if head in EQ_HEADS and len(expr) == 4:\n        return False",
            ),
            (
                "a bound instance with no hypothesis binds vacuously",
                "        if not hypotheses:\n            # A module with no hypothesis",
                "        if False:\n            # A module with no hypothesis",
            ),
            (
                "structural: the renaming is injective",
                "    if smt in phi.values():\n        return None",
                "    if False:\n        return None",
            ),
            (
                "structural: the renaming is a function",
                "        return phi if phi[lean] == smt else None",
                "        return phi",
            ),
            (
                "structural: a rendered application must match one of the same arity",
                "    if isinstance(smt, str) or len(smt) - 1 != len(lean) - 1:",
                "    if isinstance(smt, str):",
            ),
            (
                "structural: a bare pair of constants carries no structure",
                "    if not any(isinstance(side, list) for side in sides):",
                "    if False:",
            ),
            (
                # Also duplicated in `bind_anchored`; the bare guard matched both.
                # It happened to hit the right copy -- first in file order -- but
                # nothing said so, which is the same silence as hitting the wrong
                # one. The three preceding lines pin `bind_structural`.
                "structural: a declared constant no rendered term uses is refused",
                "            0,\n        )\n    for name in declared:\n        if name not in phi:",
                "            0,\n        )\n    for name in declared:\n        if False:",
            ),
            (
                "structural: an indexed identifier is a literal, not an application",
                '    if head == "_":',
                "    if False:",
            ),
            (
                "an attestation that CAN be bound structurally is not an attestation",
                "            bound_anyway, _why, nodes = bind_structural(source, path)\n            if bound_anyway:",
                "            bound_anyway, _why, nodes = bind_structural(source, path)\n            if False:",
            ),
            (
                # Keyed on the adjacency, not on the old overlap test: the
                # converse count became a maximum matching on 2026-08-18 and this
                # control's find-string went with it. A control whose text has
                # drifted reports MUTATION DID NOT APPLY, which is how three
                # guards in this file went dead once already.
                "the converse direction counts UNrendered rows as unrepresented",
                "        [index for index in spine if atom in assertions[index]] for atom in renamed",
                "        [index for index in spine] for atom in renamed",
            ),
            (
                # A maximum MATCHING, not an overlap: let one hypothesis claim
                # every row it appears in and three assertions entailing a common
                # atom are all credited to a module that rendered it once. The
                # measured shortfall shrinks, in the direction nobody checks.
                "the converse direction gives each row its OWN hypothesis",
                "                owner[index] = hypothesis\n                return True",
                "                owner[index] = hypothesis\n                continue",
            ),
            (
                # A row this parser cannot decompose is unrepresentable whatever
                # the module renders. Without the ceiling it arrives as a lower
                # `represented_assertions` and reads as the refutations resting
                # on less of the query -- one number shrinking for two opposite
                # reasons, with no way to tell which.
                "an undecomposable spine row FAILS rather than lowering the number",
                "    if undecomposable_spine > args.max_undecomposable_spine:",
                "    if False:",
            ),
            (
                # `_AND_HEADS` / `_OR_HEADS` are propagated under OPPOSITE
                # polarities on purpose. Making the `or` rule fire under a true
                # polarity turns a disjunction into a fact, which is the whole
                # class of bug anchoring exists to refuse.
                "anchor: an `or` under a true polarity is not a fact",
                "        elif head in _OR_HEADS and not value:",
                "        elif head in _OR_HEADS:",
            ),
            (
                "anchor: an `ite` needs the Boolean branch pair to be descended",
                "            if then_bit is True and else_bit is False:\n                stack.append((args[0], value))",
                "            if True:\n                stack.append((args[0], value))",
            ),
            (
                "anchor: an asserted EQUALITY is not a disequality",
                "            if not value:\n                record(args[0], args[1])",
                "            if True:\n                record(args[0], args[1])",
            ),
            (
                "anchor: `distinct` is only a disequality under a true polarity",
                'elif head == "distinct" and value:',
                'elif head == "distinct":',
            ),
            (
                "anchor: the module must state a DISEQUALITY",
                "    if not disequality:",
                "    if False:",
            ),
            (
                "anchor: every hypothesis equates the same pair",
                "            elif pair != sides:",
                "            elif False:",
            ),
            (
                "anchor: the forced disequality must be UNIQUE",
                "    if len(matches) > 1:",
                "    if False:",
            ),
            (
                "anchor: a module the query forces nothing for is refused",
                "    if not matches:",
                "    if False and not matches:",
            ),
            (
                # Duplicated in `bind_structural` and `classify_attestation`, so
                # the find-string carries the following line to pin WHICH copy.
                "anchor: a declared constant no rendered term uses is refused",
                "    phi = matches[0]\n    for name in declared:\n        if name not in phi:",
                "    phi = matches[0]\n    for name in declared:\n        if False:",
            ),
            (
                # Same shape as the structural/attestation copies above; the
                # find-string carries the `bind_anchored` message that follows it.
                # THE THIRD COPY. The mutation harness measured this one
                # SURVIVED on 2026-08-19 -- deleting it changed no test result --
                # while the two below had controls. `structural` is the largest
                # class in the census (102 of 135), so an unguarded smuggled
                # axiom there is most of the coverage this repository claims for
                # transcription binding, not a corner case. Anchored on the
                # SINGLE-LINE return, which is the only one of the three copies
                # written that way; the other two spread it over four lines. An
                # anchor that matches more than one copy is how the previous two
                # controls came to drive the same code path under different
                # labels.
                "structural: no axiom beyond the opaque sort",
                '                return (False, f"`{name} : {ty}` is not the opaque sort `\u03b1 : Sort (1)`", 0)',
                '                return (True, "", 0)  # MUTANT',
            ),
            (
                "anchor: no axiom beyond the opaque sort",
                "            if (name, ty) != ATTESTATION_SORT_AXIOM:\n                return (\n                    False,\n                    f\"`{name} : {ty}` is not the opaque sort `α : Sort (1)`\",\n                    0,\n                )",
                "            if False:\n                return (\n                    False,\n                    f\"`{name} : {ty}` is not the opaque sort `α : Sort (1)`\",\n                    0,\n                )",
            ),
            (
                "an attestation the query ENTAILS is not an attestation",
                "            anchored_anyway, _why, _nodes = bind_anchored(source, path)\n            if anchored_anyway:",
                "            anchored_anyway, _why, _nodes = bind_anchored(source, path)\n            if False:",
            ),
            (
                # The conjunction walker must reach BOTH conjuncts. Short-circuit
                # it and a `¬(r₁ ∧ … ∧ rₙ)` module binds on r₁ alone, with the
                # other n−1 rendered terms never compared to the file at all.
                "structural: every conjunct's terms are collected, not just the first",
                "            return walk(node[1]) and walk(node[2])",
                "            return walk(node[1]) or walk(node[2])",
            ),
            (
                # A backtracking matcher that runs forever is a gate that never
                # reports; one that gives up quietly is a gate that passes. The
                # budget must exist AND its verdict must be distinct from a
                # refusal.
                "structural: the search budget is enforced",
                '            state["nodes"] += 1\n            if state["nodes"] > budget:',
                '            state["nodes"] += 1\n            if False:',
            ),
            (
                # The anti-absorption guard in the direction that only appeared
                # once the four verdicts became a PARTITION: a row pinned
                # `structural` that also anchors must be refused, or the stronger
                # of two true statements stays unrecorded forever. 66 instances
                # sat in exactly that state until it was measured.
                "a structural-ONLY pin is refused when the query also anchors",
                "            if not wants_anchored and a_ok:",
                "            if False and a_ok:",
            ),
            (
                # And the same from the other side. `anchored` alone claims the
                # structural binder cannot grip the module -- for the 7 bare-pair
                # rows left in that class that admission IS the class, so it has
                # to be checked rather than asserted in a comment.
                "an anchored-ONLY pin is refused when the module binds structurally",
                "            if not wants_structural and s_ok:",
                "            if False and s_ok:",
            ),
            (
                # The predicate that found the corpus's SECOND self-refuting
                # module. Stop walking the `And`-tree and only the one shape
                # anybody had already looked at is recognized -- which is exactly
                # the state this was in before 2026-08-18.
                "self-refutation: the whole And-tree is walked",
                "    if head == \"And\" and len(expr) == 3:\n"
                "        return _is_refl_provable(expr[1]) and _is_refl_provable(expr[2])",
                "    if head == \"And\" and len(expr) == 3:\n        return False",
            ),
            (
                # ...and the discriminating half: a conjunct relating two
                # DIFFERENT props is a real assumption. Weaken the comparison and
                # the predicate condemns honest modules.
                "self-refutation: the two sides must be IDENTICAL",
                '    if head == "Iff" and len(expr) == 3:\n        return expr[1] == expr[2]',
                '    if head == "Iff" and len(expr) == 3:\n        return True',
            ),
            (
                # The check runs on EVERY class, before any verdict.
                # `classify_attestation` could only see the class it was already
                # looking at, and the second self-refuting module was in the
                # DECLINED list where nothing ran at all.
                "self-refutation is checked on every rendered module",
                "        vacuous_here = self_refuting_axioms(source)\n        if vacuous_here:",
                "        vacuous_here = self_refuting_axioms(source)\n        if False:",
            ),
            (
                "declined: an instance that binds structurally must move",
                "            s_ok, _why, s_nodes = bind_structural(source, path)\n            if s_ok:",
                "            s_ok, _why, s_nodes = bind_structural(source, path)\n            if False:",
            ),
            (
                "declined: an instance that is an attestation must move",
                "            att_ok, _why, _vacuous = classify_attestation(source)\n            if att_ok:",
                "            att_ok, _why, _vacuous = classify_attestation(source)\n            if False:",
            ),
        ],
    ),
    # --------------------------------------------------------------------
    # `producer-contracts` (ADR-0602) -- the falsifiability guards on the new
    # prospective producer-contract artifact. A contract is a CAPABILITY
    # claim, never a completion claim, and the only thing standing between
    # that and the checker-that-cannot-fail defect this project keeps
    # re-finding is: a non-example must be a real fact AND must actually fail
    # the predicate (checked by EXECUTION), and a predicate that swallows
    # every open fact in the ledger must be rejected outright.
    # --------------------------------------------------------------------
    "producer-contracts": (
        "scripts/validate-producer-contracts.py",
        "scripts.tests.test_validate_producer_contracts",
        [
            (
                "non-example must resolve to a real fact",
                "        if fact is None:",
                "        if False:",
            ),
            (
                "non-example must actually FAIL the shape predicate (checked by execution)",
                "        if shape_matches(shape, fact):",
                "        if False:",
            ),
            (
                "the vacuous-matcher guard: a shape cannot claim every open fact",
                "    if open_ids and matched_open_ids == open_ids:",
                "    if False:",
            ),
            (
                "a shape narrowed only by language/fragment is too coarse",
                "    if not any(key in shape for key in SHAPE_NARROWING_KEYS):",
                "    if False:",
            ),
            (
                "non_examples must be a non-empty list",
                "    if not isinstance(non_examples, list) or not non_examples:",
                "    if False:",
            ),
            # ADR-1510 rule 1: a contract is sized by the frontier and retires
            # when that population empties. A capability claim over an EMPTY
            # population cannot be falsified by any dispatch -- the same
            # unfalsifiable object ADR-0602 prevents one arrow upstream.
            (
                "a contract may not be SIZED against held-out population",
                "    if sized_held_out:",
                "    if False:",
            ),
            (
                "an exhausted contract must be retired",
                "    if not live and retirement is None:",
                "    if False:",
            ),
            (
                "retirement may not silence a contract with live work",
                "    if live and retirement is not None:",
                "    if False:",
            ),
            # ADR-1550's redaction pattern applied to a NEW guard: a shape
            # cannot silently start matching a HELD-OUT fact it never claimed
            # in sizing.matched_open_ready_fact_ids. Every such overlap must
            # carry a dated, reasoned review entry keyed by a salted digest
            # of the fact id -- never the id itself.
            (
                "a held-out shape overlap with no reviewed digest must be rejected",
                "        missing = [d for d in unreviewed if d not in reviewed_digests]\n"
                "        if missing:",
                "        missing = [d for d in unreviewed if d not in reviewed_digests]\n"
                "        if False:",
            ),
        ],
    ),
    # --------------------------------------------------------------------
    # `producer-contract-declines` (doc 291) -- the falsifiability guards on
    # the new contract-driven decline artifact. The failure mode this suite
    # exists to catch, verbatim from the task that added it: a decline
    # artifact becomes a cheap way to make the selector shut up about a fact
    # forever. Each guard below is a real, independent way that could
    # happen, and each is expected to die under exactly one mutation.
    # --------------------------------------------------------------------
    "producer-contract-declines": (
        "scripts/validate-producer-contract-declines.py",
        "scripts.tests.test_validate_producer_contract_declines",
        [
            (
                "fact_id must resolve to a real fact",
                "    if fact_id not in facts:",
                "    if False:",
            ),
            (
                "contract path must resolve under producer-contracts/",
                "    if contracts_dir_resolved not in resolved.parents:",
                "    if False:",
            ),
            (
                "contract path must resolve to a real file",
                "    if not resolved.is_file():",
                "    if False:",
            ),
            (
                "decline_reason must be a typed identifier, never free text",
                "    if not isinstance(reason, str) or not TYPED_REASON_RE.match(reason):",
                "    if False:",
            ),
            (
                "producer.result must be exactly \"declined\"",
                '    if producer["result"] != "declined":',
                "    if False:",
            ),
            (
                "contract_sha256 must be a well-formed sha256 hex digest",
                "    if not isinstance(contract_sha256, str) or not SHA256_RE.match(contract_sha256):",
                "    if False:",
            ),
            (
                "producer.tool must be non-empty (producer identity)",
                "    if not isinstance(tool, str) or not tool:",
                "    if False:",
            ),
            (
                "every required top-level key must be present",
                "    if missing:",
                "    if False:",
            ),
            # ADR-1510 rule 2: a decline dies with its fact. Measured
            # 2026-09-01, 26 of 27 live suppressions named facts that were
            # already proved, and nothing could tell them apart from a decline
            # suppressing live work.
            (
                "a decline against a settled fact must carry a resolution",
                "    if settled and resolution is None:",
                "    if False:",
            ),
            (
                "a decline against an OPEN fact may not carry a resolution",
                "    if not settled and resolution is not None:",
                "    if False:",
            ),
            (
                "resolution.closed_by must name a real path in this repository",
                "    if not (ROOT / closed_by).exists():",
                "    if False:",
            ),
        ],
    ),
    "mirror-statement-fidelity": (
        "scripts/check-mirror-statement-fidelity.py",
        "scripts.tests.test_mirror_statement_fidelity",
        [
            (
                "G1 a kernel declaration keyword is not a proposition",
                "        if stmt.startswith(KERNEL_PREFIXES):",
                "        if False:",
            ),
            (
                "G2 a lean_pp carrier root cannot appear in Mathlib surface syntax",
                "        hit = KERNEL_CARRIER_RE.search(stmt)",
                "        hit = None",
            ),
            (
                "G3 an explicit universe annotation is render_lean's, not Mathlib's",
                "        hit = UNIVERSE_RE.search(stmt)",
                "        hit = None",
            ),
            (
                "G4 render_lean's generated binder names",
                "        hit = KERNEL_BINDER_RE.search(stmt)",
                "        hit = None",
            ),
            (
                "G5 a mirror declares surface syntax, never kernel core",
                '        if formal.get("language") != MIRROR_LANGUAGE:',
                "        if False:",
            ),
            (
                "G6 exact fidelity to the preregistered statement hash",
                "            if _sha(stmt) not in claimed:",
                "            if False:",
            ),
            (
                "G7 kernel_statement is meaningless without kernel_theorem",
                '        if "kernel_statement" in formal and not isinstance(formal.get("kernel_theorem"), str):',
                "        if False:  # mutated",
            ),
            (
                "G8 non-vacuity of the scope selector",
                '    if stats["mirrors"] == 0:',
                "    if False:",
            ),
            (
                "G9 non-vacuity of the hash check specifically",
                '    if stats["mirrors"] > 0 and stats["pinned"] == 0:',
                "    if False:",
            ),
        ],
    ),
    "semantic-control-fixtures": (
        "scripts/check-semantic-control-fixtures.py",
        "scripts.tests.test_semantic_control_fixtures",
        [
            (
                "zero executed cases, per fixture",
                '    bad = [f"{r[\'id\']}: executed 0 cases" for r in results if r["executed"] == 0]',
                "    bad = []",
            ),
            (
                "zero executed cases, whole pack",
                '    if results and sum(r["executed"] for r in results) == 0:',
                "    if False:",
            ),
            (
                "an empty pack is a failure",
                "    if not results:",
                "    if False:",
            ),
            (
                "a known-FALSE statement must be refuted",
                '        if r["expect"] == "false" and r["counterexamples"] == 0',
                "        if False",
            ),
            (
                "a known-VALID control must stay accepted",
                '        if r["expect"] == "valid" and r["counterexamples"] > 0',
                "        if False",
            ),
            (
                "a VALID control must discriminate something",
                '        if r["expect"] == "valid" and r["discriminating"] == 0',
                "        if False",
            ),
            (
                "a VALID control must kill a mutation (load-bearing)",
                '        if r["expect"] == "valid" and r["killed"] == 0',
                "        if False",
            ),
            (
                "a VACUOUS pin must really discriminate nothing",
                '        if r["discriminating"] != 0:',
                "        if False:",
            ),
            (
                "a VACUOUS pin must not actually be false",
                '        if r["counterexamples"] != 0:',
                "        if False:",
            ),
            (
                "a failing numerics script is refused",
                '        if n["exit"] != 0:',
                "        if False:",
            ),
            (
                "a numerics script with no negative control is refused",
                '        if n["negative_controls"] == 0:',
                "        if False:",
            ),
            (
                "the negative-control detector covers both spellings",
                'NEG_CONTROL = re.compile(r"negative control|genuinely fail", re.IGNORECASE)',
                'NEG_CONTROL = re.compile(r"negative control", re.IGNORECASE)',
            ),
            (
                "no fixture may name a held-out row",
                "            if fid in held:",
                "            if False:",
            ),
            (
                "a fixture must name a fact that exists",
                "            if not path.exists():",
                "            if False:",
            ),
            (
                "a fixture must name a PROVED fact",
                '            if status != "proved":',
                "            if False:",
            ),
            (
                "a moved executed/killed count is drift",
                "            if p.get(field) != r[field]:",
                "            if False:",
            ),
            (
                "a deleted fixture is refused",
                "    for missing in sorted(pinned - seen):",
                "    for missing in []:",
            ),
            (
                "an unpinned fixture is refused",
                "    for extra in sorted(seen - pinned):",
                "    for extra in []:",
            ),
            (
                "an unfalsified mutation declared also-true is classified, not failed",
                "        elif mut.also_true:",
                "        elif False:",
            ),
            (
                "census: a numerics script with no negative control is not load-bearing",
                '        n["script"] for n in numerics if n["exit"] == 0 and n["negative_controls"] > 0',
                '        n["script"] for n in numerics',
            ),
            (
                "census: a fixture with no killed mutation is not load-bearing",
                '        if r["expect"] != "valid" or r["killed"] == 0:',
                "        if False:",
            ),
        ],
    ),
}


# --------------------------------------------------------------------------
# Outcomes.  Exactly two of these are measurements; the rest say so out loud.
# --------------------------------------------------------------------------

KILLED = "killed"
SURVIVED = "SURVIVED"
NO_BUILD = "DID NOT BUILD"
NO_RUN = "DID NOT RUN"
NOT_APPLIED = "NOT APPLIED"
AMBIGUOUS = "AMBIGUOUS ANCHOR"
INCONSISTENT = "INCONSISTENT"

#: The only outcomes a coverage claim may rest on.
MEASUREMENTS = (KILLED, SURVIVED)


@dataclass(frozen=True)
class Report:
    """What one mutation actually produced.

    ``outcome`` is one of the constants above.  ``tests_run`` is ``None`` when
    the runner never said, which is itself a finding rather than a zero.
    """

    outcome: str
    tests_run: int | None = None
    deaths: tuple[str, ...] = ()
    detail: str = ""

    @property
    def measured(self) -> bool:
        return self.outcome in MEASUREMENTS

    def line(self) -> str:
        if self.outcome == KILLED:
            names = ", ".join(self.deaths)
            return f"killed {len(self.deaths)}: {names}"
        if self.outcome == SURVIVED:
            return f"SURVIVED — {self.tests_run} tests ran, none depend on this guard"
        return f"{self.outcome} — {self.detail}" if self.detail else self.outcome


# --------------------------------------------------------------------------
# Classifiers.  Pure functions over (exit status, output, baseline test count),
# so `scripts/tests/test_mutation_controls.py` can drive every branch without
# building anything.
# --------------------------------------------------------------------------

_UNITTEST_RAN = re.compile(r"^Ran (\d+) tests? in ", re.M)
_UNITTEST_OK = re.compile(r"^OK(?: \([^)]*\))?[ \t]*$", re.M)
_UNITTEST_FAILED = re.compile(r"^FAILED \(([^)]*)\)[ \t]*$", re.M)
_UNITTEST_DEATH = re.compile(r"^(?:FAIL|ERROR): (\S+)", re.M)


def _collection_report(tests_run: int | None, baseline_tests: int | None) -> Report | None:
    """The half of classification that is the same for every runner."""
    if tests_run is None:
        return Report(NO_RUN, None, (), "the runner never reported how many tests ran")
    if tests_run == 0:
        return Report(NO_RUN, 0, (), "the suite built and then executed zero tests")
    if baseline_tests is not None and tests_run != baseline_tests:
        return Report(
            NO_RUN,
            tests_run,
            (),
            f"collection changed: {tests_run} tests ran, the baseline ran {baseline_tests}",
        )
    return None


def _verdict(
    tests_run: int,
    deaths: tuple[str, ...],
    counted: int,
    returncode: int,
) -> Report:
    """Cross-check the two independent kill counts against the exit status."""
    if counted != len(deaths):
        return Report(
            INCONSISTENT,
            tests_run,
            deaths,
            f"the summary line says {counted} died but {len(deaths)} were named",
        )
    if counted == 0:
        if returncode != 0:
            return Report(
                INCONSISTENT,
                tests_run,
                deaths,
                f"no test died but the exit status is {returncode}",
            )
        return Report(SURVIVED, tests_run, (), "")
    if returncode == 0:
        return Report(
            INCONSISTENT,
            tests_run,
            deaths,
            f"{counted} test(s) died but the exit status is 0",
        )
    return Report(KILLED, tests_run, deaths, "")


def classify_unittest(returncode: int, output: str, baseline_tests: int | None) -> Report:
    """Read a `python -m unittest` run without believing its exit status alone."""
    ran = _UNITTEST_RAN.search(output)
    early = _collection_report(int(ran.group(1)) if ran else None, baseline_tests)
    if early is not None:
        return early
    tests_run = int(ran.group(1))  # type: ignore[union-attr]
    deaths = tuple(match.group(1) for match in _UNITTEST_DEATH.finditer(output))
    failed = _UNITTEST_FAILED.search(output)
    ok = _UNITTEST_OK.search(output)
    if failed is not None and ok is not None:
        return Report(INCONSISTENT, tests_run, deaths, "both an OK and a FAILED summary line")
    if failed is not None:
        counted = sum(
            int(value)
            for _kind, value in re.findall(r"(failures|errors)=(\d+)", failed.group(1))
        )
    elif ok is not None:
        counted = 0
    else:
        return Report(
            INCONSISTENT, tests_run, deaths, "no OK/FAILED summary line to cross-check against"
        )
    return _verdict(tests_run, deaths, counted, returncode)


_CARGO_RUNNING = re.compile(r"^running (\d+) tests?$", re.M)
_CARGO_RESULT = re.compile(
    r"^test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed;", re.M
)
# A `#[should_panic]` test prints `test NAME - should panic ... FAILED`, so the
# obvious `^test (\S+) \.\.\. FAILED$` cannot NAME it and every such death was
# reported as INCONSISTENT ("the summary says 1 died but 0 were named"), which
# is "the harness could not tell" rather than a result. Found 2026-09-06 by the
# first mutation of a panic contract (`WideInt::to_i128`, ADR-1702 slice 2) --
# i.e. this harness could not measure a panic-contract guard at all.
_CARGO_DEATH = re.compile(r"^test (\S+)(?: - should panic)? \.\.\. FAILED$", re.M)


def classify_cargo(returncode: int, output: str, baseline_tests: int | None) -> Report:
    """Read a `cargo test` run the same way.

    `cargo test` is where the trap was found: a mutant that does not compile
    prints no `test result:` line at all, and a suite behind an unset feature
    prints `running 0 tests ... ok` and exits 0.  Both are caught here rather
    than being read off the exit status.
    """
    if returncode == 75:
        return Report(INCONSISTENT, None, (), "cargo-serialized.sh could not take a slot (75)")
    blocks = _CARGO_RUNNING.findall(output)
    results = _CARGO_RESULT.findall(output)
    if len(blocks) != len(results):
        return Report(
            INCONSISTENT,
            None,
            (),
            f"{len(blocks)} test binaries started but {len(results)} reported a result",
        )
    tests_run = sum(int(n) for n in blocks) if blocks else None
    early = _collection_report(tests_run, baseline_tests)
    if early is not None:
        return early
    deaths = tuple(match.group(1) for match in _CARGO_DEATH.finditer(output))
    counted = sum(int(failed) for _passed, failed in results)
    return _verdict(int(tests_run or 0), deaths, counted, returncode)


# --------------------------------------------------------------------------
# Runners.  A runner knows two things: how to BUILD the subject without running
# it (so `DID NOT BUILD` is decided before any test count is believed), and how
# to run the suite and classify the output.
# --------------------------------------------------------------------------


def _capture(argv: list[str], cwd: Path, env: dict[str, str] | None = None) -> tuple[int, str]:
    done = subprocess.run(
        argv,
        cwd=cwd,
        capture_output=True,
        text=True,
        env={**os.environ, **(env or {})} if env else None,
    )
    return done.returncode, done.stdout + done.stderr


@dataclass(frozen=True)
class Unittest:
    """`python3 -m unittest <module>`."""

    module: str

    def describe(self) -> str:
        return f"python3 -m unittest {self.module}"

    def build(self, work: Path, targets: list[str]) -> tuple[bool, str]:
        for target in targets:
            # A subject need not be Python: `check-kernel-suites.sh` is a shell
            # gate whose controls are a `unittest` module that shells out to it.
            # `py_compile` on a shell script reports `SyntaxError` and every
            # mutation scores DID NOT BUILD -- a whole suite unmeasurable for a
            # reason that has nothing to do with the mutation. `bash -n` is the
            # same check on the other side of the boundary: parse, do not run.
            if target.endswith(".sh"):
                code, out = _capture(["bash", "-n", str(work / target)], work)
            elif target.endswith(".py"):
                code, out = _capture([sys.executable, "-m", "py_compile", str(work / target)], work)
            else:
                continue
            if code != 0:
                return (False, _tail(out))
        # Importing the test module loads the subject without running a test,
        # which is this route's `cargo test --no-run`: it catches an import-time
        # failure that `py_compile` cannot see.
        code, out = _capture([sys.executable, "-c", f"import {self.module}"], work)
        return (code == 0, _tail(out))

    def measure(self, work: Path, baseline_tests: int | None) -> Report:
        code, out = _capture([sys.executable, "-m", "unittest", self.module], work)
        return classify_unittest(code, out, baseline_tests)


@dataclass(frozen=True)
class Cargo:
    """`scripts/cargo-serialized.sh test <args>` -- heavy cargo is never bare.

    `target_dir` is a persistent cache OUTSIDE the scratch tree, so the second
    mutation does not pay the first one's cold build.  It defaults to
    `$AXEYUM_MUTATION_CARGO_TARGET` or a per-suite directory under /data0,
    never the shared checkout's `target/` (which other lanes are using).
    """

    args: tuple[str, ...]
    slug: str

    def describe(self) -> str:
        return "scripts/cargo-serialized.sh test " + " ".join(self.args)

    def _env(self) -> dict[str, str]:
        root = os.environ.get("AXEYUM_MUTATION_CARGO_TARGET", "/data0/axeyum-mutation-target")
        return {"CARGO_TARGET_DIR": f"{root}/{self.slug}"}

    def _cargo(self, work: Path, extra: list[str]) -> tuple[int, str]:
        # `--no-run` is a CARGO flag, so it has to land BEFORE the `--` that
        # hands the remaining words to libtest.  Appending it blindly puts it
        # after the separator, libtest answers `error: Unrecognized option:
        # 'no-run'`, and the classifier reads that as BASELINE DID NOT BUILD --
        # a whole suite unmeasurable for a reason that has nothing to do with
        # any mutation.  Measured 2026-09-06 on `arith-enclosure-rounding`,
        # which is the first suite to need a `--` (libtest ORs several test
        # filters, and a single substring cannot name tests in two modules).
        args = list(self.args)
        if "--" in args:
            cut = args.index("--")
            args = args[:cut] + list(extra) + args[cut:]
        else:
            args.extend(extra)
        return _capture(
            [str(ROOT / "scripts" / "cargo-serialized.sh"), "test", *args],
            work,
            self._env(),
        )

    def build(self, work: Path, targets: list[str]) -> tuple[bool, str]:
        code, out = self._cargo(work, ["--no-run"])
        return (code == 0, _tail(out))

    def measure(self, work: Path, baseline_tests: int | None) -> Report:
        code, out = self._cargo(work, [])
        return classify_cargo(code, out, baseline_tests)


def _tail(text: str, lines: int = 4) -> str:
    kept = [line for line in text.strip().splitlines() if line.strip()][-lines:]
    return " / ".join(kept)[:400]


# --------------------------------------------------------------------------
# Suite normalization.  The committed entries are 3-tuples of 3-tuples; a
# mutation may carry a fourth element naming the file it edits, which is how a
# control can mutate a CONTROL (see `self-demo`).
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class Mutation:
    label: str
    find: str
    replace: str
    target: str | None = None


@dataclass(frozen=True)
class Suite:
    subject: str
    runner: Unittest | Cargo
    mutations: tuple[Mutation, ...]
    targets: tuple[str, ...] = field(default=())


def normalize(name: str) -> Suite:
    subject, runner, raw = SUITES[name]
    if isinstance(runner, str):
        runner = Unittest(runner)
    mutations = tuple(
        Mutation(entry[0], entry[1], entry[2], entry[3] if len(entry) > 3 else None)
        for entry in raw
    )
    targets = tuple(dict.fromkeys([subject] + [m.target for m in mutations if m.target]))
    return Suite(subject, runner, mutations, targets)


def _touch_tree(work: Path) -> None:
    """Cargo decides freshness by MTIME and `copytree` preserves it (CLAUDE.md).

    Without this a scratch tree whose files are older than a warm target cache
    is invisible to cargo, and the mutant that "passed" was never rebuilt.
    """
    for path in work.rglob("*"):
        try:
            os.utime(path, None)
        except OSError:
            pass


def _apply(text: str, mutation: Mutation) -> tuple[str | None, Report | None]:
    occurrences = text.count(mutation.find)
    if occurrences == 0:
        return (None, Report(NOT_APPLIED, None, (), "the anchor text is not in the subject"))
    if occurrences > 1:
        return (
            None,
            Report(
                AMBIGUOUS,
                None,
                (),
                f"the anchor matches {occurrences} places; nobody can say which was mutated",
            ),
        )
    mutated = text.replace(mutation.find, mutation.replace, 1)
    if mutated == text:
        return (None, Report(NOT_APPLIED, None, (), "the replacement leaves the file unchanged"))
    return (mutated, None)


def _scratch_root() -> str | None:
    """Where the scratch copy goes.  NOT /tmp, which on this fleet is RAM.

    CLAUDE.md measures /tmp here as a 62 G **tmpfs** at 81% full with 9.3 GB of
    abandoned snapshots in it, and a kernel OOM has already killed a live agent
    on this box.  Each suite copies ~430 MB, so a run of the harness's own
    control module is a couple of GB of transient tmpfs if nobody says
    otherwise.  `$AXEYUM_MUTATION_TMP` wins; /data0 is the fleet's disk; the
    system default is the last resort.
    """
    override = os.environ.get("AXEYUM_MUTATION_TMP")
    if override:
        Path(override).mkdir(parents=True, exist_ok=True)
        return override
    disk = Path("/data0/axeyum-mutation-scratch")
    if Path("/data0").is_dir():
        disk.mkdir(parents=True, exist_ok=True)
        return str(disk)
    return None


def _restore(path: Path, original: str) -> None:
    """Put the file back, and CHECK that it went back.

    The subject only ever lives in a scratch copy, so a mutated tree cannot
    escape this process -- but a restore that silently did not take would let
    mutation N+1 run against mutation N's damage and report a death for it.
    """
    path.write_text(original, encoding="utf-8")
    if path.read_text(encoding="utf-8") != original:
        raise RuntimeError(f"{path} was not restored")


def baseline_and_mutants(name: str, quiet: bool = False) -> tuple[int, list[tuple[str, Report]]]:
    suite = normalize(name)
    reports: list[tuple[str, Report]] = []

    with tempfile.TemporaryDirectory(prefix=f"mutation-{name}-", dir=_scratch_root()) as tmp:
        work = Path(tmp) / "repo"
        shutil.copytree(
            ROOT,
            work,
            ignore=shutil.ignore_patterns(
                # `corpus` is NOT excluded, and the omission cost a whole class
                # of suite. It is 23 MB / 1,154 files against `references` at
                # 219 MB and `bench-results` at 206 MB, and every solver test
                # that `include_str!`s a `.smt2` file — which is how the
                # certificate checkers pin their fixtures to real queries —
                # fails to COMPILE without it. Measured 2026-08-20: the first
                # certificate-checker suite registered here reported `BASELINE
                # DID NOT BUILD` with 99 errors, all of them missing corpus
                # paths, and no mutation was measurable at all.
                ".git", "target", "references", "bench-results", "__pycache__",
                # `.claude` holds every lane worktree (`.claude/worktrees/*`,
                # 279 of them on 2026-09-02, each with its own `target/`).
                # Run from the MAIN checkout this copy reached 47 GB and the
                # harness sat in uninterruptible disk wait for 27 minutes with
                # an empty log; from inside a worktree the directory does not
                # exist, which is why every lane's run had been fast.
                ".claude",
            ),
            symlinks=True,
        )
        _touch_tree(work)
        originals = {target: (work / target).read_text(encoding="utf-8") for target in suite.targets}

        built, why = suite.runner.build(work, list(suite.targets))
        if not built:
            print(f"{name}: BASELINE DID NOT BUILD; {why}")
            return (1, reports)
        base = suite.runner.measure(work, None)
        if base.outcome != SURVIVED:
            print(f"{name}: BASELINE IS NOT GREEN — {base.line()}")
            return (1, reports)
        baseline_tests = base.tests_run
        print(f"{name}: baseline green, {baseline_tests} tests ({suite.runner.describe()})")

        for mutation in suite.mutations:
            target = mutation.target or suite.subject
            original = originals[target]
            mutated, refusal = _apply(original, mutation)
            if refusal is not None:
                reports.append((mutation.label, refusal))
                if not quiet:
                    print(f"  {mutation.label:34s} {refusal.line()}")
                continue
            path = work / target
            try:
                path.write_text(mutated or "", encoding="utf-8")
                built, why = suite.runner.build(work, list(suite.targets))
                if not built:
                    report = Report(NO_BUILD, None, (), why)
                else:
                    report = suite.runner.measure(work, baseline_tests)
            finally:
                _restore(path, original)
            reports.append((mutation.label, report))
            if not quiet:
                print(f"  {mutation.label:34s} {report.line()}")

    survivors = [label for label, report in reports if report.outcome == SURVIVED]
    unmeasured = [(label, report) for label, report in reports if not report.measured]
    if unmeasured:
        print(f"{name}: {len(unmeasured)} mutation(s) NOT MEASURED — these are not results:")
        for label, report in unmeasured:
            print(f"    {label}: {report.line()}")
    if survivors:
        print(f"{name}: {len(survivors)} guard(s) not covered by any test")
    status = 0
    if unmeasured:
        status = 1
    if survivors:
        status = 1
    return (status, reports)


# --------------------------------------------------------------------------
# `self-demo` — the four outcomes, each from a real mutation.
#
# A harness that has only ever been shown its happy path is exactly what this
# file is about, so the four outcomes are not asserted in prose: this suite
# produces one of each, live, and fails unless the harness names each correctly.
# The fourth mutation targets the CONTROL rather than the subject, because
# "the suite executed zero tests" is a property of the suite -- that is the
# `#![cfg(feature = "full")]` shape, where the module compiles and collects
# nothing.
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# `fp-width-guard` — the CARGO route, exercised end to end.
#
# The incident that prompted the four-outcome rewrite was a Rust mutation using
# a method that does not exist: `cargo test` printed a compile error, no
# `test result:` line, and the grep watching for a death found nothing --
# silence, in a slot where "the guard did not fire" and "the mutant never ran"
# look identical.  `classify_cargo` is unit-tested against captured output; this
# suite is what actually drives `cargo test` through it, on the cheapest real
# soundness guard in the workspace (`FloatFormat::check`, 2 tests, ~2 s warm).
#
# Heavy cargo goes through `scripts/cargo-serialized.sh`, and the build cache is
# a persistent directory OUTSIDE both the scratch tree and the shared checkout's
# `target/`, so the second mutation does not pay the first one's cold build and
# no other lane's build is disturbed.
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# `dt-nested-field-2128` — ADR-2128's nested datatype field expansion.
#
# Two guards, and they fail in OPPOSITE WAYS on purpose.
#
# The CYCLIC-CLOSURE guard in `materialize_nested_children` is a COST decision
# resting on a soundness fact established independently:
# `datatype_expansion_is_exact_to_depth` answers `false` for a cyclic closure at
# every budget, by its OWN decreasing budget and not by the detector. So
# deleting the detector cannot make a verdict wrong — it can only make the
# encoding bigger — and a mutation test that asserted a VERDICT here would
# survive the deletion and report a guard it never checked. Its test therefore
# COUNTS CHILDREN, which is the only thing the guard moves.
#
# The EXACTNESS guard is the opposite: `depth > 0 &&` in
# `datatype_expansion_is_exact_to_depth` is what stops a cyclic closure ever
# being called exact, and exactness is the Ackermann congruence antecedent's
# precondition — a weaker antecedent makes the congruence clause STRONGER than
# the true axiom, which is the ADR-1920 shape that shipped as ADR-1930. Removing
# it is a SOUNDNESS mutation and the test that dies asserts a property of the
# predicate.
#
# CLAUDE.md's rule applies to both: mutation measures the guards that EXIST,
# never the ones that are missing. What it cannot see here is a slot the
# materialiser never builds and the predicate never claims — the two are written
# to walk `Sort::Datatype` on the same budget precisely because no test can
# catch them drifting apart.
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# `dt-array-element-2135` — ADR-2135's opaque array-of-datatype FIELD.
#
# Two guards, and neither is the admission itself. Admitting the field is not a
# guard; what makes the admission SOUND is that nothing may reach through it and
# that its absence from the comparison may never be read as agreement.
#
# The TRAVERSAL guard (`scan_fragment`'s ADR-2135 arm) is the one this lane
# added. Without it the `select_{mk,0}(r)` site falls through to a `None` field
# slot and surfaces as a `Backend` error — not a wrong verdict, but a give-up
# the ladder cannot walk past, which is the ADR-1966 shape that cost thirteen
# rungs their turn. The test that dies asserts the DECLINE and its message.
#
# The SUFFICIENCY guard (`if exact` in `build_dt_eq_inner`) is pre-existing, and
# ADR-2135 is what makes it load-bearing for a NEW field class: an opaque array
# field is not comparable, so `exact` is false for its constructor and the
# sufficiency clause must say `tag_l != j` rather than "the comparable fields
# agreed". Forcing the exact branch makes `p != q` unsat whenever the two
# records agree on every field the expansion can see — the ADR-1930 wrong-`unsat`
# shape, on the field class this lane opened. The test that dies is a
# SATISFIABLE query, per CLAUDE.md's rule that an adversarial fixture must be
# one.
#
# What mutation CANNOT see here, stated rather than implied: the kill count is
# scoped to THIS suite's runner, so "exactly one died" means exactly one of
# `dt_array_element_2135`'s twelve. The sufficiency mutation certainly kills
# tests in `dt_capability_1935` and `datatype_native` too; that is a different
# measurement and this harness does not make it.
# --------------------------------------------------------------------------

SUITES["dt-array-element-2135"] = (
    "crates/axeyum-solver/src/datatype_native.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "dt_array_element_2135"),
        "dt-array-element-2135",
    ),
    [
        (
            # TRAVERSAL guard: without it a select of the opaque field is an
            # internal error instead of a decline.
            "the scan refuses a select of an OPAQUE field",
            "                if field_is_opaque(arena, field_sort) {",
            "                if false && field_is_opaque(arena, field_sort) {",
        ),
        (
            # SUFFICIENCY guard: without it an unexpandable field's absence from
            # the comparison is read as agreement, and a disequality that is
            # satisfiable comes back `unsat`.
            "the sufficiency clause speaks only about EXACT constructors",
            "        if exact {\n            if comparable > 0 {",
            "        if true {\n            if comparable > 0 {",
        ),
    ],
)

# --------------------------------------------------------------------------
# ADR-2140: which model a `sat` returns is a policy, and the shipped policy is
# today's search. Two mutations, two different subjects, each of which must kill
# EXACTLY one of the suite's tests:
#
#  * flipping the DEFAULT to `PreferZero` must kill the identity test and
#    nothing else -- every other test in the suite sets its policy explicitly,
#    so a default that moved is visible to exactly the test that measures it;
#  * removing the forced-phase read at the SAT core's decision site must kill
#    `the_forced_phase_reaches_the_one_shot_backend_when_on` and nothing else --
#    the one test that observes the SAT-core half directly (in a child process
#    with the lever on, because that half ships OFF). The corpus non-vacuity
#    test SURVIVES this mutation by design: `PreferZero`'s finishing shrink
#    moves the three-witness fixture without the core's phase, which is exactly
#    the finding ADR-2140 records (the forced phase alone moved 0 of 15 corpus
#    models and cost search time). Measured 2026-09-17: killed 1 / killed 1.
# --------------------------------------------------------------------------

SUITES["model-preference-2140"] = (
    "crates/axeyum-solver/src/backend.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "model_preference_2140"),
        "model-preference-2140",
    ),
    [
        (
            "the shipped default is `Any`",
            "pub const DEFAULT_MODEL_PREFERENCE: ModelPreference = ModelPreference::Any;",
            "pub const DEFAULT_MODEL_PREFERENCE: ModelPreference = ModelPreference::PreferZero;",
        ),
        (
            "the SAT core reads the forced phase at its decision site",
            "                    let polarity = self.forced_phase.unwrap_or(self.phase[var]);",
            "                    let polarity = self.phase[var];",
            "crates/axeyum-cnf/src/proof_sat.rs",
        ),
    ],
)

# --------------------------------------------------------------------------
# ADR-2144: the canonical constraint cache. Two mutations, two subjects, each of
# which must kill EXACTLY one test of the suite:
#
#  * deleting the SUBSET test from the structural lookup (every entry in a
#    live member's `by_max` bucket is treated as a subset) must kill
#    `unsat_is_never_served_for_a_subset` and nothing else -- it is the
#    soundness-negative: `{a, c}` cached unsat, live `{b, c}` satisfiable,
#    `c` the largest member of both, and the mutant answers `unsat`. The other
#    tests survive because their structural probes either find no bucket
#    (nothing cached under the live set's members) or are `sat` candidates
#    guarded by replay;
#  * flipping the shipped DEFAULT to `true` must kill
#    `the_lever_ships_off_and_the_explicit_config_turns_it_on` and nothing
#    else -- every other test enables the cache explicitly.
# --------------------------------------------------------------------------

SUITES["canonical-constraint-cache-2144"] = (
    "crates/axeyum-solver/src/incremental.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "canonical_constraint_cache_2144",
        ),
        "canonical-constraint-cache-2144",
    ),
    [
        (
            "a cached unsat set answers only a SUPERSET live set",
            "                if accept(&entry.result) && sorted_is_subset(&entry.key, key) {",
            "                if accept(&entry.result) {",
        ),
        (
            "the shipped default is off",
            "pub const DEFAULT_CANONICAL_CACHE: bool = false;",
            "pub const DEFAULT_CANONICAL_CACHE: bool = true;",
            "crates/axeyum-solver/src/backend.rs",
        ),
    ],
)

SUITES["dt-nested-field-2128"] = (
    "crates/axeyum-solver/src/datatype_native.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nested_field_tests"),
        "dt-nested-field-2128",
    ),
    [
        (
            # COST guard: deleting it builds children for a cyclic closure that
            # can never be exact. No verdict moves, so the test that must die is
            # the one that COUNTS them.
            "the materialiser skips a CYCLIC field closure",
            "        if datatype_field_closure_is_cyclic(arena, dt) {",
            "        if false && datatype_field_closure_is_cyclic(arena, dt) {",
        ),
        (
            # SOUNDNESS guard: the budget alone is not the property. Without the
            # RECURSIVE check a datatype-typed field counts as exact whenever
            # any budget remains, so a cyclic closure is called exact -- which
            # is the ADR-1920 antecedent-weakening shape.
            #
            # NOTE ON THE MUTANT'S SHAPE, because the obvious one is not usable.
            # Deleting the `depth > 0 &&` conjunct instead makes the predicate
            # DIVERGE on a cyclic datatype: measured 2026-09-16, that mutant
            # reported `INCONSISTENT -- 1 test binaries started but 0 reported a
            # result`, i.e. it took the binary down rather than failing a test.
            # A crash is a kill in the crudest sense and it names nothing, so
            # the mutant used here keeps the budget and drops the RECURSION,
            # which terminates and is wrong.
            "the exactness predicate recurses into the nested field",
            "                depth > 0 && datatype_expansion_is_exact_to_depth(arena, *inner, depth - 1)",
            "                depth > 0",
        ),
    ],
)


SUITES["fp-width-guard"] = (
    "crates/axeyum-fp/src/lib.rs",
    Cargo(("-p", "axeyum-fp", "--test", "width_guard"), "fp-width-guard"),
    [
        (
            "the >128-bit width guard exists at all",
            "        if self.width() > 128 {",
            "        if self.width() > 100_000 {",
        ),
        (
            "128 itself is representable (the boundary, not the guard)",
            "        if self.width() > 128 {",
            "        if self.width() >= 128 {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nra-monomial-bound-cert` — an independent re-validator for a route that
# ships `unsat`.
#
# This module had a REAL soundness hole on 2026-08-20: the producer
# distinguished `M < k` from `M <= k` (the second is refuted only by the
# strictly stronger `M > k`) and the certificate recorded only the constant, so
# `check_monomial_bound_refutation` returned `true` for a certificate refuting
# `a >= 1 and b >= 1 and a*b <= 1` — satisfiable at a = b = 1. No wrong `unsat`
# shipped, because the producer declines that query; but the independent
# re-validator, whose entire job is to catch a producer that is wrong, would
# have accepted a forged refutation of a SAT query.
#
# The guards below are the fix and its neighbours. They were mutation-checked by
# hand when they landed, in a commit message — which is not a gate, and a guard
# that rots back to survivable would be found by nobody. That is what this entry
# is for. Note what it still cannot do: mutation deletes guards that EXIST, and
# the hole above was a guard that was never written, in a certificate field that
# did not exist. See CLAUDE.md.
# --------------------------------------------------------------------------

SUITES["nra-monomial-bound-cert"] = (
    "crates/axeyum-solver/src/nra_monomial_bound_cert.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nra_monomial_bound_cert"),
        "nra-monomial-bound-cert",
    ),
    [
        (
            # THE 2026-08-20 HOLE. `M <= k` needs `M > k`; accepting `M >= k`
            # certifies a satisfiable query.
            "a non-strict atom may be refuted by a non-strict bound",
            "            claimed == derived && claimed > against",
            "            claimed == derived && claimed >= against",
        ),
        (
            "the carried bound must be the one the arithmetic re-derives",
            "            let derived = if any_unbounded { zero } else { product };\n            claimed == derived && claimed >= against",
            "            let derived = if any_unbounded { zero } else { product };\n            let _ = derived;\n            claimed >= against",
        ),
        (
            # `x^2 >= 0` for every real x, but an ODD power of an unbounded
            # variable is unbounded below and the refutation is false.
            "an unbounded factor needs an even exponent",
            "            if exp % 2 != 0 {\n                return false;\n            }",
            "            if false {\n                return false;\n            }",
        ),
        (
            # Multiplying bounds is monotone only on the nonnegative orthant:
            # (-2)*(-3) = 6 is not a lower bound for a*b.
            "a negative lower bound may not be multiplied",
            "        if value < zero {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            "the refuted atom's COMPARISON must match the query's",
            "        let kind_ok = refuted.kind() == certificate.refuted_kind;",
            "        let kind_ok = true;",
        ),
        (
            "the refuted atom's CONSTANT must match the query's",
            "        if kind_ok && constant_ok {",
            "        if kind_ok {",
        ),
        (
            "the query must actually state the atom being refuted",
            "    if !atom_matches {\n        return false;\n    }",
            "    if false {\n        return false;\n    }",
        ),
        (
            "a carried per-variable bound must be the query's own",
            "        Some(w) => rat(*w).is_some_and(|value| bounds.lower.get(name) == Some(&value)),",
            "        Some(w) => rat(*w).is_some(),",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nia-order-lemmas` — ADR-2136's two new nonlinear lemma classes.
#
# Every lemma this pass emits is claimed VALID over the integers: true in every
# model of the original query, so adding it can only shrink the relaxation and
# an `unsat` still transfers. A sign-case error breaks that claim silently --
# the lemma still type-checks, still has the right shape, and still looks like
# a cut. What it does is remove the query's real models, which surfaces as a
# SATISFIABLE system returning `unsat`.
#
# Two mutations, one per class, each removing exactly one sign distinction:
#
#   * the order lemma's conclusion direction, which the sign of the shared
#     factor decides (`c > 0 ∧ ac ≥ bc → a ≥ b` versus `c < 0 ∧ ac ≥ bc → a ≤ b`);
#   * the SIGN-PINNING half of the monotonicity `gt` hypothesis
#     (`nla_monotone_lemmas.cpp:66-68`), without which the hypothesis admits a
#     factor of the opposite sign and unbounded magnitude.
#
# Neither is expected to kill exactly one test, and that is the honest outcome
# rather than a shortfall: a sign flip here IS a wrong-verdict bug, so every
# test that checks validity should die on it. A mutation narrow enough to kill
# only one would have to be narrow enough that the schema tests could not see
# it, which would be a statement about the schema tests rather than about the
# lemma. The kill SETS are recorded in
# `bench-results/nia-order-lemmas-20260916/README.md`; what matters there is
# that the soundness-negative fixture is in both of them, and that the two sets
# are different.
# --------------------------------------------------------------------------

SUITES["nia-order-lemmas"] = (
    "crates/axeyum-solver/src/nia_linearize.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nia_linearize"),
        "nia-order-lemmas",
    ),
    [
        (
            # `c > 0 ∧ ac ≥ bc → a ≥ b` becomes `→ a ≤ b`, and the sibling with
            # `c < 0` flips with it. The lemma is still well-formed and still
            # only emitted at a model that violates it; it is simply false.
            "the order lemma's conclusion follows the SIGN of the shared factor",
            "    let conclude_a_ge_b = (ac.value > bc.value) == c_positive;",
            "    let conclude_a_ge_b = (ac.value > bc.value) != c_positive;",
        ),
        (
            # Drops the `x ≤ 0` half of the `x_val < 0` interval hypothesis by
            # making both halves the same literal, leaving `x ≥ x_val` alone --
            # which a factor of the opposite sign and unbounded magnitude
            # satisfies, and there the conclusion is false.
            "the monotonicity `gt` hypothesis must PIN THE SIGN, not only the magnitude",
            "            arena.int_le(x, zero).map_err(err)?,\n            arena.int_ge(x, x_const).map_err(err)?,",
            "            arena.int_ge(x, x_const).map_err(err)?,\n            arena.int_ge(x, x_const).map_err(err)?,",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nia-refine-share` — ADR-2148: "emit the lemmas" and "widen the slice" are
# two levers, not one.
#
# ADR-2136's single lever widened `RefinementSetup::refine`, and `refine`
# decided BOTH whether the refinement loop iterates past a spurious model AND
# how much of the caller's remaining budget it may spend. Arming the lemma
# pass, which needs the first, silently bought the second, and the three
# `unsat -> unknown` losses in that A/B were a later ladder route starved of
# the slice. `refinement_setup` now computes the two independently, and each
# of the three couplings that would quietly re-fuse them is a mutation here:
#
#   * the grant reading the lemma lever again -- the ADR-2136 coupling,
#     restored verbatim;
#   * the share lever buying iteration -- the opposite coupling, which would
#     make a wider slice on a query with nothing to cut a pure budget tax;
#   * the share lever falling through to the hang guard -- an inert lever,
#     whose A/B would report a perfect zero that reads like "no effect".
#
# Each is expected to kill its own named test and not the others'. The
# lemma-count test (`the_lemma_count_is_unchanged_by_the_share`) is expected
# to SURVIVE the first mutation: on a query that decides inside the hang
# guard the wider slice changes nothing observable, which is exactly why the
# grant test asserts the setup and not the verdict.
# --------------------------------------------------------------------------

SUITES["nia-refine-share"] = (
    "crates/axeyum-solver/src/nia_linearize.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nia_linearize"),
        "nia-refine-share",
    ),
    [
        (
            "the slice grant must not read the lemma lever (ADR-2136's coupling, restored)",
            "        grant: slice_grant(has_envelopes, has_products, arms.refine_share),",
            "        grant: slice_grant(\n            has_envelopes || (arms.order_lemmas.armed() && has_products),\n            has_products,\n            arms.refine_share,\n        ),",
        ),
        (
            "the share lever must not buy iteration",
            "        refine: has_envelopes || (arms.order_lemmas.armed() && has_products),",
            "        refine: has_envelopes || (arms.order_lemmas.armed() && has_products) || arms.refine_share > 0,",
        ),
        (
            "the share lever must draw a real slice, not fall through to the hang guard",
            "            SliceGrant::ProductShare(share) => Some(share),",
            "            SliceGrant::ProductShare(_) => None,",
        ),
    ],
)


# --------------------------------------------------------------------------
# `array-bv-abstraction-walk` — the SIXTH time a term-DAG walk here recursed as
# a tree.
#
# `contains_quantifier` (9.8e9 calls), `lower_derived_bv` (2.24e9),
# `collect_enumerable_symbols_rec` (1.28e10), `collect_nested_registrations`,
# `certify.rs`, and now `abstract_term`. A shared subterm is re-explored once
# per path, so cost is exponential in sharing while the node count stays small.
# On `QF_FP/solver__fp__fp_misc.smt2` — a query with no arrays in it at all —
# the walk made 4,194,309 visits over 5,762 reachable nodes and did not finish
# inside 125 s; memoized it makes 4,365.
#
# Registered because a memo is invisible when it works. Nothing about a correct
# result says whether it was reached once or a million times, so a regression
# here shows up only as "slow", which is exactly how this one survived: it was
# recorded as a proof-production TIMEOUT and read as a budget problem.
#
# The two guards are a pair, and the pairing is the point: the memo makes the
# walk linear, and the budget makes a DEFEATED memo fail fast instead of
# hanging. Each is deleted separately below and each kills its own test.
# --------------------------------------------------------------------------

SUITES["array-bv-abstraction-walk"] = (
    "crates/axeyum-solver/src/array_bv_abs.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "array_bv_abs"),
        "array-bv-abstraction-walk",
    ),
    [
        (
            "the memo that makes the walk linear in the DAG",
            "        if let Some(&cached) = self.memo.get(&term) {\n            return cached;\n        }",
            "        if let Some(&cached) = self.memo.get(&term) {\n            let _ = cached;\n        }",
        ),
        (
            "the visit budget that turns a defeated memo into a decline",
            "        if self.visits > self.visit_budget {\n            return None;\n        }",
            "        if false {\n            return None;\n        }",
        ),
    ],
)


# --------------------------------------------------------------------------
# `solver-memory-budget` — a config field that was SET BUT NEVER READ.
#
# `SolverConfig::memory_limit_mb` had exactly one read in the workspace, under
# `#[cfg(feature = "z3")]`, so on the default pure-Rust build — the shipped
# product — setting it did nothing and nothing said so.  A live caller
# (`axeyum-verify`'s `tock_log2_external`) set a 2 GB cap on a non-z3 build.
#
# The guards below are the two mechanisms and the three probe sites.  Note what
# this entry can and cannot show, since the distinction has cost this repository
# real work: mutation deletes guards that EXIST.  It says nothing about the
# routes that still have no probe at all (simplex mid-solve, string search
# mid-solve), which `crate::memory_budget` documents rather than hides.
# --------------------------------------------------------------------------

SUITES["solver-memory-budget"] = (
    "crates/axeyum-solver/src/sat_bv_backend.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "memory_budget"),
        "solver-memory-budget",
    ),
    [
        (
            # Mechanism 1: megabytes -> clause ceiling, before lowering.
            "the pre-lowering clause ceiling derived from megabytes",
            "    if let Some(budget) = MemoryBudget::from_config(config)\n        && estimated_clauses > budget.clause_ceiling()\n    {",
            "    if false\n        && let Some(budget) = MemoryBudget::from_config(config)\n        && estimated_clauses > budget.clause_ceiling()\n    {",
        ),
        (
            # Mechanism 2, boundary 1 of 3.
            "the resident-set probe at backend entry",
            '            && let Some(reason) = budget.exceeded("backend entry")',
            '            && let Some(reason) = budget.exceeded("backend entry").filter(|_| false)',
        ),
        (
            # Mechanism 2, boundary 2 of 3.
            "the resident-set probe after bit-vector lowering",
            '            && let Some(reason) = budget.exceeded("after bit-vector lowering")',
            '            && let Some(reason) = budget.exceeded("after bit-vector lowering").filter(|_| false)',
        ),
        (
            # Mechanism 2, boundary 3 of 3.
            "the resident-set probe before the SAT search",
            '        && let Some(reason) = budget.exceeded("before SAT search")',
            '        && let Some(reason) = budget.exceeded("before SAT search").filter(|_| false)',
        ),
        (
            # The exact clause count, not the ~8x over-estimate, after encoding.
            "the post-encoding clause ceiling on the REAL clause count",
            "    if let Some(budget) = MemoryBudget::from_config(config)\n        && clauses > budget.clause_ceiling()\n    {",
            "    if false\n        && let Some(budget) = MemoryBudget::from_config(config)\n        && clauses > budget.clause_ceiling()\n    {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `ir-bv-nego-width` — a width guard that was MISSING, not weak.
#
# `TermArena::bv_nego` built the signed minimum as `1u128 << (w - 1)` while legal
# widths run to `MAX_BV_WIDTH = 65536`.  Rust masks a shift amount mod 128, so
# `w = 129` produced `1` in **release** — a silently wrong term, `x == 1` where
# `x == 2^128` was meant — and a panic in debug.  The sibling `bv_umulo` had
# handled the wide case since it was written; `bv_nego` never did.
#
# It survived because the exhaustive overflow-predicate sweep loops
# `for w in 1..=4` and the one wide test in the suite covered `bv_umulo` only.
# Registered so the asymmetry cannot come back: the first mutation removes the
# wide branch, the second moves the boundary onto 128 itself.
# --------------------------------------------------------------------------

SUITES["ir-bv-nego-width"] = (
    "crates/axeyum-ir/src/arena.rs",
    Cargo(("-p", "axeyum-ir", "--test", "ir"), "ir-bv-nego-width"),
    [
        (
            "the >128-bit signed-minimum branch exists at all",
            "        let min = if w > 128 {",
            "        let min = if false {",
        ),
        (
            "128 itself stays on the narrow path (the boundary, not the guard)",
            "        let min = if w > 128 {",
            "        let min = if w >= 128 {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `cnf-pass-work-meter` — the meter/budget pair both occurrence-list passes
# share.  Every number the 2026-09-08 subsumption measurement is stated in comes
# out of this type, so a guard here that cannot fail makes that measurement
# unfalsifiable rather than merely unchecked.
# --------------------------------------------------------------------------

SUITES["cnf-pass-work-meter"] = (
    "crates/axeyum-cnf/src/pass_work.rs",
    Cargo(("-p", "axeyum-cnf", "--lib", "pass_work"), "cnf-pass-work-meter"),
    [
        (
            # Setup inside the meter, not before it: an admission test reads
            # this number and would otherwise compare a budget against a cost
            # it had excluded.
            "the setup cost is charged before the pass does anything",
            "            spent: setup,",
            "            spent: 0,",
        ),
        (
            # The stop reason is latched by the check, so a pass cannot break
            # out of its loop without recording WHY it stopped.
            "must_stop latches the reason it fired",
            "        if self.spent >= self.limit {\n            self.exhausted = true;",
            "        if self.spent >= self.limit {",
        ),
        (
            # Compaction waits for half the list to die; without the threshold
            # it rewrites every list on every scan.
            "compaction's half-dead threshold",
            "    if live_count * 2 > before {\n        return false; // fewer than half the entries are dead\n    }",
            "    if false {\n        return false; // fewer than half the entries are dead\n    }",
        ),
        (
            # The rewrite is charged: a "free" optimisation the meter cannot
            # see is one nobody can price.
            "the compaction rewrite is charged to the meter",
            "    list.retain(|&id| live(id));\n    work.charge(before as u64);",
            "    list.retain(|&id| live(id));",
        ),
        (
            # Dead entries are a SUBSET of the spend, not an addition to it, or
            # `dead / spent` stops being a fraction of the same denominator.
            "counting a dead entry does not also charge it",
            "    pub const fn charge_dead(&mut self, count: u64) {\n        self.dead_entries = self.dead_entries.saturating_add(count);",
            "    pub const fn charge_dead(&mut self, count: u64) {\n        self.spent = self.spent.saturating_add(count);\n        self.dead_entries = self.dead_entries.saturating_add(count);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `cnf-subsume-work-meter` — subsumption's meter, budget, and the invariant
# that it cannot produce a dead occurrence entry.
#
# The first mutation is the one the sibling BVE lane got wrong first: its
# scan-charge guard asserted `work_spent > setup` and the mutant SURVIVED,
# because unrelated charges satisfied the inequality.  The guard here is an
# exact equality on a two-clause fixture, so deleting any single charge moves
# the number.
# --------------------------------------------------------------------------

SUITES["cnf-subsume-work-meter"] = (
    "crates/axeyum-cnf/src/simplify.rs",
    Cargo(("-p", "axeyum-cnf", "--lib", "simplify"), "cnf-subsume-work-meter"),
    [
        (
            "one step per occurrence entry examined",
            "                work.charge(1);\n                if d_id == ci {",
            "                if d_id == ci {",
        ),
        (
            "the subset test's literal walk is charged",
            "                work.charge(d.lits.len() as u64);\n                *checks += 1;",
            "                *checks += 1;",
        ),
        (
            "marking and unmarking the candidate is charged",
            "    work.charge(2 * c_len as u64);",
            "    work.charge(0);",
        ),
        (
            "each round's occurrence-list rebuild is charged",
            "    work.charge((total_lits + lit_slots) as u64);",
            "    work.charge(0);",
        ),
        (
            # The budget check between candidates. Without it the pass runs to
            # its own fixpoint and `work_exhausted` is never set.
            "the work budget stops the candidate loop",
            "        if work.must_stop() {\n            break;\n        }\n        if clauses[ci].is_none() {",
            "        if clauses[ci].is_none() {",
        ),
        (
            # `work_at_last_progress` is what prices every candidate budget from
            # one sweep; a missed progress note truncates the pass early.
            "progress is noted when a clause is subsumed",
            "                stats.clauses_subsumed += 1;\n                work.note_progress();",
            "                stats.clauses_subsumed += 1;",
        ),
        (
            # The counting path itself. The pass-level assignment
            # (`stats.dead_occurrence_entries = work.dead_entries()`) is NOT
            # listed: it is not independently distinguishable, because this pass
            # cannot produce a nonzero value for any input, so `= 0` passes
            # every test that could exist. That impossibility is the finding;
            # what IS testable is that the counter fires when a dead entry is
            # planted, which is what makes the invariant test non-vacuous.
            "a dead occurrence entry is counted when one is reachable",
            "                    work.charge_dead(1);",
            "                    work.charge_dead(0);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `cnf-bve-compaction` — the dead-entry counter and the occurrence-list
# compaction in BVE, which is where the lists actually do go stale.
#
# The counter is what bounds compaction's value at 0.10 % of BVE's scan on the
# pinned parity list.  Without it that ceiling is an argument.
# --------------------------------------------------------------------------

SUITES["cnf-bve-compaction"] = (
    "crates/axeyum-cnf/src/bve.rs",
    Cargo(("-p", "axeyum-cnf", "--lib", "bve"), "cnf-bve-compaction"),
    [
        (
            "dead occurrence entries are counted in live_ids",
            "        self.work.charge_dead((entries - ids.len()) as u64);",
            "        self.work.charge_dead(0);",
        ),
        (
            "compaction runs at all",
            "        if self.compact {",
            "        if false {",
        ),
        (
            "the occurrence scan is charged",
            "        self.work.charge(entries as u64);",
            "        self.work.charge(0);",
        ),
        (
            "the work budget stops the elimination queue",
            "        if elim.work.must_stop() {\n            break;\n        }",
            "        if false {\n            break;\n        }",
        ),
    ],
)


# --------------------------------------------------------------------------
# `solver-occurrence-pass-admission` — the shared admission decision and the
# wiring of its grant into each pass.
#
# The wiring mutation is not hypothetical: with the decision inline at the call
# site, computing a budget correctly and then handing the pass its DEFAULT
# options compiled, ran, produced identical verdicts, and survived the whole
# `--lib --features full` sweep next door.  `run_bve` and `run_subsume` exist as
# named functions so a test can reach the wiring at all.
#
# THE SUITE SPANS TWO CRATES, which is why the first two mutations carry an
# explicit target.  `a083163f1` moved `run_bve`/`run_subsume` down into
# `axeyum-cnf::inprocess` and left `sat_bv_backend` a call site of the one
# inprocessing pipeline; the DECISION (the admission policy, the slice cap, the
# lever) stayed behind.  The two tests that kill the wiring mutations did not
# move either — `the_granted_budget_reaches_the_pass` and
# `the_granted_subsume_budget_reaches_the_pass` are still in
# `sat_bv_backend`'s test module — so the runner below is still the right one
# and only the FILE each mutation edits has changed.
#
# ADR-1990 tried the obvious tidier alternative first, a separate
# `cnf-occurrence-pass-wiring` suite running `-p axeyum-cnf --lib inprocess`,
# and MEASURED both mutations SURVIVING there: every grant in `inprocess.rs`'s
# own tests is `u64::MAX`, so "budgeted with infinity" and "unbudgeted" are the
# same run and no test in that crate can tell them apart. Do not move these two
# mutations to the crate their code lives in without moving a test that grants a
# FINITE budget along with them.
# --------------------------------------------------------------------------

SUITES["solver-occurrence-pass-admission"] = (
    "crates/axeyum-solver/src/sat_bv_backend.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "sat_bv_backend::tests",
            "--",
            "--test-threads=4",
        ),
        "solver-occurrence-pass-admission",
    ),
    [
        (
            "the granted budget reaches subsumption",
            "            SubsumeOptions {\n                work_budget: Some(work_budget),\n            },",
            "            SubsumeOptions::DEFAULT,",
            "crates/axeyum-cnf/src/inprocess.rs",
        ),
        (
            "the granted budget reaches BVE",
            "            BveOptions {\n                work_budget: Some(work_budget),",
            "            BveOptions {\n                work_budget: None,",
            "crates/axeyum-cnf/src/inprocess.rs",
        ),
        (
            # The accumulate-and-delay gate, which is the only thing that can
            # refuse a pass outright. Without the init cost it never fires.
            "the accumulate-and-delay gate is armed",
            "        .with_init_cost(admission.min_recovery_multiple);",
            "        .with_init_cost(0);",
        ),
        (
            # The slice cap is what makes the gate reachable for a one-shot
            # pre-search round at all.
            "the remaining slice caps the reference window",
            "            size_allowance.min(remaining_ms.saturating_mul(admission.steps_per_millisecond))",
            "            size_allowance",
        ),
        (
            "an unparseable lever keeps the shipped constant",
            "        Some(v) => v.parse::<u64>().map_or(default, |n| n.max(1)),",
            "        Some(v) => v.parse::<u64>().unwrap_or(1),",
        ),
    ],
)


# --------------------------------------------------------------------------
# `mutation-controls` — the harness applied to itself.  The table lives in the
# sibling module: an anchor stored in the file it mutates matches twice and the
# harness rightly refuses it (`AMBIGUOUS ANCHOR`).
# --------------------------------------------------------------------------

_SELF = importlib.util.spec_from_file_location(
    "mutation_controls_self", Path(__file__).with_name("mutation_controls_self.py")
)
assert _SELF is not None and _SELF.loader is not None
_SELF_TABLE = importlib.util.module_from_spec(_SELF)
_SELF.loader.exec_module(_SELF_TABLE)

SUITES["mutation-controls"] = (
    _SELF_TABLE.SUBJECT,
    _SELF_TABLE.CONTROLS,
    _SELF_TABLE.MUTATIONS,
)


# --------------------------------------------------------------------------
# `kernel-suite-partition` -- the push-time / real-Lean split of the kernel's
# integration suites.  Its guards are what make the split safe: a real-Lean
# suite that no gate owns must fail HERE, because the alternative is a suite the
# hook stopped running and nothing else picked up.
# --------------------------------------------------------------------------

SUITES["kernel-suite-partition"] = (
    "scripts/check-kernel-suites.sh",
    "scripts.tests.test_check_kernel_suites",
    [
        (
            "discovery found (nearly) nothing",
            'if [ "$all_count" -lt 2 ]; then',
            "if false; then",
        ),
        (
            "the real-Lean gate's table is unreadable",
            'if [ "$gate_count" -eq 0 ] && [ "$lean_count" -gt 0 ]; then',
            "if false; then",
        ),
        (
            "a real-Lean suite no gate owns",
            "  if ! printf '%s\\n' \"$gate_suites\" | grep -qxF \"$suite\"; then",
            "  if false; then",
        ),
        (
            "the gate names a suite that no longer exists",
            '  if [ ! -f "$TESTS_DIR/$suite.rs" ]; then',
            "  if false; then",
        ),
        (
            "the gate names a suite that needs no Lean (both halves)",
            "  if ! printf '%s\\n' \"$lean_suites\" | grep -qxF \"$suite\"; then",
            "  if false; then",
        ),
        (
            "a suite that resolves its own `lean` instead of the probe",
            '  grep -qF "$PROBE_MARKER" "$file" && continue',
            "  continue",
        ),
        (
            "a real-Lean suite that hand-writes its check count",
            "  grep -q 'report_checked' \"$file\" && continue",
            "  continue",
        ),
        (
            "a split with nothing left to run at push time",
            'if [ "$push_count" -eq 0 ]; then',
            "if false; then",
        ),
        (
            "a suite that ran ZERO tests",
            '  if [ "$ran" -lt 1 ]; then',
            "  if false; then",
        ),
        (
            "the run itself was red",
            'if [ "$status" -ne 0 ]; then\n  printf \'%s\\n\' "$out" | tail -60 >&2',
            'if false; then\n  printf \'%s\\n\' "$out" | tail -60 >&2',
        ),
    ],
)


# The agent-episode gate (docs/python-2026-08/03-agentic-layer.md, slice A1).
#
# An episode is the ONLY thing separating "a model ran" from "a model proved
# something", so a rule in it that cannot fail is worse than no rule: it
# manufactures unfalsifiable claims at the speed of the loop. Eighteen guards,
# every one with a nonempty killed-set and no two sharing a member -- so each
# guard is uniquely identified by which tests die and none can be deleted while
# the suite stays green. (Some killed-sets have more than one member: the schema
# guard is exercised by five documents, and three v1 rules are exercised on a v2
# document as well, which is the control that a NEW SCHEMA VERSION did not turn
# an old rule off.) Two are worth naming here because they are the ones
# a reader would assume are covered by something else:
#
#   `ledger-writes-must-be-zero` overlaps the schema's `maximum: 0`, so the test
#   asserts the RULE NAME rather than the exit status. Delete the rule and the
#   document still fails -- on `schema` -- and a status-only test would survive.
#
#   `no-episodes-is-not-a-pass` is the audited defect itself (40 of 162 checker
#   runs exiting 0 on completion alone, CLAUDE.md 2026-08-15). Removing it makes
#   `check-agent-episode.py <nothing>` exit 0.
SUITES["agent-episode"] = (
    "scripts/check-agent-episode.py",
    "scripts.tests.test_check_agent_episode",
    [
        (
            "schema violations are reported",
            "    for message in validate(document, schema, schema):",
            "    for message in []:",
        ),
        (
            "--require-ancestor actually fails",
            '                fail("git-commit-ancestor", f"{commit} {reason}")',
            "                pass",
        ),
        (
            "frontier digest must match the saved frontier",
            "            if actual is not None and actual != claimed:",
            "            if False:",
        ),
        (
            "the saved frontier must re-verify against the live ledger",
            "            if not ok:",
            "            if False:",
        ),
        (
            "a web snapshot's bytes must hash to what it claims",
            '        if digest != snapshot.get("sha256"):',
            "        if False:",
        ),
        (
            "ledger_writes must be zero",
            "    if writes != 0:",
            "    if False:",
        ),
        (
            "a held-out id anywhere in the document is a violation",
            "        if value in held:",
            "        if False:",
        ),
        (
            "proved requires a checker that exited zero",
            "        if status != 0:",
            "        if False:",
        ),
        (
            "proved requires a named checker command",
            "        if not (isinstance(command, str) and command.strip()):",
            "        if False:",
        ),
        (
            "a proposal's bytes must hash to what it claims",
            '        if digest != proposal.get("sha256"):',
            "        if False:",
        ),
        (
            "a run that called nothing is not a clean decline",
            "    if not calls:",
            "    if False:",
        ),
        (
            "the selected fact must exist in the ledger",
            "    if fact_id not in fact_ids:",
            "    if False:",
        ),
        (
            "checking zero episodes is not a pass",
            "    if checked == 0:",
            "    if False:",
        ),
        (
            "an empty fact ledger is an error, not a pass",
            "    if not fact_ids:",
            "    if False:",
        ),
        (
            "an unreadable nursery is an error, not an empty held-out set",
            '        print(f"EPISODE_ERROR|held-out-population|{error}", file=sys.stderr)\n        return 2',
            "        held = set()",
        ),
        # Slice A4. Rule 11 is TWO guards under one rule name and the split is
        # deliberate: "a producer nobody re-validated" and "a checker that ran
        # against nothing" are different defects, and one guard covering both
        # would be deletable in half while a status-only test stayed green.
        (
            "proved requires a tool call that actually dispatched",
            "        if not checked_calls:",
            "        if False:",
        ),
        (
            "proved requires a checker run that exited zero",
            "        if not passing_runs:",
            "        if False:",
        ),
        # The version dispatch itself. Falling back to v1 for an unknown version
        # is the failure mode a new schema version invites: the document is
        # still CHECKED, so nothing looks wrong, and it is checked against
        # constraints nobody wrote for it.
        (
            "an unknown schema version is refused, not checked against v1",
            "        schema = schemas.get(declared) if isinstance(declared, int) else None",
            "        schema = schemas.get(declared) or schemas[1]",
        ),
    ],
)


# The tactic catalog (docs/python-2026-08/04-tactic-catalog.md, slice A3).
#
# The catalog is what a plan resolves against, so a rule in it that cannot fail
# lets the agent name a strategy the code does not have. Thirteen guards,
# thirteen tests, one each. Three are worth naming:
#
#   `precondition-shapes` and `reach-empty` are the doc-228 finding as a gate:
#   a catalog whose entries each match one goal shape is a dispatch table, and a
#   tactic with no measured accepted or declined goal is a name. Neither can be
#   caught by validating fields; both are census properties of the whole file.
#
#   The two technique-RESOLUTION anchors are gone (ADR-0553). They covered a
#   pin against `../math-education` and a stat of its `graph/techniques/*.md`,
#   both removed with the coupling; their hermetic fixture existed because the
#   live sibling is not beside a scratch copy, which was the right fix for the
#   wrong problem -- the guard should not have reached outside the checkout at
#   all. What replaces them refuses the fields: `uses_technique` takes exactly
#   `id`, and the overlay may declare no external source.
SUITES["tactic-catalog"] = (
    "scripts/validate-tactic-catalog.py",
    "scripts.tests.test_validate_tactic_catalog",
    [
        (
            "duplicate tactic ids",
            "        if ident in seen:",
            "        if False:",
        ),
        (
            "implemented_by.path must exist",
            "        if source_path is None or not source_path.is_file():",
            "        if False:",
        ),
        (
            "the symbol must be declared in that file",
            "            if re.search(pattern, text) is None:",
            "            if False:",
        ),
        (
            "decline reasons must be that file's own variants",
            "                if reason not in variants:",
            "                if False:",
        ),
        (
            "budget constants must equal the Rust const",
            "                elif consts[name] != value:",
            "                elif False:",
        ),
        (
            "realizes must resolve in the knowledge overlay",
            "        if realizes not in capabilities:",
            "        if False:",
        ),
        (
            "uses_technique takes exactly id -- no source, no revision",
            '    if not isinstance(technique, dict) or set(technique) != {"id"}:',
            "    if False:",
        ),
        (
            "the overlay may declare no external source",
            '        if isinstance(source, dict) and source.get("kind", "").startswith("external"):',
            "        if False:",
        ),
        (
            "residual shape and measure are \"none\" together",
            "        if shape_none != measure_none:",
            "        if False:",
        ),
        (
            "a tactic with zero reach rows",
            "        if rows_accepted + rows_declined == 0:",
            "        if False:",
        ),
        (
            "one precondition shape is a dispatch table",
            "    if len(shapes) < 2:",
            "    if False:",
        ),
        (
            "the tactic kind enum",
            '    if tactic.get("kind") not in TACTIC_KINDS:',
            "    if False:",
        ),
        (
            "the precondition predicate vocabulary",
            '    if kind not in PREDICATES:\n        err(errors, "schema", f"{where}: unknown predicate kind {kind!r}")\n        return',
            "    if kind not in PREDICATES:\n        return",
        ),
    ],
)

# The external-coupling gate (ADR-0553).
#
# This gate exists because the owner's "math-education is reference only" rule
# had NO gate, and by the time anyone looked it had been violated in five places
# at once. A gate born from an ungated guarantee had better not be one itself.
#
# `R1`, `R2` and `R3` each have ONE control asserting every value that guard must
# catch, via `subTest`. Three separate tests per guard would all die together and
# report a shared rejection path as thorough coverage.
#
# The vacuity guards are driven through `vacuity()` rather than `main()` for the
# same reason: routed through `main()` all three fail together, so one mutation
# kills three tests. Extracting the function was what made them separable.
#
# Expected SURVIVORS under these mutations, by design -- they are acceptance
# cases, and deleting a guard makes them pass more easily:
#   test_a_registered_local_key_is_accepted
#   test_a_registered_foreign_import_is_accepted
#   test_a_local_path_containing_two_dots_is_not_rejected
#   test_a_healthy_scan_is_not_a_finding
# They exist to stop the opposite failure: a rule so broad it rejects Mathlib's
# deliberate pin, or every version string in the tree.
# --------------------------------------------------------------------------
# `complex-derivative` — the complex derivative on a disc
# (`crates/axeyum-lean-kernel/src/complex/deriv.rs`, ADR-1642).
#
# Two of these mutants are the ones the lane brief named, adapted to what
# actually landed: the brief asked for "Leibniz with one cross term dropped"
# and "the CR equation with a sign flipped", and neither Leibniz nor
# Cauchy–Riemann landed (ADR-1642 records both obstructions and their size).
# The nearest live subjects are the SUM rule's error identity — which has the
# same "the error of the combination is the combination of the errors" shape a
# dropped cross term breaks — and `hasDerivative_neg`, which is the one landed
# witness whose whole content is a SIGN.
#
# What the first two measure is worth naming, because it is not the tests.
# `complex/ring.rs`'s `ring_law_proof` is a decision procedure that PANICS when
# the two normal forms differ rather than handing the kernel a term to reject,
# so a wrong error identity takes down `build_complex_prelude` and with it every
# test in the module. That is a real guard and it is why the ℂ transcription is
# cheap (ADR-1642, Decision 3), but the kill is a MASS kill and therefore weak
# evidence about any individual test. The third mutant exists because of that:
# it is the one with a predicted killed-set of a named size.
#
# MEASURED 2026-09-05, baseline 66 tests green:
#
#   dropped cross term (sum rule)  killed 63 of 66
#   flipped sign (hasDerivative_neg)   killed 64 of 66
#   InDisc argument order          killed EXACTLY 2, both named:
#                                  `in_disc_unfolds_to_the_distance_from_the_centre`
#                                  and `in_disc_argument_order_is_load_bearing`
#
# The two mass kills differ by one (63 vs 64) and the difference is informative
# rather than noise: the sign mutant additionally kills
# `the_ring_calculus_refuses_a_false_identity`, which builds its own kernel and
# survives the sum mutant. Neither mass kill includes
# `the_ring_calculus_proves_a_true_identity` or
# `steps_table_matches_recorded_extraction`, which touch no prelude build.
#
# A FOURTH mutant was run once and is DELIBERATELY NOT LISTED, because listing
# it would have been a category error rather than a finding. It set
# `hasDerivative_const`'s modulus from `fun _ => 0` to `fun _ => 3` and
# SURVIVED — 66 tests ran, none died. That is correct and no test should be
# written to kill it: a constant's error term is `Equiv`-zero regardless of the
# hypothesis, so EVERY modulus witnesses the spec and the literal `0` carries no
# semantic content at all. It is an arbitrary witness choice, not a guard, and a
# test pinning it would measure the author's typing rather than the mathematics.
# Recorded here so nobody re-adds it as "an uncovered guard".
# --------------------------------------------------------------------------

SUITES["complex-derivative"] = (
    "crates/axeyum-lean-kernel/src/complex/deriv.rs",
    Cargo(
        (
            "--release",
            "-j",
            "4",
            "-p",
            "axeyum-lean-kernel",
            "--lib",
            "complex::complex_tests::",
        ),
        "complex-derivative",
    ),
    [
        (
            "the sum rule's error term keeps BOTH functions' values "
            "(the brief's dropped-cross-term mutant)",
            "            CExpr::add(fy_sym, gy_sym),",
            "            fy_sym,",
        ),
        (
            "hasDerivative_neg negates the DERIVATIVE too "
            "(the brief's flipped-sign mutant)",
            "            CExpr::neg(fpx_sym),",
            "            fpx_sym,",
        ),
        (
            "InDisc measures the point's distance FROM the centre, not the "
            "centre's from the point",
            "    let diff = zsub(d, p, z, c);",
            "    let diff = zsub(d, p, c, z);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `complex-estimates` — the ℂ estimate predicates and the product rule
# (`crates/axeyum-lean-kernel/src/complex/estimates.rs` and
# `crates/axeyum-lean-kernel/src/complex/leibniz.rs`, ADR-1646).
#
# These are the two mutants the lane brief named, and unlike the
# `complex-derivative` suite's pair they are both LIVE subjects: Leibniz landed
# here, so "one cross term dropped" can be applied to the product rule itself
# rather than to the sum rule standing in for it.
#
# MEASURED 2026-09-05, baseline green at 86 tests:
#
#   dropped cross term (Leibniz)   killed 83 of 86
#   un-halved UC modulus           killed 83 of 86
#
# **The two kill sets are IDENTICAL** -- symmetric difference empty, checked
# rather than eyeballed -- and the three survivors are the three tests in the
# module that build no prelude: `steps_table_matches_recorded_extraction`
# (reads the STEPS table only) and the two `the_ring_calculus_*` tests (which
# build their own kernel).
#
# That result CONTRADICTS what this comment predicted before the run, and the
# prediction is left here deleted rather than quietly replaced: the halving
# mutant was expected to carry a NAMED, small killed-set on top of the mass
# kill, because `uniformly_continuous_of_has_derivative_modulus_is_halved`
# pins the index directly and `..._without_halving_is_refused` should INVERT.
# Neither happens. `build_complex_prelude` is shared by every test through one
# `OnceLock` template, so either mutant takes the whole module down BEFORE any
# test reaches its own subject, and the two are indistinguishable by kill set.
# The modulus pair is real evidence about the modulus -- it caught a vacuous
# control during development -- but it is NOT evidence that discriminates
# these two mutants, and a table that reported it as such would be wrong.
#
# A mutation suite over a shared-prelude module can therefore only report
# "the kernel refused something"; to attribute a kill to a subject you need a
# test that builds its OWN kernel, which is what the two surviving
# `the_ring_calculus_*` tests do and what a future targeted control here
# should copy.
#
# COST, also measured and also not what was expected: the dropped-cross-term
# mutant's TEST phase ran ~90 minutes against a 212-second baseline (~25x).
# A wrong ring identity is not a cheap rejection on this carrier -- the kernel
# grinds through the definitional-equality check on a large term for every one
# of the 83 tests that re-runs the poisoned `OnceLock` initialiser. Budget
# hours, not minutes, for this suite, and pin the thread count: the first
# attempt was OOM-killed by `cargo-serialized.sh`'s 24 G ceiling at the default
# thread count, so run it with `RUST_TEST_THREADS=4` in the environment (the
# harness merges os.environ into the cargo child).
# --------------------------------------------------------------------------

SUITES["complex-estimates"] = (
    "crates/axeyum-lean-kernel/src/complex/estimates.rs",
    Cargo(
        (
            "--release",
            "-j",
            "4",
            "-p",
            "axeyum-lean-kernel",
            "--lib",
            "complex::",
        ),
        "complex-estimates",
    ),
    [
        (
            "the product rule's derivative keeps BOTH cross terms "
            "(the brief's dropped-cross-term mutant, on Leibniz itself)",
            "        let sum = zadd(d, p, t1, t2);",
            "        let sum = zadd(d, p, t1, t1);",
            "crates/axeyum-lean-kernel/src/complex/leibniz.rs",
        ),
        (
            "uniformlyContinuous_of_hasDerivative HALVES its accuracy target "
            "(the brief's un-halved-modulus mutant)",
            "        let two = d.num(2);",
            "        let two = d.num(1);",
        ),
    ],
)


SUITES["external-coupling"] = (
    "scripts/check-external-coupling.py",
    "scripts.tests.test_check_external_coupling",
    [
        (
            "R1 the external-declaration vocabulary",
            "        if value in EXTERNAL_VOCABULARY:",
            "        if False:",
        ),
        (
            "R2 a path segment that escapes the checkout",
            "        if DOTDOT.search(value):",
            "        if False:",
        ),
        (
            "R3 a revision pin under an unregistered key",
            "        if HEX40.match(value) and key not in REVISION_KEYS:",
            "        if False:",
        ),
        (
            "R4 source that builds a path out of the checkout",
            "            if needle in code:",
            "            if False:",
        ),
        (
            "vacuity: zero artifacts scanned",
            "    if files == 0:",
            "    if False:",
        ),
        (
            "vacuity: zero strings examined",
            "    if strings == 0:",
            "    if False:",
        ),
        (
            "vacuity: zero scripts scanned",
            "    if script_files == 0:",
            "    if False:",
        ),
        (
            "the exit status depends on the finding",
            "    return 1 if findings else 0",
            "    return 0",
        ),
    ],
)

# --------------------------------------------------------------------------
# `simplex-sparse-tableau` — ADR-2111 made `Tableau` sparse, and the one way a
# sparse tableau can be wrong that a dense one cannot is by LOSING A CELL.
#
# `set_cell` is the single mutation point for a row cell and it now maintains
# FOUR structures at once: `row_nz` (the sorted column index), `row_val` (the
# values, positionally aligned with it), `col_nnz` and `col_rows` (the sorted
# transpose).  Four structures behind one function is exactly the shape where a
# guard stops being load-bearing without anyone noticing, so each of the three
# mutations below removes one of them and the run says which test dies.
#
# The three are deliberately different KINDS of damage:
#
#   * losing a fill-in write is a SOUNDNESS defect — the row becomes weaker than
#     the constraint it represents, and a weaker row is satisfiable where the
#     real one is not, i.e. a wrong `sat`;
#   * leaving a stale entry in the transpose is a CONSISTENCY defect the value
#     arithmetic absorbs (a stale row scales by zero), so only the recount sees
#     it;
#   * appending to the transpose instead of inserting in order is a DETERMINISM
#     defect: every verdict is unchanged and only the ORDER of the exact-rational
#     adds moves, which is precisely the kind of change a verdict-only gate
#     cannot see and which determinism is a public API promise about.
#
# Filtered to `simplex::tests` rather than to one test, so "exactly one died" is
# a claim about a 36-test population and not about a suite of one.
# --------------------------------------------------------------------------

SUITES["simplex-sparse-tableau"] = (
    "crates/axeyum-solver/src/simplex.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "simplex::tests"),
        "simplex-sparse-tableau",
    ),
    [
        (
            # SOUNDNESS: a cell that becomes nonzero is never stored, so every
            # fill-in the pivot writes is silently dropped.
            "the fill-in write that enters a newly-nonzero cell",
            "                self.row_nz[i].insert(at, v);\n"
            "                self.row_val[i].insert(at, value);",
            "                if false {\n"
            "                    self.row_nz[i].insert(at, v);\n"
            "                    self.row_val[i].insert(at, value);\n"
            "                }",
        ),
        (
            # CONSISTENCY: the transpose keeps a row whose cell just went to
            # zero. The values still come out right (a stale row scales by a
            # zero coefficient), so nothing but the recount can see it.
            "the transpose entry removed when a cell goes to zero",
            "                if let Ok(at) = self.col_rows[v].binary_search(&i) {\n"
            "                    self.col_rows[v].remove(at);\n"
            "                }",
            "                if false\n"
            "                    && let Ok(at) = self.col_rows[v].binary_search(&i)\n"
            "                {\n"
            "                    self.col_rows[v].remove(at);\n"
            "                }",
        ),
        (
            # DETERMINISM: the transpose is appended to rather than kept sorted.
            # Every verdict is identical; only the order in which
            # `update_nonbasic` and the pivot walk a column changes.
            "the sorted position the transpose keeps its rows in",
            "                let cat = self.col_rows[v].partition_point(|&r| r < i);\n"
            "                self.col_rows[v].insert(cat, i);",
            "                self.col_rows[v].push(i);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `lra-implied-bound-propagation` -- ADR-2122 propagates a literal into the SAT
# core with an explanation clause, and an explanation is the one artefact here
# whose defect is INVISIBLE to a verdict comparison: a propagation with a bound
# missing from its reason is a clause that is not valid over the reals, and the
# search happily learns it and reports `unsat` on a satisfiable system.
#
# The four mutations remove four different guards, and they are different KINDS
# of damage:
#
#   * dropping a bound from the explanation is a SOUNDNESS defect and it is the
#     one this ADR exists to be checked against -- the propagated literal is
#     still correct, only its justification is short, so nothing but a checker
#     that re-derives the implication can see it;
#   * reading a unit constraint's bound on the WRONG SIDE is a soundness defect
#     of the opposite shape: the bound itself is false of every point the
#     constraint allows, and the propagation it licenses is a wrong one;
#   * losing the attainment flag is a STRICTNESS defect: `sup = 0` then entails
#     `expr < 0`, which is false exactly at the boundary and nowhere else;
#   * dropping the self-explanation guard lets a literal be explained by itself,
#     which is a clause the SAT core cannot use and a dependency cycle nothing
#     downstream checks.
#
# Filtered to `lra_online::tests` rather than to one test, so a kill count is a
# claim about a population (38 tests) and not about a suite of one.
# --------------------------------------------------------------------------

SUITES["lra-implied-bound-propagation"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "lra_online::tests"),
        "lra-implied-bound-propagation",
    ),
    [
        (
            # SOUNDNESS: the explanation loses one atom per bound it uses. A
            # SEED bound's `why` holds exactly one atom, so `skip(1)` drops it
            # entirely and the clause no longer names the bound it rests on.
            # The literal offered is unchanged, so no verdict comparison and no
            # propagation COUNT can see this.
            "one bound dropped from every explanation",
            "        for &atom in &bound.why {",
            "        for &atom in bound.why.iter().skip(1) {",
        ),
        (
            # SOUNDNESS, the other shape: `-x - 3 <= 0` is `x >= -3`, a LOWER
            # bound, because dividing by a negative coefficient flips the
            # relation. Read as an upper bound it is false of every point the
            # constraint allows.
            "the side a negative coefficient puts the unit bound on",
            "    let upper = coeff.checked_cmp(&Rational::zero())? == Ordering::Greater;\n"
            "    let value = c.expr.constant.checked_neg()?.checked_div(coeff)?;",
            "    let upper = true;\n"
            "    let value = c.expr.constant.checked_neg()?.checked_div(coeff)?;",
        ),
        (
            # STRICTNESS: the supremum is reported as ATTAINED even when a
            # strict bound contributed, so `sup = 0` starts entailing
            # `expr < 0`. Wrong exactly at the boundary and nowhere else.
            "the attainment flag a strict bound clears",
            "        if bound.strict {\n            attained = false;\n        }",
            "        if false && bound.strict {\n            attained = false;\n        }",
        ),
        (
            # The guard that stops an ALREADY-ASSIGNED atom being "propagated".
            # Without it the pass offers literals the search has already set,
            # which is not a wrong answer but is a flood of no-op propagations
            # and a count nobody can read.
            #
            # This mutation REPLACED one that SURVIVED. The original fourth
            # guard was a `continue` refusing a literal explained by itself; the
            # run found all 38 tests green without it, so it was decoration --
            # unreachable, because every `why` atom is asserted and the target
            # is not. It is now a `debug_assert!` stating that invariant, which
            # is the thing that was actually true. The finding is recorded in
            # ADR-2122 rather than engineered away.
            "the guard skipping an atom the search has already assigned",
            "                    if self.assigned[atom].is_some() {\n"
            "                        continue;\n"
            "                    }",
            "                    if false && self.assigned[atom].is_some() {\n"
            "                        continue;\n"
            "                    }",
        ),
    ],
)


# `lra-warm-cube-basis` -- ADR-2125 keeps the simplex tableau and basis across
# the offline lazy-SMT loop's cubes, so the only thing that moves between rounds
# is the set of ROW BOUNDS. Every defect this suite watches for is therefore a
# defect of the RECONCILIATION, and the dangerous ones share a shape a verdict
# comparison on a SINGLE query cannot see: the damage is state one cube leaves
# behind for the next, so only a fixture that runs two cubes IN ORDER can tell
# a warm engine from a broken one.
#
#   * NOT UN-TRAILING a bound the new cube does not want is the wrong-`unsat`
#     shape this lever exists to be checked against: the engine then refutes a
#     system carrying a constraint nobody asserted, while a cold solve of the
#     same cube answers `sat`.
#   * SKIPPING the re-assert of a row whose bound CHANGED is that defect from
#     the other side -- the row keeps the previous cube's polarity.
#   * Losing the POSITIONAL alignment between `active` and `live` is a wrong
#     CORE rather than a wrong verdict: multiplier position `i` then names a
#     different atom, and the blocking clause rules out satisfiable assignments.
#   * Not refusing a cube that names an atom the theory cannot represent lets
#     the engine decide a system strictly WEAKER than the cube.
#
# Filtered to `lra_online::tests` rather than to one test, so a kill count is a
# claim about a population and not about a suite of one.
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# `lra-warm-screen` -- ADR-2132 puts a SCREEN in front of ADR-2125's warm basis:
# a file keeps a basis only once it has built `MIN_WARM_CUBE_SCREEN_BUILDS`
# from-scratch tableaux. The screen is pure ROUTING -- it can change which engine
# answers a cube and must never change the answer -- so the defect it can carry
# is not one of the reconciliation defects `lra-warm-cube-basis` watches.
#
# A screen that admits at ZERO builds is `on` wearing the name `screened`.
# Nothing about the verdicts changes, which is precisely why no verdict
# comparison can see it: the whole lane would be a re-run of ADR-2125 reported
# as a new measurement. TWO fixtures see it and both are expected to die --
# one asserts the screen stayed SHUT below the threshold, the other that
# `screened` answers strictly FEWER cubes than `on`. They observe one defect
# from two sides and their kill sets are NESTED rather than disjoint; that is
# said here rather than reported as a coverage number.
#
# Filtered to the ADR-2132 test BINARY, because both fixtures live there: the
# screen's property is that three arms of one lever agree, and asserting that
# needs all three in one process.
# --------------------------------------------------------------------------

SUITES["lra-warm-screen"] = (
    "crates/axeyum-solver/src/dpll_t.rs",
    Cargo(
        (
            "--release",
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "lra_warm_screen_2132",
        ),
        "lra-warm-screen",
    ),
    [
        (
            "the builds threshold the screen opens at",
            "                < MIN_WARM_CUBE_SCREEN_BUILDS",
            "                < 0",
        ),
    ],
)

# --------------------------------------------------------------------------
# `lra-screen-counter` -- the screen reads an ALWAYS-ON count of from-scratch
# tableaux rather than `LazySmtCounters::simplex_cold_builds`, which is armed by
# `--trace` alone.
#
# Moving the bump inside the armed branch is invisible to every verdict and to
# every TRACED measurement; it shows up only on a run with no instrumentation,
# which is every shipped run. A screen that counted only under `--trace` would
# route one way in the A/B and the other way in production, and the A/B would be
# a measurement of a route nobody ships.
#
# The fixture that sees it asserts the UNARMED half FIRST and separately, which
# is why exactly this mutation has somewhere to land.
# --------------------------------------------------------------------------

SUITES["lra-screen-counter"] = (
    "crates/axeyum-solver/src/simplex.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "dpll_t::tests",
        ),
        "lra-screen-counter",
    ),
    [
        (
            "the screen counter's bump on the UNTRACED path",
            "        bump_cold_builds(&probe);\n        return outcome;",
            "        return outcome;",
        ),
    ],
)

SUITES["lra-warm-cube-basis"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "lra_online::tests"),
        "lra-warm-cube-basis",
    ),
    [
        (
            # SOUNDNESS, and the one ADR-2125's criterion 5 names: the bound the
            # PREVIOUS cube imposed is never lifted, so the engine decides the new
            # cube PLUS a constraint the search did not assert. On a satisfiable
            # cube that is a wrong `unsat`.
            "the bound un-trailing a cube that no longer wants a row",
            "            if wanted[row].is_none() && self.row_bounded[row] {",
            "            if false && wanted[row].is_none() && self.row_bounded[row] {",
        ),
        (
            # SOUNDNESS, the mirror image: a row whose bound CHANGED keeps the
            # previous cube's polarity, because the "already carries this bound"
            # fast path is made unconditional.
            "the re-assert of a row whose bound changed",
            "            if self.row_bound[row] == Some((rel, rhs)) {"
            "\n                continue;"
            "\n            }",
            "            if true {"
            "\n                continue;"
            "\n            }",
        ),
        (
            # A wrong CORE rather than a wrong verdict. `live_indices` and
            # `rows_to_core` read a Farkas refutation through the POSITIONAL
            # alignment of `active` with `live`; reversing it makes multiplier
            # position `i` name a different atom. No verdict on a single cube can
            # see this.
            "the positional alignment a Farkas core is read through",
            "        self.active = next;\n        true\n    }",
            "        next.reverse();\n        self.active = next;\n        true\n    }",
        ),
        (
            # The refusal that keeps the engine from deciding a system strictly
            # WEAKER than the cube. An `Unsupported` atom and an equality asserted
            # FALSE both add no constraint, so without this the engine answers
            # about a relaxation and the caller reads it as the cube.
            "the refusal of a cube naming an atom the theory cannot represent",
            "                (AtomKind::Equality { .. }, false)"
            "\n                | (AtomKind::Unsupported | AtomKind::Split { .. }, _) => {"
            "\n                    self.live.clear();"
            "\n                    while let Some(atom) = self.assigned_log.pop() {"
            "\n                        self.assigned[atom] = None;"
            "\n                    }"
            "\n                    return CubeVerdict::Decline;"
            "\n                }",
            "                (AtomKind::Equality { .. }, false)"
            "\n                | (AtomKind::Unsupported | AtomKind::Split { .. }, _) => {}",
        ),
    ],
)


DEMO_SUBJECT = "scripts/tests/fixtures/mutation_demo/subject.py"
DEMO_CONTROL = "scripts/tests/fixtures/mutation_demo/suite_tests.py"

SUITES["self-demo"] = (
    DEMO_SUBJECT,
    "scripts.tests.fixtures.mutation_demo.suite_tests",
    [
        ("a guard a control drives", "    if n < 0:", "    if False:"),
        ("a guard NO control drives", "    if n > 100:", "    if False:"),
        ("a mutation that breaks the parse", "def classify(n: int) -> str:", "def classify(n: int) -> str"),
        (
            # Renaming the CLASS does not work -- `unittest` collects by base
            # class, not by name -- and finding that out is why this demo exists.
            # Dropping the base is the `#![cfg(feature = "full")]` shape: the
            # module still imports, and collects nothing.
            "a mutation that empties collection",
            "class DemoControls(unittest.TestCase):",
            "class DemoControls:",
            DEMO_CONTROL,
        ),
    ],
)

DEMO_EXPECTED = {
    "a guard a control drives": KILLED,
    "a guard NO control drives": SURVIVED,
    "a mutation that breaks the parse": NO_BUILD,
    "a mutation that empties collection": NO_RUN,
}

#: Suites whose point is to produce non-results; excluded from a bare run.
DEMOS = {"self-demo"}


def run_demo() -> int:
    _status, reports = baseline_and_mutants("self-demo")
    observed = {label: report.outcome for label, report in reports}
    wrong = [
        f"{label}: expected {want}, harness said {observed.get(label, '<no report>')}"
        for label, want in DEMO_EXPECTED.items()
        if observed.get(label) != want
    ]
    if wrong:
        print("self-demo: the harness MISCLASSIFIED " + f"{len(wrong)} of {len(DEMO_EXPECTED)}:")
        for line in wrong:
            print(f"    {line}")
        return 1
    print(f"self-demo: all {len(DEMO_EXPECTED)} outcomes named correctly")
    return 0


# --------------------------------------------------------------------------
# `route-trace-completeness` (ADR-2101) — the route-label vocabulary and the
# `partial` field.  Every census in this repository now reads these two
# through `scripts/route_trace_reader.py`, so a guard here that cannot fail
# makes the whole instrument unfalsifiable rather than merely untested — which
# is the exact position ADR-2075 found the prose prefix in.
#
# Each mutation makes ONE PRODUCER emit the WRONG VARIANT and must kill exactly
# one named test.  They are deliberately self-consistent mutations (the wire
# string is changed at its single definition, so `as_str`/`from_wire`/`ALL`
# still agree with each other) — the whole point is that a test deriving its
# population from the authority cannot notice, and only a test pinning the
# EXTERNAL contract can.
# --------------------------------------------------------------------------

SUITES["route-trace-completeness"] = (
    "crates/axeyum-solver/src/route_trace.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "route_trace"),
        "route-trace-completeness",
    ),
    [
        (
            # Kills `every_constant_keeps_the_exact_bytes_it_had_before_the_enum`
            # and nothing else: the round-trip and coverage tests derive from
            # the enum, so they stay green on a self-consistent rename. That is
            # precisely why the byte pin has to exist separately.
            "a front-door label's wire bytes move",
            '    FdParse => "fd:parse",',
            '    FdParse => "fd:parse ",',
        ),
        (
            # Kills `a_dispatch_rung_label_is_deliberately_not_a_route`, the
            # positive control on the negative answer. Without it, `from_wire`
            # could answer `None` for everything and the suite would not care.
            "the probe label stops resolving",
            '    Probe => "probe",',
            '    Probe => "probe-x",',
        ),
        (
            # Kills `a_partial_reading_renders_its_boundary_and_its_open_segment`.
            # The producer still marks the reading partial, still reports an
            # open segment, and still renders valid JSON -- it just forgets
            # WHERE the open segment started, which is the field ADR-2075 says
            # a partial reading is worthless without.
            "a partial reading forgets the boundary it opened at",
            "            in_flight_after: self.last_recorded_route(),",
            "            in_flight_after: None,",
        ),
    ],
)


# --------------------------------------------------------------------------
# `outcome-ledger` (ADR-2102) -- the append-only table three sweep runners
# write and every later lane reads WITHOUT re-deriving.  That is exactly the
# position CLAUDE.md names: at N lanes the ledger IS the product, so a guard
# here that cannot fail does not slow the flywheel, it makes it manufacture
# unfalsifiable claims at full speed.
#
# Each mutation deletes ONE guard and must kill exactly one named test.  All
# three are SILENT failures on the happy path -- the library still writes rows,
# still reads them back, still aggregates -- which is the only kind worth
# mutating here: a loud failure would have been noticed by whoever ran the
# sweep.
# --------------------------------------------------------------------------

SUITES["outcome-ledger"] = (
    "scripts/outcome_ledger.py",
    "scripts.tests.test_outcome_ledger",
    [
        (
            # Kills TWO tests -- `test_an_escaped_field_carries_no_separator`
            # and `test_a_detail_containing_the_separators_survives_the_whole_row`
            # -- and that is REPORTED rather than tuned down to one: the first
            # pins the escape's output and the second the round trip through a
            # real row, and narrowing either to make the count one would weaken
            # a guard to flatter a number.
            # Stop escaping the intra-field separator and a
            # decline detail carrying `|` -- which the ADR-2060 give-up strings
            # routinely do -- splits into two declines that never happened.
            # This is ADR-2020's bug reproduced in a different separator: the
            # census that split on `;` when the field CONTAINED `;` truncated
            # its own largest bucket and nothing failed.
            "the intra-field separator stops being escaped",
            '    LIST_SEP: "\\\\p",\n',
            "",
        ),
        (
            # Kills `test_an_unknown_completeness_row_is_refused_too` and
            # nothing else.  The aggregate still refuses a reading MARKED
            # partial; it stops refusing one that cannot say.  That is the
            # ADR-2075 collapse from the other side -- a capture with no trail
            # line silently counted as a total -- and the `is_partial` test
            # stays green throughout, which is why this needs its own guard.
            "a reading that cannot state its completeness is summed as a total",
            "        r.corpus_path for r in rows if r.is_partial or r.partial_is_unknown",
            "        r.corpus_path for r in rows if r.is_partial",
        ),
        (
            # Kills `test_an_unknown_commit_is_not_reported_as_a_branch` and
            # NOTHING else -- the exactly-one case.
            #
            # The first version of this mutation SURVIVED, and that was the
            # finding rather than a harness problem: `git merge-base
            # --is-ancestor <garbage> main` exits non-zero on its own, so the
            # row was still FLAGGED and all 31 tests stayed green. The guard
            # was real and unfalsifiable at the same time. It became
            # falsifiable when the classification went three-valued: a reader
            # is now told `unknown-commit` instead of being sent to look for a
            # branch that does not exist.
            "an unknown commit is reported as a branch",
            '    code, _ = _git(["cat-file", "-e", f"{sha}^{{commit}}"], repo=repo)\n'
            "    if code != 0:\n"
            "        return SHA_UNKNOWN\n",
            "",
        ),
    ],
)


# --------------------------------------------------------------------------
# `typed-decline-detail` (ADR-2104) — the three previously-free-string
# `DeclineReason` details (`UnsupportedDetail`, `Budget`, `VerifierRejected`)
# are now closed enums with driven producer tests
# (`tests/decline_detail_typed.rs`). A guard that only checks "some decline
# happened" cannot tell "unsupported" from "budget", the exact defect ADR-2101
# counted 44 sites of; this mutation makes ONE producer emit the WRONG named
# variant and must kill exactly the one test that pins THAT variant, proving
# the driven tests check the variant and not merely decline-or-not.
# --------------------------------------------------------------------------

SUITES["typed-decline-detail"] = (
    "crates/axeyum-solver/src/nia_square.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "decline_detail_typed"),
        "typed-decline-detail",
    ),
    [
        (
            # Kills
            # `budget_square_coefficient_guard_exceeded_is_driven_by_an_oversized_coefficient`
            # and nothing else: the other driven tests pin different variants
            # (`Budget::Other`, `UnsupportedDetail::Backend`/`IngestRefusal`)
            # from different producers untouched by this edit, and the
            # accounting test constructs its own variant instances rather than
            # calling this producer.
            "nia-square's coefficient-guard decline reports the wrong Budget variant",
            "            Budget::SquareCoefficientGuardExceeded,",
            "            Budget::NiaRelaxationSliceExpired,",
        ),
    ],
)


# --------------------------------------------------------------------------
# `trail-typed-name-and-features` (ADR-2105) — the two members ADR-2102
# named as remaining work and left the trail's JSON without: a per-attempt
# `name` for the three ADR-2104 typed decline details, and a top-level
# `features`. A guard that only checks "some `name`/`features` member is
# present" cannot tell the CORRECT variant name from any other string; this
# mutation makes `to_json`'s `UnsupportedDetail` arm emit a WRONG hardcoded
# name instead of `detail.name()`, and must kill exactly the one test that
# pins that variant's rendered bytes.
# --------------------------------------------------------------------------

SUITES["trail-typed-name-and-features"] = (
    "crates/axeyum-solver/src/route_trace.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "route_trace"),
        "trail-typed-name-and-features",
    ),
    [
        (
            # Kills `an_unsupported_decline_with_a_message_renders_the_message`
            # and nothing else: the other pinned-literal tests
            # (`every_outcome_variant_renders_its_documented_shape`,
            # `default_to_json_is_unchanged_by_timing_support`,
            # `detail_strings_are_json_escaped`) exercise `Budget`/
            # `VerifierRejected` declines, whose OWN `push_json_string(&mut
            # out, detail.name())` calls are separate match arms this edit
            # does not touch -- `detail.name()` appears three times in
            # `render_json`, once per typed-detail arm, and only the
            # `UnsupportedDetail` arm's copy is anchored here (the preceding
            # `push_json_string(&mut out, "unsupported");` line makes the
            # anchor unique to that arm).
            "to_json's UnsupportedDetail arm emits the wrong name",
            "                        DeclineReason::UnsupportedDetail(detail) => {\n"
            '                            push_json_string(&mut out, "unsupported");\n'
            '                            out.push_str(",\\"name\\":");\n'
            "                            push_json_string(&mut out, detail.name());",
            "                        DeclineReason::UnsupportedDetail(detail) => {\n"
            '                            push_json_string(&mut out, "unsupported");\n'
            '                            out.push_str(",\\"name\\":");\n'
            '                            push_json_string(&mut out, "wrong-name");',
        ),
    ],
)


def check_anchors() -> int:
    """Every registered anchor still matches its subject exactly once.

    Builds nothing and runs no test, so this is cheap enough to be a gate — and
    it catches the rot that actually happens. No gate runs any real mutation
    suite: `scripts/check.sh` and the `justfile` run the harness's OWN controls
    and `self-demo`, so the harness is verified continuously and every SUBJECT
    is verified once, by hand, at commit time. When the source then drifts, the
    anchor stops matching, the mutation reports `NOT APPLIED` — and nobody is
    looking, so a suite can decay to measuring nothing while its commit message
    still claims "each guard killed exactly one test".

    `NOT APPLIED` and `AMBIGUOUS ANCHOR` are both failures here for the reason
    `_apply` gives: an anchor matching twice would be resolved by
    `str.replace(..., 1)` picking whichever came first, and the report could not
    say which guard was deleted.

    This does NOT say the guards still kill anything. That needs the builds.
    It says the suites are still POINTED at real code, which is the difference
    between a stale suite and a green one.
    """
    failed = 0
    for name in sorted(set(SUITES) - DEMOS):
        suite = normalize(name)
        for mutation in suite.mutations:
            target = mutation.target or suite.subject
            path = ROOT / target
            if not path.exists():
                print(f"MISSING SUBJECT {name}: {target}")
                failed += 1
                continue
            text = path.read_text(encoding="utf-8")
            occurrences = text.count(mutation.find)
            if occurrences != 1:
                verdict = "NOT APPLIED" if occurrences == 0 else "AMBIGUOUS ANCHOR"
                print(f"{verdict} {name}: {mutation.label!r} matches {occurrences} places in {target}")
                failed += 1
    total = sum(len(normalize(n).mutations) for n in sorted(set(SUITES) - DEMOS))
    print(f"MUTATION_ANCHORS|suites={len(set(SUITES) - DEMOS)}|anchors={total}|stale={failed}")
    # `stale=` carries the COUNT; the exit status is deliberately clamped to a
    # boolean. Returning `failed` itself would be a gate that cannot fail at
    # exactly 256 stale anchors, because `SystemExit` takes the status mod 256
    # -- the "checker that cannot fail" shape this whole harness exists to
    # prevent (ADR-1990).
    return 1 if failed else 0


# S1 of the trusted-library safety roadmap (ADR-0763). Until S1 this gate could
# not fail on the commonest way a statement goes unwatched: never being pinned.
# Every guard below is mutation-verified because the defect being fixed IS a
# checker that cannot fail, and reproducing it here would be the worst possible
# outcome.
# ADR-1631: the constructed Bernoulli model and the ℚ binomial.
#
# Every mutation below is a KERNEL kill, and that is the finding rather than a
# shortcoming of the suite. `AlgS.OrderedRing.bernoulli_variance`'s proof term
# is written against the iota-reduct of `variance ... 2`, so a wrong right-hand
# side is not a wrong theorem the tests must catch -- it is a term whose
# inferred type no longer matches its declared one, and `build_rat_prelude`
# returns `Err`. The whole registered suite then dies at `prelude()`, which is
# why the kill counts are the suite size rather than one.
#
# `p*p` is the mutation that matters, because it is the one a reader would
# expect the `q = 1/2` instance to catch and it does NOT: `q(1-q)` and `q*q`
# are both `1/4` there. The `1/3` instance in `binomial_s_tests.rs` is what
# separates them (`2/9` against `1/9`), and it would be the killer if the
# mutation were ever made in a form the kernel accepted.
SUITES["bernoulli-binomial-model"] = (
    "crates/axeyum-lean-kernel/src/rat_prelude/binomial_s.rs",
    Cargo(
        ("--release", "-p", "axeyum-lean-kernel", "--lib", "rat_prelude::binomial"),
        "bernoulli-binomial-model",
    ),
    [
        (
            "the Bernoulli variance is q(1-q), not q*q",
            "let qu = rmul(d, c, q, u);",
            "let qu = rmul(d, c, q, q);",
        ),
        (
            "the binomial's trial range is `j < m`, not `j < succ m`",
            "    let hyp = d.lt(j, m);",
            "    let m = d.succ(m);\n    let hyp = d.lt(j, m);",
            "crates/axeyum-lean-kernel/src/rat_prelude/binomial_rat.rs",
        ),
        (
            "the Bernoulli mass weighs success q, not 1-q",
            "let inner = d.lam_fv(ih_fv, c.carrier, q);",
            "let inner = d.lam_fv(ih_fv, c.carrier, one_minus_q);",
        ),
    ],
)


# ADR-1653: four-wise uncorrelatedness, the fourth central moment of a sum, and
# the 1/m^2 tail.
#
# The two PROOF mutations below are kernel kills, and that is the finding, not a
# shortcoming of the suite -- the same shape `bernoulli-binomial-model` records
# above. A wrong multinomial coefficient is not a wrong theorem the tests have
# to notice: it is a term whose inferred type no longer matches its declared
# one, `build_rat_prelude` returns `Err`, and every registered test dies at
# `prelude()`. So their kill count is the suite size rather than one.
#
# The two TEST mutations are the reason the suite is not only kernel kills.
# Each turns a NEGATIVE control into its own positive case -- the 6-copy bound
# becomes the 3-copy one, the `a^2` threshold becomes `a^4` -- so a control that
# could not fail would survive, and each must kill EXACTLY the one test that
# owns it. That is the "negative controls fail two ways" check: vacuous (cannot
# fail) is as bad as absent, and only a mutation shows which one you have.
SUITES["fourth-moment-concentration"] = (
    "crates/axeyum-lean-kernel/src/rat_prelude/fourth_moment.rs",
    Cargo(
        (
            "--release",
            "-p",
            "axeyum-lean-kernel",
            "--lib",
            "rat_prelude::fourth_moment",
        ),
        "fourth-moment-concentration",
    ),
    [
        (
            "the multinomial coefficient of the sum's fourth moment is 3, not 6",
            "        let t = rsum_range(d, p, const_s2, bnd);\n"
            "        let sq = rmul(d, t, t);\n"
            "        let two = radd(d, sq, sq);\n"
            "        let three = radd(d, two, sq);\n",
            "        let t = rsum_range(d, p, const_s2, bnd);\n"
            "        let sq = rmul(d, t, t);\n"
            "        let two = radd(d, sq, sq);\n"
            "        let three0 = radd(d, two, sq);\n"
            "        let three = radd(d, three0, three0);\n",
        ),
        (
            "the tail threshold is a^4, not a^2 -- the fourth-moment inequality "
            "is applied at the FOURTH power",
            "    let a_4 = rmul(d, a_sq, a_sq);",
            "    let a_4 = a_sq;",
        ),
        (
            "the coefficient test's negative control is the 6-copy bound, not "
            "a second copy of the 3-copy one",
            "    let wrong = build(&mut d, 6);",
            "    let wrong = build(&mut d, 3);",
            "crates/axeyum-lean-kernel/src/rat_prelude/fourth_moment_tests.rs",
        ),
        (
            "the threshold test's negative control is the a^2 statement, not a "
            "second copy of the a^4 one",
            "    let wrong = build(&mut d, false);",
            "    let wrong = build(&mut d, true);",
            "crates/axeyum-lean-kernel/src/rat_prelude/fourth_moment_tests.rs",
        ),
    ],
)


SUITES["settled-fact-statement-identity"] = (
    "scripts/check-settled-fact-statements.py",
    "scripts.tests.test_settled_fact_statements",
    [
        # ABSENCE. The headline S1 fix. Before it, an unpinned settled fact was
        # read as "newly settled" and 1,976 of 2,120 statements were unwatched.
        (
            "an unpinned settled fact above the allowance is a violation",
            '    if len(unpinned) > floors["max_unpinned_settled"]:',
            "    if False:",
        ),
        # SLACK. A ratchet that can be hand-loosened is decoration; the gate
        # re-derives the floor and reports a too-generous allowance as a
        # violation, which is what makes a loosened floor self-reverting.
        (
            "a slack unpinned allowance is a violation",
            '    elif len(unpinned) < floors["max_unpinned_settled"]:',
            "    elif False:",
        ),
        # PROSE. The reader-facing `statement` is the only field most readers
        # see. Pinning only `formal.statement` left it rewritable.
        (
            "the reader-facing statement must not drift",
            '        if pinned_prose is not None and pinned_prose != now["prose_sha256"]:',
            "        if False:",
        ),
        # REPOINTING. Which declaration a fact is about is a larger claim than
        # how its statement is spelled, and nothing watched it.
        (
            "a fact must not be repointed at another declaration",
            '        if pinned_theorem is not None and pinned_theorem != now["kernel_theorem"]:',
            "        if False:",
        ),
        # HEADER BIND. A content hash says "changed"; this says "changed into a
        # rendering of a DIFFERENT theorem", which no hash can express.
        (
            "the rendered header must name the claimed declaration",
            '            elif now["header_name"] != now["kernel_theorem"]:',
            "            elif False:",
        ),
        # HEADERLESS ALLOWANCE. 30 statements carry no `theorem <name> :`
        # header and cannot be checked against their declaration. Counted, not
        # ignored, so a 31st cannot appear quietly.
        (
            "a new headerless statement is counted, not ignored",
            '    if len(header_exempt) > floors["max_header_exempt"]:',
            "    if False:",
        ),
        # IDENTITY FLOOR. Dropping `kernel_theorem` un-binds a fact from its
        # declaration while every hash stays intact, so no drift guard sees it.
        (
            "losing an identity binding is a violation",
            '    if identity_bound < floors["min_identity_bound"]:',
            "    if False:",
        ),
        (
            "a slack identity floor is a violation",
            '    elif identity_bound > floors["min_identity_bound"]:',
            "    elif False:",
        ),
        # The pre-S1 guards -- unamended drift, the wrong-digest amendment
        # check, the reason requirement, silent retraction, and both
        # fail-closed paths -- are NOT repeated here. They are already
        # mutation-verified by the `settled-fact-statements` suite above,
        # against the same subject file. Mutating one line from two suites
        # would double the cost and make a stale anchor look like coverage.
        # FAIL-CLOSED ON A MISSING RATCHET. A manifest with no `coverage_floor`
        # has no opinion about absence -- exactly the state S1 found this gate
        # in -- so it is an error, not a default.
        (
            "a manifest with no coverage_floor is an error",
            '    floor = manifest.get("coverage_floor")',
            '    floor = manifest.get("coverage_floor") or {k: 0 for k in FLOOR_KEYS}',
        ),
        (
            "a non-integer coverage_floor is an error",
            "        if not isinstance(value, int) or isinstance(value, bool) or value < 0:",
            "        if False:",
        ),
        # `--write` MUST NOT LAUNDER. It used to rebuild pins from current state
        # unconditionally, so running it after a drift re-pinned the damage and
        # the gate went green.
        (
            "--write refuses to re-pin an unamended change",
            "    if blocked:",
            "    if False:",
        ),
        # `--write` PRESERVES THE SUPERSEDED STATEMENT -- the roadmap's
        # "preserve previous statements when correcting a row".
        (
            "--write preserves the superseded statement",
            "                history.append(superseded)",
            "                pass",
        ),
        # `--write` ONLY TIGHTENS. A loosened floor must not survive a write.
        (
            "--write only tightens the ratchet",
            '            old_floor.get("max_unpinned_settled", len(unpinned)), len(unpinned)',
            '            old_floor.get("max_unpinned_settled", len(unpinned)), 10**9',
        ),
    ],
)

def main(argv: list[str]) -> int:
    if argv[1:2] == ["--check-anchors"]:
        return check_anchors()
    names = argv[1:] or sorted(set(SUITES) - DEMOS)
    failed = 0
    for name in names:
        if name not in SUITES:
            print(f"unknown suite {name!r}; known: {', '.join(sorted(SUITES))}")
            return 2
        if name in DEMOS:
            failed |= run_demo()
            continue
        status, _reports = baseline_and_mutants(name)
        failed |= status
    return failed


# --------------------------------------------------------------------------
# `rado-in-kernel` — the Rado-number definitions and the R_2(x=y+z)=5 instance
# (ADR-1596, `crates/axeyum-lean-kernel/src/nat_prelude/rado.rs`).
#
# Two kinds of guard live in this module and they fail differently, which is
# the reason the table below is worth reading rather than just counting.
#
# The DEFINITIONS are guarded by tests, because the kernel cannot tell a
# `Definition` is wrong: `Nat.Rado.Sol` with the `b` coefficient dropped, or
# `ofFinset` with its indicator swapped, still type-checks, still has an empty
# axiom footprint, and still builds the whole prelude. Those mutations kill a
# small, named set of tests and nothing else.
#
# The CERTIFICATE is guarded by the trusted gate itself. A mutation that
# corrupts the lower-bound colouring or the `Bool.rec` minor order does not
# produce a wrong theorem — `Kernel::add_declaration` refuses the term and
# `build_nat_prelude` fails, so every test in the module dies at once. That is
# a `killed 14`, not a `killed 1`, and it is the correct outcome: the guard
# there is the kernel, and it fires before any assertion does.
# --------------------------------------------------------------------------

SUITES["rado-in-kernel"] = (
    "crates/axeyum-lean-kernel/src/nat_prelude/rado.rs",
    Cargo(
        ("--release", "-p", "axeyum-lean-kernel", "--lib", "nat_prelude::rado"),
        "rado-in-kernel",
    ),
    [
        (
            "ofFinset is the indicator and not its swap",
            "    d.bool_select_nat(mem, one, zero)",
            "    d.bool_select_nat(mem, zero, one)",
        ),
        (
            "Sol reads the b coefficient",
            "        let lhs = d.mul(a, x);\n        let ay = d.mul(a, y);\n        let bz = d.mul(b, z);",
            "        let lhs = d.mul(a, x);\n        let ay = d.mul(a, y);\n        let bz = d.mul(a, z);",
        ),
        (
            "Sol reads the a coefficient on the middle term",
            "        let lhs = d.mul(a, x);\n        let ay = d.mul(a, y);\n        let bz = d.mul(b, z);",
            "        let lhs = d.mul(a, x);\n        let ay = d.mul(b, y);\n        let bz = d.mul(b, z);",
        ),
        (
            "the search's own solution predicate reads b",
            "    a * x == a * y + b * z",
            "    a * x == a * y + z",
        ),
        (
            "the schurSet membership chain is not branch-swapped",
            "        body = select_bool(d, &p, hit, yes, body);",
            "        body = select_bool(d, &p, hit, body, yes);",
        ),
        (
            "boolSelect_lt hands Bool.rec its minors in (false, true) order",
            "        let body = d.apply(rec, &[motive, hf, ht, b]);",
            "        let body = d.apply(rec, &[motive, ht, hf, b]);",
        ),
    ],
)


SUITES["mobility-census"] = (
    "scripts/check-mobility-census.py",
    "scripts.tests.test_check_mobility_census",
    [
        (
            "schema_version",
            '    if census.get("schema_version") != SCHEMA_VERSION:',
            "    if False:",
        ),
        (
            "kind",
            '    if census.get("kind") != KIND:',
            "    if False:",
        ),
        (
            "required top-level keys",
            "        if key not in census:",
            "        if False:",
        ),
        (
            "pins must match their files",
            "        if census.get(key) != measured:",
            "        if False:",
        ),
        (
            "every catalog tactic must be evaluated",
            "    for missing in sorted(declared - present):",
            "    for missing in []:",
        ),
        (
            "no tactic the catalog does not declare",
            "    for extra in sorted(present - declared):",
            "    for extra in []:",
        ),
        (
            "no held-out id anywhere",
            "        if fact_id in text",
            "        if False",
        ),
        (
            "every fact id exists in the ledger",
            "        if fact_id not in statuses:",
            "        if False:",
        ),
        # The blanket "the census is over OPEN facts" guard is GONE. It rejected
        # graduation -- a fact open at census time and proved now -- and on
        # 2026-08-30 emitted 126 identical lines over one census, burying the
        # finding that mattered. Graduation is now audited against the census's
        # pinned commit by `check_population`, whose guards follow.
        (
            "a census pinning no commit cannot be audited",
            "    if not isinstance(commit, str) or not commit.strip():",
            "    if False:",
        ),
        (
            "an unreachable pinned commit is a violation, not a skip",
            '    if state == "unreachable":',
            "    if False:",
        ),
        (
            "a row with no fact file at the pinned commit",
            "        if was is None:",
            "        if False:",
        ),
        (
            "a row already settled at the pinned commit is padding",
            '        elif was != "open":',
            "        elif False:",
        ),
        (
            "held-out facts are never demanded as census rows",
            "    live_exportable = sorted((live_open & exportable) - held_out)",
            "    live_exportable = sorted(live_open & exportable)",
        ),
        (
            "no open fact carries an export: the census has no subject",
            "    if not live_exportable:",
            "    if False:",
        ),
        (
            "open exports the census never evaluated demand a regeneration",
            "    elif not live_evaluable:",
            "    elif False:",
        ),
        (
            "an open exportable fact with no census row went unmeasured",
            "        if fact_id not in rows:",
            "        if False:",
        ),
        (
            "a zero-match cluster of settled facts names no capability",
            '        if fact_ids and not any(statuses.get(fact_id) == "open" for fact_id in fact_ids):',
            "        if False:",
        ),
        (
            "an export index with no entries fails closed",
            "    if not isinstance(exports, list) or not exports:",
            "    if False:",
        ),
        (
            "an export index naming no fact ids fails closed",
            "    if not exportable:",
            "    if False:",
        ),
        (
            "no duplicated fact row",
            "        if fact_id in seen:",
            "        if False:",
        ),
        (
            "a cluster names a known fact",
            "            if fact_id not in seen:\n                problems.append(f\"cluster names {fact_id}, which has no fact row\")",
            '            if False:\n                problems.append(f"cluster names {fact_id}, which has no fact row")',
        ),
        (
            "a tactic names a known matched fact",
            "            if fact_id not in seen:\n                problems.append(f\"{row.get('id')} names matched fact {fact_id} with no fact row\")",
            "            if False:\n                problems.append(f\"{row.get('id')} names matched fact {fact_id} with no fact row\")",
        ),
        (
            "an empty ledger fails closed",
            "    if not out:",
            "    if False:",
        ),
        (
            "a nursery with no held-out rows fails closed",
            "    if not ids:",
            "    if False:",
        ),
        (
            "evaluable + unevaluable = open",
            '    if totals.get("evaluable", 0) + totals.get("unevaluable", 0) != open_facts:',
            "    if False:",
        ),
        (
            "pairs = facts * tactics",
            '    if totals.get("pairs") != open_facts * tactics:',
            "    if False:",
        ),
        (
            "the three verdict counts sum to pairs",
            '    if pair_sum != totals.get("pairs"):',
            "    if False:",
        ),
        (
            "written_fact_rows matches the list",
            '    if totals.get("written_fact_rows") != len(rows):',
            "    if False:",
        ),
        (
            "written + held-out accounts for every open fact",
            '    if totals.get("written_fact_rows", 0) + totals.get("held_out_excluded", 0) != open_facts:',
            "    if False:",
        ),
        (
            "mobility is the matched count",
            '        if row.get("mobility") != len(matched):',
            "        if False:",
        ),
        (
            "an unevaluable row may not match",
            "        elif matched:",
            "        elif False:",
        ),
        (
            "a tactic carries one verdict",
            "        if overlap:",
            "        if False:",
        ),
        (
            "one verdict per tactic per fact",
            '        if total_verdicts != census["totals"]["tactics"]:',
            "        if False:",
        ),
        (
            "tactic matched counts agree with the fact rows",
            "        if named != counted:",
            "        if False:",
        ),
        (
            "shapes cannot exceed matched facts",
            "        if shapes > counted:",
            "        if False:",
        ),
        (
            "a matching tactic reports a shape",
            "        if counted and not shapes:",
            "        if False:",
        ),
        (
            "a fact appears in one cluster",
            "    if len(clustered) != len(set(clustered)):",
            "    if False:",
        ),
        (
            "the clusters cover the zero-match set",
            "    if len(clustered) != zero_match_written:",
            "    if False:",
        ),
        (
            "totals.clusters agrees with the list",
            '    if totals.get("clusters") != len(census.get("zero_match_clusters") or []):',
            "    if False:",
        ),
        (
            "a cluster size matches its facts",
            '        if cluster.get("size") != len(cluster.get("fact_ids") or []):',
            "        if False:",
        ),
        (
            "a cluster names its reasons",
            '        if not cluster.get("reasons"):',
            "        if False:",
        ),
        (
            "the partition table sums to the totals",
            "        if summed != want:",
            "        if False:",
        ),
        (
            "a census that evaluated nothing is void",
            '    if totals.get("evaluable", 0) > 0:',
            "    if True:",
        ),
        (
            "the sampling block is required",
            "    if not isinstance(block, dict):",
            "    if False:",
        ),
        (
            "the sampling block carries every counter",
            "        if key not in block:",
            "        if False:",
        ),
        (
            "an empty must-decline population",
            '    if block["rows"] <= 0:',
            "    if False:",
        ),
        (
            "sampling counters sum to rows",
            '    if block["evaluated"] + block["unevaluable"] != block["rows"]:',
            "    if False:",
        ),
        (
            "a suspect needs a fact behind it",
            '    if block["suspects"] and not block["suspect_facts"]:',
            "    if False:",
        ),
        (
            "a suspect voids the census",
            '    if block["suspects"]:\n        problems.append(\n            f"a tactic precondition admits',
            '    if False:\n        problems.append(\n            f"a tactic precondition admits',
        ),
    ],
)


SUITES["obstruction-graph"] = (
    "scripts/validate-obstruction-graph.py",
    "scripts.tests.test_obstruction_graph",
    [
        (
            "an obstruction id must re-derive from its cluster key",
            "        if ident != expected:",
            "        if False:",
        ),
        (
            "entity assurance ceiling",
            '        if entity["assurance"] not in ASSURANCE:',
            "        if False:",
        ),
        (
            "link assurance ceiling",
            '        if link["assurance"] not in ASSURANCE:',
            "        if False:",
        ),
        (
            "provenance method must be mechanically-observed",
            '        if link["provenance"]["method"] != METHOD:',
            "        if False:",
        ),
        (
            "evidence digests are re-hashed from disk",
            '            if digest != row["sha256"]:',
            "            if False:",
        ),
        (
            "evidence must be on disk",
            "            if not path.is_file():\n"
            "                errors.append(f\"{where}: evidence {row['path']} is not on disk\")",
            "            if False:\n"
            "                errors.append(f\"{where}: evidence {row['path']} is not on disk\")",
        ),
        (
            "an obstruction with no evidence",
            '        if not entity["evidence"]:',
            "        if False:",
        ),
        (
            "facts_blocked must equal the population",
            '        if entity["facts_blocked"] != len(fact_ids):',
            "        if False:",
        ),
        (
            "candidate_capability.exists is re-measured against the overlay",
            '        if candidate["exists"] != exists:',
            "        if False:",
        ),
        (
            "an absent capability must be spelled K:proposed-",
            '        if not exists and not candidate["id"].startswith(PROPOSED_CAPABILITY):',
            "        if False:",
        ),
        (
            "the first blocker must be in the known set",
            '        elif not any(\n'
            '            row["kind"] == first["kind"] and row["detail"] == first["detail"] '
            "for row in known\n        ):",
            "        elif False:",
        ),
        (
            "decline classes come from the v2 episode enum",
            "            if value not in DECLINE_CLASSES:",
            "            if False:",
        ),
        (
            "tactic ids must resolve in the catalog",
            "            if tactic_id not in tactics:",
            "            if False:",
        ),
        (
            "population facts must resolve in the ledger",
            "            if not path.is_file():\n                errors.append("
            'f"{where}: population fact {fact_id} does not resolve in the ledger")',
            "            if False:\n                errors.append("
            'f"{where}: population fact {fact_id} does not resolve in the ledger")',
        ),
        (
            "a link must point at an obstruction this graph declares",
            '        if link["target"]["id"] not in seen_ids:',
            "        if False:",
        ),
        (
            "relation domain",
            '        if link["source"]["kind"] not in relation["source_kinds"]:',
            "        if False:",
        ),
        (
            "duplicate obstruction ids",
            "        if ident in seen_ids:",
            "        if False:",
        ),
        (
            "an after-funnel without a resolution commit",
            '        if resolution["commit"] is None and resolution["after"] is not None:',
            "        if False:",
        ),
        (
            "a graph with no entity fails closed",
            "    if not entities:",
            "    if False:",
        ),
        (
            "the validator refuses a held-out population",
            "            if fact_id in blind:\n"
            '                errors.append(f"{where}: population names a held-out fact")',
            "            if False:\n"
            '                errors.append(f"{where}: population names a held-out fact")',
        ),
        (
            "the validator refuses a held-out partition count",
            '        if "held-out" in population["partitions"]:',
            "        if False:",
        ),
        (
            "the validator walks every string for a held-out id",
            "    leaked = sorted(ident for ident in blind if any(ident in text for text in strings))",
            "    leaked = []",
        ),
        (
            "the generator refuses a tree with no dated episode directory",
            "    if not paths:\n        raise DeriveError(f\"{EPISODES}: no dated episode "
            'directories; nothing to derive from")',
            "    if False:\n        raise DeriveError(f\"{EPISODES}: no dated episode "
            'directories; nothing to derive from")',
            "scripts/gen-obstruction-graph.py",
        ),
        (
            "the generator refuses an unclassifiable decline record",
            "    if unclassified:",
            "    if False:",
            "scripts/gen-obstruction-graph.py",
        ),
        (
            "the generator refuses an episode selecting a held-out fact",
            "        if blind_selection:",
            "        if False:",
            "scripts/gen-obstruction-graph.py",
        ),
        (
            "the generator walks the rendered bytes for a held-out id",
            "    breaches.extend(\n"
            '        f"rendered document names held-out fact {ident}"',
            "    breaches.extend(\n"
            '        f"IGNORED {ident}"',
            "scripts/gen-obstruction-graph.py",
        ),
    ],
)


SUITES["correspondences"] = (
    "scripts/validate-correspondences.py",
    "scripts.tests.test_validate_correspondences",
    [
        # -- vacuity: an empty population must fail, not pass -----------------
        (
            "an empty correspondence directory fails closed",
            "    if not paths:",
            "    if False:",
        ),
        (
            "an empty fact ledger fails closed",
            "    if not facts:",
            "    if False:",
        ),
        # -- the rule the artifact exists for ---------------------------------
        (
            "a pair the ledger already links by depends_on is refused",
            "    if right_id in closure.get(left_id, ()) or left_id in closure.get(right_id, ()):",
            "    if False:",
        ),
        # -- endpoints --------------------------------------------------------
        ("a self-loop is refused", "    if left_id == right_id:", "    if False:"),
        (
            "an endpoint that is not a fact is refused",
            "    missing = [e for e in (left_id, right_id) if e not in facts]\n    if missing:",
            "    missing = [e for e in (left_id, right_id) if e not in facts]\n    if False:",
        ),
        (
            "an unsettled endpoint is refused",
            '        if fact.get("epistemic_status") not in SETTLED:',
            "        if False:",
        ),
        (
            "two identical formal statements are a duplicate, not a correspondence",
            '    if left.get("formal", {}).get("statement") == right.get("formal", {}).get("statement"):',
            "    if False:",
        ),
        # -- the two defects found by lanes USING the gate, not by the gate ---
        (
            "a specialization whose every via ref is null is refused",
            """        elif not any(
            isinstance(step, dict) and isinstance(step.get("ref"), str) and step["ref"].strip()
            for step in document["via"]
        ):""",
            "        elif False:",
        ),
        (
            "AxNat is the Nat carrier, so a kernel-spelled transport erases",
            '    "Nat": ("AxNat", "Nat", "\u2115"),',
            '    "Nat": ("Nat", "\u2115"),',
        ),
        # -- carrier-transport is checked structurally ------------------------
        (
            "two facts in one fragment are not a transport",
            "        if left_fragment == right_fragment:",
            "        if False:",
        ),
        (
            "a fragment with no carrier spelling fails closed",
            "        unknown = [f for f in (left_fragment, right_fragment) if f not in CARRIERS]\n        if unknown:",
            "        unknown = [f for f in (left_fragment, right_fragment) if f not in CARRIERS]\n        if False:",
        ),
        (
            "carrier erasure must leave the same statement",
            "        if left_erased != right_erased:",
            "        if False:",
        ),
        (
            "independent-formalization needs two different proof routes",
            '        if left.get("proof_route") == right.get("proof_route"):',
            "        if False:",
        ),
        (
            "a specialization must record its instantiation route",
            '        if document["derivation_status"] == "asserted":',
            "        if False:",
        ),
        # -- the two status axes must be backed, not toned --------------------
        (
            "asserted holds exactly when via is empty",
            '    if (derivation == "asserted") != (not via):',
            "    if False:",
        ),
        (
            "a via ref must name a fact that exists",
            "        if ref in facts:",
            "        if True:",
        ),
        (
            "a via ref must name a declaration the projection observed",
            "        if name in declarations:",
            "        if True:",
        ),
        (
            "a via ref of neither shape is refused",
            '    return f"via ref {ref!r} is neither an F: fact id nor a kernel:<Name> reference"',
            "    return None",
        ),
        (
            "mechanized-here forbids a missing step",
            '        if any(isinstance(s, dict) and s.get("ref") is None for s in via):',
            "        if False:",
        ),
        (
            "mechanized-here requires evidence",
            "        if not evidence:",
            "        if False:",
        ),
        (
            "evidence must carry a checker command",
            '            if not isinstance(row, dict) or not str(row.get("checker_command", "")).strip():',
            "            if False:",
        ),
        (
            "evidence under a weaker status is refused",
            "    elif evidence:",
            "    elif False:",
        ),
        (
            "novel-here requires a mechanized derivation",
            '    if document["external_status"] == "novel-here" and derivation != "mechanized-here":',
            "    if False:",
        ),
        # -- prose floors -----------------------------------------------------
        (
            "a short claim is refused",
            '    if len(document["claim"].strip()) < MIN_CLAIM:',
            "    if False:",
        ),
        (
            "a short transport is refused",
            '    if len(document["transport"].strip()) < MIN_TRANSPORT:',
            "    if False:",
        ),
        (
            "a transport copied from the claim is refused",
            '    if document["claim"].strip() == document["transport"].strip():',
            "    if False:",
        ),
        # -- identity ---------------------------------------------------------
        (
            "a filename that disagrees with the id is refused",
            "        if name != expected:",
            "        if False:",
        ),
        ("a duplicate id is refused", "        if identifier in seen_ids:", "        if False:"),
        (
            "one adjudication per endpoint pair",
            "        if len(pair) == 2 and pair in seen_pairs:",
            "        if False:",
        ),
        # -- shape and enum membership ----------------------------------------
        (
            "an unknown key is refused",
            "    unknown = set(document) - set(REQUIRED_KEYS) - set(OPTIONAL_KEYS)\n    if unknown:",
            "    unknown = set(document) - set(REQUIRED_KEYS) - set(OPTIONAL_KEYS)\n    if False:",
        ),
        (
            "a missing required key is refused",
            "    missing = [key for key in REQUIRED_KEYS if key not in document]\n    if missing:",
            "    missing = [key for key in REQUIRED_KEYS if key not in document]\n    if False:",
        ),
        (
            "schema_version is pinned",
            '    if document["schema_version"] != 1:',
            "    if False:",
        ),
        (
            "kind is pinned",
            '    if document["kind"] != "axeyum-theorem-correspondence":',
            "    if False:",
        ),
        (
            "the id pattern is enforced",
            '    if not isinstance(document["id"], str) or not ID_RE.fullmatch(document["id"]):',
            "    if False:",
        ),
        (
            "correspondence_kind membership",
            '    if document["correspondence_kind"] not in KINDS:',
            "    if False:",
        ),
        (
            "derivation_status membership",
            '    if document["derivation_status"] not in DERIVATION_STATUSES:',
            "    if False:",
        ),
        (
            "external_status membership",
            '    if document["external_status"] not in EXTERNAL_STATUSES:',
            "    if False:",
        ),
        (
            "exactly two endpoints",
            "    if not isinstance(endpoints, list) or len(endpoints) != 2:",
            "    if False:",
        ),
        (
            "every endpoint is an F: fact id",
            "    if not all(isinstance(e, str) and FACT_ID_RE.fullmatch(e) for e in endpoints):",
            "    if False:",
        ),
        (
            "via and evidence are arrays",
            '    if not isinstance(document["via"], list) or not isinstance(document["evidence"], list):',
            "    if False:",
        ),
        (
            "provenance.date is a date",
            '    if not isinstance(provenance, dict) or not DATE_RE.fullmatch(str(provenance.get("date", ""))):',
            "    if False:",
        ),
        (
            "provenance names a source",
            '    if not provenance.get("sources"):',
            "    if False:",
        ),
    ],
)

SUITES["fact-checker-grep-dash-q"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # `grep -q` as a pipeline consumer SIGPIPEs the producer under
        # `set -o pipefail`, turning the exit status nondeterministic
        # (CLAUDE.md, banned-shell-idioms #2; measured 7-vs-3 orphans on an
        # UNCHANGED tree). Deleting this guard must kill exactly the one test
        # that asserts a `grep -q` checker_command is rejected -- the
        # acceptance tests (committed form, `grep -c` forms) do not touch this
        # branch and must keep passing.
        (
            "grep -q checker_command is refused",
            "        if checker_command_uses_grep_dash_q(cmd):",
            "        if False:",
        ),
    ],
)

SUITES["fact-checker-grep-backslash-t"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # `\t` inside a grep -E pattern is NOT a tab in POSIX ERE (or BRE) --
        # GNU grep drops the backslash and matches a literal 't'. 54 facts /
        # 68 checker_commands carried this before 2026-08-25's rewrite to
        # `[[:space:]]`, each silently reporting a PRESENT theorem as ABSENT
        # under any script or CI run. Deleting this guard must kill exactly
        # the one test that asserts a `\t` checker_command is rejected -- the
        # acceptance tests (committed `[[:space:]]` forms, the `$(printf
        # '\t')` exception) do not touch this branch and must keep passing.
        (
            "grep \\t checker_command is refused",
            "        if checker_command_uses_grep_backslash_t(cmd):",
            "        if False:",
        ),
    ],
)

SUITES["fact-checker-deep-stack-release"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # `nat_axiom_inventory --include-constructed`, `prelude_theorem_inventory
        # --include-constructed` and any `theorem_dependency_inventory` build the
        # constructed carriers (CReal/Complex/CPoint) deep enough through
        # `Kernel::add_declaration` to overflow a debug build's default thread
        # stack -- measured exit 134 ("has overflowed its stack") without
        # `--release`, exit 0 with it. 19 committed `F-creal-*`/`F-complex-*`
        # checker commands carried this before 2026-08-25's fix. Deleting this
        # guard must kill exactly the one test that asserts such a
        # checker_command is rejected -- the acceptance tests (committed
        # `--release` forms, the --include-constructed-absent exception, the
        # unrelated-tool exception) do not touch this branch and must keep
        # passing.
        (
            "deep-stack inventory without --release is refused",
            "        if checker_command_needs_release_for_deep_stack(cmd):",
            "        if False:",
        ),
    ],
)

SUITES["fact-checker-kernel-theorem-shape"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # `formal.kernel_theorem` is what `theorem_of`
        # (scripts/check-fact-depends-derived.py, shared by the chain catalog
        # and the autogenesis snapshot builder) reads as a fact's subject
        # theorem when the key is present -- nothing else in the ledger reads
        # or validates this field, so a malformed value would be silently
        # treated as a real theorem name by every one of those consumers.
        # Deleting this guard must kill exactly the one test that asserts an
        # invalid value is rejected THROUGH `validate_one` -- the broader
        # good/bad-shape coverage (`kernel_theorem_is_valid` exercised
        # directly) does not touch this call site and must keep passing.
        (
            "invalid formal.kernel_theorem is refused",
            '    if "kernel_theorem" in formal and not kernel_theorem_is_valid(formal["kernel_theorem"]):',
            "    if False:",
        ),
    ],
)

SUITES["fact-cas-certificate-classification"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # ADR-0601 SS2: a `cas-certificate` fact's evidence must classify as
        # `kernel-reconstructed` or `cas-internal`, never an unclassifiable
        # third case -- otherwise a bogus checker_command could hide inside
        # the route the same way the 40-of-162 vacuous checkers did before
        # this project made "a checker that cannot fail is worse than no
        # checker" a standing rule. Deleting this guard must kill exactly the
        # one test that asserts a bogus checker_command is rejected THROUGH
        # `validate_one` -- the broader classifier coverage
        # (`classify_cas_certificate_checker` / `classify_cas_certificate_fact`
        # exercised directly) does not touch this call site and must keep
        # passing.
        (
            "unrecognized cas-certificate checker_command is refused",
            "            if classification == \"unrecognized\":",
            "            if False:",
        ),
    ],
)

SUITES["fact-composed-route-import-assumptions"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # ADR-1664 rule 2. `Kernel::axiom_footprint` walks DECLARATIONS and keeps
        # the ones admitted on trust; the import route's three assumptions are
        # not declarations but claims about how the declarations reached the
        # environment, so no walk can reach them. Measured 2026-09-05: an
        # originated theorem composed over the Init-only `bool-and-comm.ndjson`
        # import has an `axiom_footprint` of EXACTLY EMPTY. Without this guard
        # such a fact could be filed with `[]` -- ADR-1664's rejected option (3)
        # -- and counted in the axiom-free headline. Deleting it must kill
        # exactly the one test that asserts a footprint missing an assumption is
        # rejected; the acceptance tests (the conforming fixture, the
        # kernel-axioms-beside-the-assumptions case) do not reach this branch.
        (
            "a composed footprint omitting an import assumption is refused",
            "            if missing:",
            "            if False:",
        ),
    ],
)

SUITES["fact-import-route-prior-art"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # The pre-existing rule for `imported-kernel-lean`, which had no control
        # until ADR-1664's lane added its sibling beside it: without the
        # citation the only thing separating "we proved this" from "Lean proved
        # this and we re-checked the term" is a route string a reader has to
        # already understand. It is a SEPARATE branch from the composed-route
        # rule below, deliberately -- a single widened branch could not tell a
        # control which of the two rules it had deleted. Deleting this one must
        # kill exactly the test that asserts a committed import stripped of its
        # prior_art is rejected.
        (
            "an imported fact without prior_art is refused",
            "    if route in IMPORTED_ROUTES and not fact[\"provenance\"].get(\"prior_art\"):",
            "    if False:",
        ),
    ],
)

SUITES["fact-composed-route-prior-art"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # ADR-1664 rule 3. On the composed route the proof term IS ours -- what
        # it rests on is not, and a composed theorem that reads as wholly local
        # is the failure the import route exists to prevent. Deleting this guard
        # must kill exactly the one test that asserts a composed fact without
        # prior_art is rejected; the imported-route test above hits its own
        # branch and must keep passing, which is what proves the two rules are
        # independently enforced.
        (
            "a composed fact without prior_art is refused",
            "    if route in COMPOSED_ROUTES and not fact[\"provenance\"].get(\"prior_art\"):",
            "    if False:",
        ),
    ],
)

SUITES["fact-composed-route-traceability"] = (
    "scripts/validate-facts.py",
    "scripts.tests.test_validate_facts",
    [
        # ADR-1664 rule 4: a composed fact must name WHICH import it rests on.
        # A tier announced by a route label that points at nothing is the shape
        # this repository calls a checker that cannot fail -- there would be no
        # way to walk from the composed claim to the import underneath it.
        # Deleting this guard must kill exactly the one test that asserts a
        # composed fact citing no import is rejected THROUGH
        # `validate_composed_route_traceability`. The broader predicate coverage
        # (`depends_on_an_import` exercised directly, including the
        # cites-an-originated-theorem case a naive non-empty check would wave
        # through) does not touch this call site and must keep passing, as must
        # the two acceptance tests.
        (
            "a composed fact citing no import is refused",
            "        if not depends_on_an_import(fact, by_id):",
            "        if False:",
        ),
    ],
)

SUITES["landmark-excludes-import-dependent-routes"] = (
    "scripts/count-landmark-facts.py",
    "scripts.tests.test_count_landmark_facts",
    [
        # ADR-1664 rule 5. Measured 2026-09-05, before this clause existed: ALL
        # SEVEN `imported-kernel-lean` facts were counted as landmarks, Mathlib's
        # Intermediate Value Theorem and Extreme Value Theorem among them -- the
        # rows ADR-0601 calls "labeled scaffolding, never headline". The script
        # had read only `epistemic_status` and `title`, so the conflation was
        # structural rather than an oversight in one fact. Deleting this clause
        # must kill exactly the one test that asserts an imported fact is not a
        # landmark; the acceptance tests (an originated fact, a fact with no
        # route at all) and the direct `rests_on_an_import` coverage do not
        # depend on this call site and must keep passing.
        (
            "an imported fact is not a landmark",
            "        and not rests_on_an_import(fact)",
            "        and True",
        ),
    ],
)

SUITES["fact-theorem-of-explicit-field"] = (
    "scripts/check-fact-depends-derived.py",
    "scripts.tests.test_check_fact_depends_derived",
    [
        # `F:cassini-identity-over-constructed-integers` extracted `Int.sub`
        # (matched out of its own embedded formal-statement fragment) instead
        # of its real subject `Int.fib_cassini`, until `formal.kernel_theorem`
        # existed to let a fact pin the right answer over extraction. Deleting
        # the override kills exactly `test_an_explicit_string_wins...`; the
        # null-handling mutation below is separate and independent.
        (
            "an explicit string kernel_theorem wins over extraction",
            "        return value if isinstance(value, str) else None",
            "        return None",
        ),
        # `F:complex-ring-constructed-axiom-free` and `F:complex-mul-assoc`
        # both extracted `Complex.mul_assoc` and collided in
        # `create-autogenesis-chain-catalog.py --check`, until an explicit
        # `null` marked the package-level fact as having no single subject.
        # A presence check that degrades to a truthiness check would silently
        # treat that `null` as "key absent" and fall back to extraction again
        # -- kills exactly `test_an_explicit_null_means_no_single_subject...`.
        (
            "an explicit null kernel_theorem is honoured, not falsy-skipped",
            '    if "kernel_theorem" in formal:',
            '    if formal.get("kernel_theorem"):',
        ),
    ],
)

SUITES["import-backlog-classification"] = (
    "scripts/gen-import-backlog.py",
    "scripts.tests.test_gen_import_backlog",
    [
        # ADR-0601 SS3: a fact maps to a curriculum node only via an EXACT
        # match on `concept_refs[].graph == "math-education"` -- a crude
        # classifier that also accepted an unrelated graph carrying the same
        # ref id would manufacture curriculum edges nobody asserted (CLAUDE.md:
        # "a crude classifier that flags a whole shape is not a measurement").
        # Deleting this guard must kill exactly
        # `test_wrong_graph_does_not_map_even_with_matching_id`.
        (
            "curriculum mapping requires graph == math-education",
            '        if ref.get("graph") != "math-education":',
            "        if False:",
        ),
        # `dependency_ready` requires every dep's `epistemic_status` to be in
        # `OURS_SETTLED`, not merely present. Weakening this to "present-only"
        # must kill exactly `test_any_dep_open_is_not_ready` -- the sibling
        # `test_missing_dep_is_not_ready` (a dep id absent from the ledger)
        # exercises the OTHER half of this same condition and must survive.
        (
            "dependency readiness requires a SETTLED status, not just presence",
            '        if dep is None or dep.get("epistemic_status") not in VALIDATE_FACTS.OURS_SETTLED:',
            "        if dep is None:",
        ),
    ],
)


# --------------------------------------------------------------------------
# `kernel-facts` -- the BULK-GENERATION suite, where the stakes are inverted.
#
# Every other suite here asks "does this guard stop a wrong answer".  This one
# asks "does this guard stop a PLAUSIBLE answer being manufactured at scale".
# `gen-kernel-facts.py` writes ledger facts mechanically, and the repository's
# central audit finding is that 40 of 162 checker runs exited 0 on completion
# alone.  A generator with a weak refusal set reproduces that finding 923 times
# in one commit, so the guards below are all either REFUSALS (things the script
# must decline to derive) or PROVENANCE (things that keep a generated fact
# distinguishable from a curated one).
#
# The `checker_command` shape guard is the one that matters most: without it a
# generated fact could carry `cargo run ... theorem_dependency_inventory` with
# the pipe removed, which lists theorems and says nothing about whether THIS one
# is among them.
# --------------------------------------------------------------------------

SUITES["kernel-facts"] = (
    "scripts/gen-kernel-facts.py",
    "scripts.tests.test_gen_kernel_facts",
    [
        # The projection prints the footprint SIZE, never the axiom NAMES, so a
        # non-zero footprint cannot be transcribed into `axiom_footprint` -- only
        # guessed at, and the whole value of that field is that it is measured.
        # Kills exactly `test_nonzero_axiom_footprint_is_declined`.
        (
            "a non-zero axiom footprint is declined, not guessed at",
            "    if row.footprint != 0:",
            "    if False:",
        ),
        # `lean_pp` renders `axeyum.string.2.X`'s namespace as
        # `axeyum.string._2.`. That is a RULE this script applies, so it is
        # checked against the type body rather than trusted. Kills exactly
        # `test_unconfirmable_numeric_namespace_spelling_is_declined`.
        (
            "the derived _-form namespace is verified against the type body",
            "        if namespace not in row.rendered_type:",
            "        if False:",
        ),
        # A zero-row projection is what a debug build's SIGABRT looks like, and
        # "measured, nothing to report" is the most dangerous available reading.
        # Kills exactly `test_zero_rows_is_an_error_not_an_empty_answer`.
        (
            "an empty projection is an error, not an empty answer",
            "    if total == 0:",
            "    if False:",
        ),
        # A generated fact must never overwrite a hand-written one. Kills exactly
        # `test_a_slug_taken_by_an_existing_curated_fact_is_declined`.
        (
            "a slug already taken by a curated fact is declined",
            "            if fact_id in existing_ids:",
            "            if False:",
        ),
        # Two theorems slugging to one id would silently give one fact two
        # subjects, the second write overwriting the first. Kills exactly
        # `test_two_theorems_slugging_to_one_id_is_declined_not_merged`.
        (
            "two theorems slugging to one id is declined, not merged",
            "            if fact_id in claimed:",
            "            if False:",
        ),
        # A direct proof dependency that no fact registers is DISCLOSED in
        # `notes` rather than silently dropped -- otherwise a generated fact's
        # `depends_on` reads as complete when it is a filtered subset. Kills
        # exactly `test_omitted_dependency_edges_are_disclosed_in_notes`.
        (
            "unregistered dependency edges are disclosed, not silently dropped",
            "    if omitted:",
            "    if False:",
        ),
        # THE PROVENANCE MARKER'S LOAD-BEARING GUARD. Without it, hand-written
        # prose sits under a `generated-unreviewed` marker and "generated" and
        # "curated" become indistinguishable again -- the exact thing the marker
        # exists to prevent. Kills exactly
        # `test_hand_edited_prose_under_a_generated_marker_is_a_problem`.
        (
            "enriched prose must flip curation, not sit under the generated marker",
            '        if fact.get("title") != expected_title:',
            "        if False:",
        ),
        # `external_status` is a judgement about the LITERATURE and this project
        # has already cited Zenodo self-deposits as refereed results. A generator
        # must never supply one. Kills exactly
        # `test_an_added_external_status_is_a_problem`.
        (
            "a generated fact may not carry external_status",
            '        if "external_status" in fact:',
            "        if False:",
        ),
        # THE CHECKER-THAT-CANNOT-FAIL GUARD. Kills exactly
        # `test_a_checker_that_cannot_fail_is_a_problem`.
        (
            "every generated checker_command must be able to fail",
            "            if not any(shape.match(cmd) for shape in ALLOWED_CHECKER_SHAPES):",
            "            if False:",
        ),
        # `curation` is defined only for generated facts; on a hand-written fact
        # it would read as "a lane reviewed this generated skeleton", a different
        # and stronger statement. Kills exactly
        # `test_a_curation_marker_without_a_generator_marker_is_a_problem`.
        (
            "a curation marker without a generator marker is rejected",
            '            if provenance.get("curation") in CURATION_VALUES:',
            "            if False:",
        ),
        # A fact flipped to `curated` is exempt from the byte-identity check --
        # that exemption is the whole point of the two-key marker, so it has to
        # be tested rather than assumed. Kills exactly
        # `test_flipping_curation_to_curated_permits_enriched_prose`.
        (
            "flipping curation to curated exempts a fact from byte-identity",
            "        if curation == CURATION_CURATED:",
            "        if False:",
        ),
        # `\t` in a scripted (GNU) grep is a literal `t`. 54 facts / 68 checkers
        # in this ledger were once wrong exactly this way, passing only in an
        # interactive ugrep-backed shell.
        #
        # MEASURED: this one kills FOUR tests, not one, and the overlap is
        # structural rather than sloppy -- ALLOWED_CHECKER_SHAPES is the AUDIT
        # half of the same contract the emitter implements, so changing the
        # emitted anchor also makes every generated fixture fail the audit. The
        # test that NAMES this guard is
        # `test_anchor_is_a_posix_class_that_gnu_grep_matches_against_a_real_tab`,
        # the only one of the four that RUNS the pattern; the other three die
        # through the audit regex. Splitting the halves apart to get a clean 1:1
        # would mean letting the emitter and the audit disagree about what a
        # valid checker looks like -- a worse property than an impure control.
        (
            "the checker anchor is [[:space:]], never a backslash-t",
            "f\"grep -cE '^{anchored}[[:space:]]'\"",
            "f\"grep -cE '^{anchored}\\\\t'\"",
        ),
        # `grep -q` exits at the first match and SIGPIPEs the producer, which
        # under `set -o pipefail` reads as "not found". Same four-way kill and the
        # same structural reason as the entry above; the test that NAMES this
        # guard is `test_uses_grep_c_not_grep_q`.
        (
            "the checker consumes the pipe with grep -c, never grep -q",
            "f\"grep -cE '^{anchored}",
            "f\"grep -qE '^{anchored}",
        ),
    ],
)

SUITES["autogenesis-authored-declaration-driver"] = (
    "scripts/validate-autogenesis-operations.py",
    "scripts.tests.test_validate_autogenesis_operations",
    [
        # docs/autogenesis/296: the registry could only describe PIPELINED
        # work (8 of 10 EXECUTION_DRIVERS were axeyum-lean-import/*); this
        # driver is the general shape for "an agent hand-authored a kernel
        # declaration directly", and every guard below exists so a receipt
        # naming work that never happened must fail, not silently pass.
        (
            "a declaration must appear in its claimed source file",
            "            if declaration not in declaration_source_text:",
            "            if False:",
        ),
        (
            "one Lean declaration may not be bound to two facts",
            "            if declaration in seen_declarations:",
            "            if False:",
        ),
        (
            "a verifying test must exist as a fn in the named test file",
            'if not re.search(rf"fn\\s+{re.escape(test_name)}\\s*\\(", test_source):',
            "if False:",
        ),
        (
            "declaration_source/test_path must stay inside the kernel crate",
            '''        if not declaration_source.is_relative_to(
            crate_root
        ) or not test_path.is_relative_to(crate_root):''',
            "        if False:",
        ),
        (
            "a target declaration must be a qualified Lean name",
            """            if not isinstance(declaration, str) or not LEAN_DECLARATION_RE.fullmatch(
                declaration
            ):""",
            "            if False:",
        ),
        (
            "no fact id may repeat across input_fact_id/additional_fact_ids",
            '''        if len(all_fact_ids) != len(set(all_fact_ids)):
            raise RegistryError(
                f"{label} names a fact id more than once across "
                "input_fact_id/additional_fact_ids"
            )
        declaration_source = repository_file(''',
            '''        if False:
            raise RegistryError(
                f"{label} names a fact id more than once across "
                "input_fact_id/additional_fact_ids"
            )
        declaration_source = repository_file(''',
        ),
        (
            "targets must bind fact ids in input+additional order",
            '''        if target_fact_ids != all_fact_ids:
            raise RegistryError(
                f"{label}.targets fact_id order must match input_fact_id "
                "followed by additional_fact_ids"
            )
    elif driver == "axeyum-lean-import/statement-reflexivity-v1":''',
            '''        if False:
            raise RegistryError(
                f"{label}.targets fact_id order must match input_fact_id "
                "followed by additional_fact_ids"
            )
    elif driver == "axeyum-lean-import/statement-reflexivity-v1":''',
        ),
        (
            "this driver's applicability/admission must stay in its closed set",
            '''            elif executor["driver"] == "axeyum-lean-kernel/authored-declaration-v1":
                # Fragment-agnostic like modeq-family-multi-target-v1 (this
                # driver is not tied to Int specifically -- a future
                # hand-authored Nat closure is the same shape), but the proof
                # itself runs entirely inside this repository's own kernel
                # crate, never through the importer.
                if (''',
            '''            elif executor["driver"] == "axeyum-lean-kernel/authored-declaration-v1":
                # Fragment-agnostic like modeq-family-multi-target-v1 (this
                # driver is not tied to Int specifically -- a future
                # hand-authored Nat closure is the same shape), but the proof
                # itself runs entirely inside this repository's own kernel
                # crate, never through the importer.
                if False and (''',
        ),
    ],
)


# --------------------------------------------------------------------------
# `ledger-coverage` — independent validation that curated and registered
# counters measure distinct properties and cannot silently swap meaning.
#
# The incident that prompted this was a demonstration that a VACUOUS fixture —
# a fact not in the registered population — was used as "proof" the counter
# moved. Deleting this control would let a future author swap in a similarly-
# vacuous fixture and the guard would fire at exactly the wrong time: when the
# counter did NOT move and the author could not see why.
#
# This suite has two fixtures: one in-population fact that is generated-unreviewed,
# and one in-population fact that is curated. The guards assert both memberships
# explicitly, so a future author cannot repeat the vacuity trap.
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# `ledger-coverage` -- ONE suite. There were TWO `SUITES["ledger-coverage"]`
# assignments in this file (2026-09-06), 300 lines apart; the second
# silently replaced the first, so its seven guards had never run. Both
# halves are merged below. The shape is the additive-merge hazard
# CLAUDE.md warns about, one level up from source: `scripts/lane-merge-
# additive.py` keeps both sides of a Rust file, and for a dict assignment
# "keeping both sides" parses fine and discards one.
#
# The suite covers three things: the join (which fact is about which
# theorem), the curated/registered split, and -- since ADR-1674 -- the
# `--ratchet` gate.
# --------------------------------------------------------------------------

SUITES["ledger-coverage"] = (
    "scripts/gen-ledger-coverage.py",
    Unittest("scripts.tests.test_gen_ledger_coverage"),
    [
        # F:real-lattice-is-constructed-axiom-free's literal "TODO: the
        # formal statement..." placeholder otherwise parses as a declared
        # name "TODO" -- a checker-that-cannot-fail shape one layer removed
        # (a placeholder read as real data). Kills exactly
        # `test_placeholder_todo_statement_is_not_treated_as_a_declared_name`.
        (
            "placeholder ALL-CAPS statement heads are not declared names",
            "        if match and not match.group(1).isupper():",
            "        if match:",
        ),
        # An explicit `kernel_theorem: null` means "no single subject" and
        # must stop resolution rather than fall through to the
        # statement/checker_command tiers -- the exact collision
        # (`F:complex-mul-assoc` / `F:complex-ring-constructed-axiom-free`
        # both extracting `Complex.mul_assoc`) this field exists to prevent.
        # Kills exactly
        # `test_explicit_field_null_means_no_single_subject_and_does_not_fall_through`.
        (
            "an explicit null kernel_theorem stops resolution, not falsy-skipped",
            '    if "kernel_theorem" in formal:',
            '    if formal.get("kernel_theorem"):',
        ),
        # `axeyum.string.2.*` names carry no capitalised namespace segment,
        # so without this case-first check `"axeyum".split(...)` would match
        # nothing in NAMESPACE_TO_PRELUDE and silently misfile every string-
        # prelude theorem under `logic`. Kills exactly
        # `test_string_prelude_has_no_capitalised_namespace`.
        (
            "string-prelude names are recognised before the namespace split",
            '    if name.startswith("axeyum.string."):',
            "    if False:",
        ),
        # A theorem name printed with two different footprint sizes across
        # nested prelude groups means the inventory tool's own output is
        # internally inconsistent -- silently picking the last one would
        # hide that rather than fail the gate. Kills exactly
        # `test_disagreeing_footprint_sizes_for_the_same_name_is_an_error`.
        (
            "disagreeing footprint sizes for one theorem name is an error",
            "        if previous is not None and previous != size:",
            "        if False:",
        ),
        # Zero inventory rows must be a hard error, not an empty (and
        # therefore vacuously "fully covered") denominator -- the debug-
        # build SIGABRT / missing --include-constructed trap CLAUDE.md
        # documents. Kills exactly
        # `test_zero_rows_is_an_error_not_a_silent_empty_denominator`.
        (
            "an empty theorem inventory is an error, not a silent zero",
            "    if not footprints:",
            "    if False:",
        ),
        # Only `proof_route == kernel-lean` facts are joined -- an
        # `smt-term-level` or `open` fact makes no claim this kernel's own
        # environment could corroborate. Kills exactly
        # `test_non_kernel_route_facts_are_not_joined`.
        (
            "only kernel-lean facts are joined against the kernel inventory",
            '        if fact.get("proof_route") not in KERNEL_ROUTES:',
            "        if False:",
        ),
        # Only `proved`/`computed` facts are joined -- an `open` fact
        # establishes nothing yet. Kills exactly
        # `test_open_facts_are_not_joined`.
        (
            "only established (proved/computed) facts are joined",
            '        if fact.get("epistemic_status") not in OURS_ESTABLISHED:',
            "        if False:",
        ),
        (
            "is_curated returns false for generated-unreviewed provenance",
            '    curation = provenance.get("curation")\n    # If curation field is missing or not "generated-unreviewed", it\'s curated\n    return curation != "generated-unreviewed"',
            '    curation = provenance.get("curation")\n    # If curation field is missing or not "generated-unreviewed", it\'s curated\n    return curation == "generated-unreviewed"',
        ),
        (
            "is_curated recognizes the \"generated-unreviewed\" marker",
            '    return curation != "generated-unreviewed"',
            '    return True',
        ),
        (
            "curated counter tracks is_curated in join()",
            '        if is_curated(fact):\n            result.curated.setdefault(name, []).append(fid)\n            result.curated_facts += 1',
            '        if not is_curated(fact):\n            result.curated.setdefault(name, []).append(fid)\n            result.curated_facts += 1',
        ),
        (
            "curated counter is reported in build_document",
            '"curated": len(curated_names),',
            '"curated": 0,',
        ),
        # ------------------------------------------------------------------
        # ADR-1674 -- the `--ratchet` gate. `--check` alone only proves the
        # committed artifact matches a fresh generation, which a regeneration
        # satisfies however far coverage has fallen.
        # ------------------------------------------------------------------
        # The ratchet's population is the INTERSECTION of the kernel's own
        # theorem inventory with the names facts claim. Dropping the
        # intersection would let a fact naming a declaration the kernel does
        # not carry enlarge the covered set -- a ratchet satisfiable by
        # writing facts about theorems that do not exist. Kills exactly
        # `test_a_fact_naming_a_theorem_the_kernel_lacks_adds_no_name`.
        (
            "the registered population is intersected with the kernel inventory",
            "    return sorted(name for name in footprints if name in join_result.registered)",
            "    return sorted(join_result.registered)",
        ),
        # The ratchet must actually compute the lost set. Returning nothing is
        # the canonical checker-that-cannot-fail. Kills exactly
        # `test_a_baselined_name_no_longer_registered_is_reported`.
        (
            "ratchet_lost reports baselined names that are no longer registered",
            "    return sorted(baseline_names - registered_now)",
            "    return []",
        ),
        # The EXIT STATUS must depend on the finding: computing `lost`
        # correctly and then returning 0 is the same defect one layer down.
        # Kills exactly
        # `test_exits_one_when_the_fact_registering_a_baselined_name_is_gone`.
        (
            "a lost baselined theorem makes the gate exit non-zero",
            "        if lost:",
            "        if False:",
        ),
        # An empty `registered` list in the baseline is a ratchet that cannot
        # fail -- nothing can be lost from the empty set. Kills exactly
        # `test_an_empty_registered_list_is_an_error_not_a_ratchet_that_cannot_fail`.
        (
            "an empty baseline is refused rather than silently passing",
            "    if not isinstance(names, list) or not names:",
            "    if not isinstance(names, list):",
        ),
        # A missing baseline file must be an error, not an absent-therefore-
        # green gate. Kills exactly
        # `test_a_missing_baseline_is_an_error_not_a_silent_pass`.
        (
            "a missing baseline file is an error, not an absent-therefore-green gate",
            "    if not BASELINE.is_file():",
            "    if False:",
        ),
        # `characterization` and `list` post-date `prelude_of`'s map; without
        # their cases all 151 of their theorems fall through to the `logic`
        # catch-all. Kills exactly
        # `test_algs_namespace_is_characterization_not_logic` (and its three
        # namespace siblings -- one map, one behaviour).
        (
            "the characterization/list namespaces are not swept into logic",
            '    "Alg": "characterization",\n    "AlgS": "characterization",\n    "CatS": "characterization",\n    "List": "list",',
            "",
        ),
    ],
)



SUITES["absence-claims"] = (
    "scripts/check-absence-claims.py",
    Unittest("scripts.tests.test_check_absence_claims"),
    [
        (
            "G1 an `absent:` claim whose declaration is present",
            '            if marker.kind == "absent" and present:',
            "            if False:",
        ),
        (
            "G2 the spelling-normalized fallback (snake_case vs camelCase)",
            "        hit = self.normalized.get(normalize_spelling(name))",
            "        hit = None",
        ),
        (
            "G3 a `was-absent:` record pointing at a declaration that is gone",
            '            elif marker.kind == "was-absent" and not present:',
            "            elif False:",
        ),
        (
            # Reordering the regex alternation is an EQUIVALENT mutant --
            # leftmost-first still cannot match `absent` at the `w` of
            # `was-absent` -- so it survives without meaning anything. The real
            # hazard is the one CLAUDE.md's `AxNat`/`Nat` entry describes:
            # comparing the kind by substring instead of by equality, which
            # silently reads every historical record as a live claim.
            "G4 the marker kind is compared by equality, not substring",
            '            if marker.kind == "absent" and present:',
            '            if "absent" in marker.kind and present:',
        ),
        (
            "G5 a marker naming a root the authority does not carry",
            "            if root not in authority.roots:",
            "            if False:",
        ),
        (
            "G6 the stale-projection floor",
            "    if len(exact) < floor:",
            "    if False:",
        ),
        (
            "G7 the projection-row shape",
            "        if len(fields) < 4:",
            "        if False:",
        ),
        (
            "the authority tool's own exit status",
            "    if proc.returncode != 0:",
            "    if False:",
        ),
        (
            "G8 a marker that names nothing",
            "    if not names:",
            "    if False:",
        ),
        (
            "G9 a marker naming something that is not a declaration name",
            "        if not DECL_RE.fullmatch(name):",
            "        if False:",
        ),
        (
            "G10 vacuity: zero files scanned",
            "    if not files:",
            "    if False:",
        ),
        (
            "G11 vacuity: zero claim sites detected",
            "    if not sites:",
            "    if False:",
        ),
        (
            "G12 vacuity: zero markers",
            "    if not markers:",
            "    if False:",
        ),
        (
            "G13 the unexpirable-claim budget",
            "    if len(bare_named) > budget:",
            "    if False:",
        ),
        (
            "G14 claim names derive from the authority, not a literal root list",
            '        return tuple(n for n in self.candidates if n.split(".", 1)[0] in authority.roots)',
            "        return tuple(self.candidates)",
        ),
        (
            "G15 a stale exclusion (a carve-out for a path that is gone)",
            '        if not (root / entry["path"]).exists()',
            "        if False",
        ),
        (
            "G16 an exclusion without a written reason",
            "        if not isinstance(reason, str) or not reason.strip():",
            "        if False:",
        ),
        (
            "the exclusion actually skips the file",
            "            if path.relative_to(root).as_posix() in excluded:",
            "            if False:",
        ),
        (
            "G17 Rust claims are read from comments only",
            "        return bool(RUST_COMMENT_RE.match(line))",
            "        return True",
        ),
        (
            "G19 a marker quoted in a code span is documentation, not a claim",
            '    masked = CODE_SPAN_RE.sub(" ", line)',
            "    masked = line",
        ),
        (
            "G20 a marker inside a code fence is documentation, not a claim",
            "            if FENCE_RE.match(line):\n                in_fence = not in_fence",
            "            if FENCE_RE.match(line):\n                in_fence = in_fence",
        ),
        (
            "quoted markers are counted rather than silently dropped",
            '            quoted += len(MARKER_RE.findall("".join(CODE_SPAN_RE.findall(line))))',
            "            quoted += 0",
        ),
        (
            # A marker attaches to its own BLOCK. Gathering names file-wide
            # would silence a claim a paragraph away that the marker never
            # answered -- the exact defect the 133-ledger-uc.md stale claim
            # had in reverse (a correct marker one blank line too far).
            "a marker attaches to its own block",
            '            marker_scan = "\\n".join(marker_scan_line(rel, line) for line in block)',
            '            marker_scan = "\\n".join(marker_scan_line(rel, line) for line in lines)',
        ),
        (
            # ADR-1250. A marker is an HTML COMMENT, so it is legitimately
            # multi-line, and one carrying a note wraps at the same column as
            # the prose around it. Without DOTALL the body's `.*?` stops at the
            # newline and such a marker matches NOTHING -- not merely
            # unattached, INVISIBLE, in all three readers at once. That is a
            # marker that cannot attach: the mirror of a checker that cannot
            # fail, leaving `--update-budget` as the only way to retire a
            # resolved claim.
            "G25 a marker may be written across lines",
            "    re.IGNORECASE | re.DOTALL,",
            "    re.IGNORECASE,",
        ),
        (
            # A marker wrapped inside a `//!` doc comment carries `//!` at the
            # head of every continuation line. Left in place it lands in the
            # names field and the marker is rejected as malformed -- so the
            # Rust surface would support only single-line markers while the
            # Markdown surface supported both.
            "G26 a wrapped Rust comment prefix is not part of a marker's names",
            '        masked = RUST_COMMENT_PREFIX_RE.sub("", masked)',
            "        masked = masked",
        ),
        (
            # The census locates a claim by index into the marker-stripped
            # body, so collapsing an N-line marker to one space shifts every
            # later line in that block by N-1 and the gate names the wrong
            # source line -- pointing a reader at prose that carries no claim.
            "G27 stripping a marker keeps its newlines",
            '    return " " + "\\n" * match.group(0).count("\\n")',
            '    return " "',
        ),
        (
            "G21 a claim's subjects are the names in its OWN unit",
            "    for piece in SENTENCE_SPLIT_RE.split(text):",
            "    for piece in [text]:",
        ),
        (
            "G22 a colon does not end a claim unit",
            'SENTENCE_SPLIT_RE = re.compile(r"(?<=[.!?])\\s")',
            'SENTENCE_SPLIT_RE = re.compile(r"(?<=[.!?:;])\\s")',
        ),
        (
            "G23 a table row / list item is its own claim unit",
            'RECORD_MD_RE = re.compile(r"^\\s*(?:\\||[-*+]\\s|\\d+[.)]\\s)")',
            'RECORD_MD_RE = re.compile(r"(?!x)x")',
        ),
        (
            "G23 a wrapped item's continuation lines stay with it",
            "        if chunk and record_re.match(line):",
            "        if chunk:",
        ),
        (
            "G24 a marker only silences a claim it NAMES",
            "                annotated = exact_hit or normalized_hit",
            "                annotated = bool(marker_names)",
        ),
        (
            "G24 the marker match falls back to the normalized spelling",
            "                annotated = exact_hit or normalized_hit",
            "                annotated = exact_hit",
        ),
        (
            "--update-budget reports that the number moved",
            "        if recorded != counted:",
            "        if False:",
        ),
        (
            "G18 the exit status depends on the finding",
            "        return 0\n    return 1",
            "        return 0\n    return 0",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nursery-refill-ceiling` — ADR-0616. R3 used to compare a FLAT COUNT of the
# extension manifest against 214, so re-attesting a row bought nothing and the
# ADR's own stated exit ("when it binds, re-attest") could not be taken. The
# comparison now counts by attestation.
#
# Two mutants are load-bearing in opposite directions, and neither is "does a
# bound exist":
#   * dropping the extension's attested rows from `attested_cohort` reverts the
#     promotion, and is killed ONLY by the case where an attested row buys the
#     headroom an unattested one does not;
#   * dropping `not_elaborable` from `unattested_cohort` promotes a string Lean
#     REFUSED, and is killed ONLY by the case that supplies its weight from that
#     bucket.
#
# The plain comparison `unattested > attested` is deliberately not mutated to a
# no-op: two cases assert it fires and both would die, which measures nothing
# the two mutants above do not already measure more precisely.
# --------------------------------------------------------------------------

SUITES["nursery-refill-ceiling"] = (
    "scripts/gen-autogenesis-nursery-refill.py",
    Unittest("scripts.tests.test_gen_autogenesis_nursery_refill"),
    [
        (
            "an ATTESTED extension row counts toward the attested cohort",
            '    return len(v1_evaluation) + len(validation.get("attested", []))',
            "    return len(v1_evaluation)",
        ),
        (
            "a Lean-REFUSED row counts as unattested, never as headroom",
            '    return (len(validation.get("unattested", []))\n'
            '            + len(validation.get("not_elaborable", [])))',
            '    return len(validation.get("unattested", []))',
        ),
        (
            "an ingested run must name the PINNED Mathlib commit",
            '        if record.get("mathlib_commit") != SOURCE_COMMIT:',
            "        if False:",
        ),
        (
            "an ingested run whose negative control was ACCEPTED is refused",
            '        if record.get("negative_control_rejected") is not True:',
            "        if False:",
        ),
        (
            "a partly-attested cohort reports both populations, not just one",
            '            f"{attested} of {total} statements carry the same real-Lean "',
            '            f"{attested} of {attested} statements carry the same real-Lean "',
        ),
        (
            "an UNRUN cohort is still described as quotation grade",
            '            f"These {total} statements carry the quotation grade, not v1\'s "\n'
            '            f"real-Lean round-trip attestation; the two must not be reported "\n'
            '            f"together as one attested population.")',
            '            f"These {total} statements carry the same real-Lean "\n'
            '            f"round-trip attestation as nursery-v1\'s 214.")',
        ),
        (
            "the dependency-component gap survives full attestation",
            '        "Attestation does not make this an evaluation population equivalent to "\n'
            '        "nursery-v1\'s. v1 freezes partitions against declared dependency weak "\n'
            '        "components (policy.split_component_authority); here source_group is "\n'
            '        "the Mathlib defining module and no dependency-component analysis was "\n'
            '        "run, so a held-out row can share a component with a dispatchable one "\n'
            '        "and nothing in this manifest sees it. Attestation grades the "\n'
            '        "STATEMENT; this is a property of the ROW.",',
            '        "Attestation makes this equivalent to nursery-v1.",',
        ),
    ],
)


# --------------------------------------------------------------------------
# `nursery-refill-amendment` — ADR-0542 / ADR-0617. R10 ties a moved partition
# in `nursery-v2-extension.json` to a recorded breach in the amendment ledger.
#
# Before it, `frozen_partitions` froze `family_partitions`, so the manifest was
# its own authority: a hand edit that moved a family AND recomputed
# `extension_sha256` regenerated perfectly clean with no amendment anywhere.
# The digest catches a careless edit, never a deliberate one. Found 2026-08-30
# while making the `natural-divisibility` amendment the holdout-isolation gate
# demands — there was nothing to record it against.
#
# Every mutant below reverts a check that had NO predecessor, so each kills
# exactly one case and none is shadowed by R6 or R8. Two earlier drafts of R10
# are NOT registered here because they could not be killed at all: comparing
# `assign_partitions()` against `preregistered_assignment()` makes the
# no-amendment and destination branches unreachable (the ledger is applied
# last, so the two agree by construction), and re-aiming R8 at
# `preregistered_assignment()` compares a function against the dict it derives
# from. Both are recorded in the source comments as measured dead ends.
# --------------------------------------------------------------------------

SUITES["nursery-refill-amendment"] = (
    "scripts/gen-autogenesis-nursery-refill.py",
    Unittest("scripts.tests.test_gen_autogenesis_nursery_refill"),
    [
        (
            "a moved partition with NO amendment is refused",
            "        if amendment is None:\n"
            "            if now != was:",
            "        if amendment is None:\n"
            "            if False:",
        ),
        (
            "an amendment whose `from` is not the preregistered partition",
            '        if amendment.get("from") != was:',
            "        if False:",
        ),
        (
            "an amendment whose `to` is not the manifest's partition",
            '        if amendment.get("to") != now:',
            "        if False:",
        ),
        (
            "an amended family may not be recycled into held-out",
            '        if now == "held-out":',
            "        if False:",
        ),
        (
            "a manifest with no preregistered freeze has nothing to check",
            '    partitions = manifest.get("preregistered_family_partitions")\n'
            "    if not isinstance(partitions, dict) or not partitions:",
            '    partitions = manifest.get("preregistered_family_partitions")\n'
            "    if False:",
        ),
        (
            "a missing amendment ledger is an error, not a quiet pass",
            "    if not SPLIT_POLICY.is_file():",
            "    if False:",
        ),
        (
            "a family amended twice has no defined origin",
            "        if family in by_family:",
            "        if False:",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nursery-refill-historical-draw` — ADR-1445.
#
# `select()` re-screened EVERY family on every invocation, so a divergence
# registered after a draw retroactively removed rows from it. Measured
# 2026-09-01: the ADR-1415 sweep took 31 drawn rows out of four families, 30 of
# them held-out, and `--check` went red with no legal remedy — un-registering a
# true divergence or deleting held-out rows are both forbidden.
#
# The mutants below are aimed at the failure this fix could EASILY have
# introduced, which is the opposite one: a freeze that simply copies recorded
# rows through is a checker that cannot fail, and the manifest becomes its own
# authority about its own rows (the R10 hole, one level down). So each F-guard
# has a case, and the first mutant deletes the freeze itself — killed by the
# twin that proves the regression control is not vacuous.
#
# NOT registered, because it cannot be killed: freezing `partition` alongside
# the pinned fields. That mutant makes `test_an_amendment_still_moves_a_frozen_family`
# fail, which is a KILL — but it is the guard being wrong rather than the guard
# being removed, so it belongs in the source comment (it is there) and not here.
# --------------------------------------------------------------------------

SUITES["nursery-refill-historical-draw"] = (
    "scripts/gen-autogenesis-nursery-refill.py",
    Unittest("scripts.tests.test_gen_autogenesis_nursery_refill"),
    [
        (
            "the membership freeze itself — without it a later divergence "
            "re-screens an already-drawn family",
            "        recorded = drawn.get(family)\n"
            "        if recorded is not None:",
            "        recorded = drawn.get(family)\n"
            "        if False:",
        ),
        (
            "F1 a drawn row absent from the pinned inventory",
            "        if record is None:\n"
            "            raise RefillError(\n"
            "                f\"F1 drawn row",
            "        if False:\n"
            "            raise RefillError(\n"
            "                f\"F1 drawn row",
        ),
        (
            "F2 a drawn row whose module now maps to another family",
            '        if module_family.get(record["module"]) != family:',
            "        if False:",
        ),
        (
            "F3 a drawn row that no longer re-derives from the pinned source",
            "        differing = sorted(field for field in PINNED_ENTRY_FIELDS\n"
            "                           if rebuilt[field] != row.get(field))",
            "        differing = []",
        ),
        (
            "F4 a drawn family recording the wrong number of rows",
            "    if len(recorded) != PER_FAMILY:",
            "    if False:",
        ),
        (
            "the drawn freeze's own digest check — a hand-edited manifest "
            "must not become the freeze",
            "    if digest(body) != recorded:\n"
            "        raise RefillError(\n"
            "            f\"{EXTENSION.name} does not match its own "
            "extension_sha256, so its \"\n"
            "            f\"recorded entries cannot be trusted as the drawn "
            "freeze\")",
            "    if False:\n"
            "        raise RefillError(\n"
            "            f\"{EXTENSION.name} does not match its own "
            "extension_sha256, so its \"\n"
            "            f\"recorded entries cannot be trusted as the drawn "
            "freeze\")",
        ),
        (
            "the drift report — the freeze must not make the thinning invisible",
            "        if reason is None:\n"
            "            continue",
            "        if True:\n"
            "            continue",
        ),
    ],
)


# --------------------------------------------------------------------------
# cas-substance (ADR-0622).
#
# The defect being guarded against is one level up from a weak checker: the
# `kernel-reconstructed` counter moved for a reconstruction whose kernel
# obligation was `poly_expr(X) = 1 * poly_expr(X)`, because the classifier read
# a PACKAGE NAME out of a checker_command and never looked at what the kernel
# was asked to check. So the controls here are aimed less at "does the guard
# reject" and more at "does the gate still DISTINGUISH the two kinds" -- three
# positive controls assert that an honest `combination`, a DISCLOSED `refl`,
# and an ordinary cas-internal fact are all accepted, because a gate that
# refused everything would satisfy every refusal test below and be useless.
# --------------------------------------------------------------------------

SUITES["cas-substance"] = (
    "scripts/check-cas-substance.py",
    Unittest("scripts.tests.test_check_cas_substance"),
    [
        (
            "G1 a kernel-reconstructed fact with no cas_substance block",
            "    if not isinstance(substance, dict):",
            "    if False:",
        ),
        (
            "G2 a shape outside the enumeration",
            "    if declared_shape not in SHAPES:",
            "    if False:",
        ),
        (
            "G3 no `certificate` key at all",
            '    if "certificate" not in substance:',
            "    if False:",
        ),
        (
            "G4 a certificate path that does not resolve",
            "            if not resolved.is_file():",
            "            if False:",
        ),
        (
            "G5 a declared shape disagreeing with the certificate's derived one",
            '                if derived["shape"] != declared_shape:',
            "                if False:",
        ),
        (
            "G6 a null certificate with no derivation_declined_reason",
            "            if not reason:",
            "            if False:",
        ),
        (
            "G7 a non-discriminating shape with no disclosure",
            '        if not (substance.get("disclosure") or "").strip():',
            "        if False:",
        ),
        (
            "G8 a non-discriminating shape with no disclosure_axiom_key",
            "        if not key:",
            "        if False:",
        ),
        (
            "G9 a disclosure key naming no axiom_footprint entry",
            "        elif key not in axiom_footprint_keys(fact):",
            "        elif False:",
        ),
        (
            "G10 shape `empty` registered at all",
            '    if declared_shape == "empty":',
            "    if False:",
        ),
        (
            "G11 a text-refl formal.statement declared as something else",
            '    if text_refl is True and declared_shape != "refl":',
            "    if False:",
        ),
        (
            "G12 a cas_substance block on a fact that is not kernel-reconstructed",
            '            if isinstance(fact.get("cas_substance"), dict):',
            "            if False:",
        ),
        # -- THE RATCHET (ADR-0699). The 2026-08-30 audit's third survivor:
        # every guard above passes a CONSISTENT downgrade, so a fact could lose
        # its kernel reconstruction, or vanish, and the gate stayed green with a
        # quietly smaller headline.
        (
            "R0 a missing ratchet file is refused",
            "    if recorded is None:",
            "    if False:",
        ),
        (
            "R0b a trimmed ratchet is refused by the absolute floor",
            "    if len(recorded) < args.min_reconstructed:",
            "    if False:",
        ),
        (
            "R0c a ledger below the absolute floor is refused",
            "    if kernel_reconstructed < args.min_reconstructed:",
            "    if False:",
        ),
        (
            "R1 a ratcheted fact that is no longer kernel-reconstructed",
            "        if fid not in current:",
            "        if False:",
        ),
        (
            "R2 a derived shape that became self-reported",
            '        if was_provenance == "derived" and now_provenance != "derived":',
            "        if False:",
        ),
        (
            "R3 a discriminating shape that became non-discriminating",
            "        if was_discriminating and not now_discriminating:",
            "        if False:",
        ),
        (
            "R4 the ratchet is CONSULTED at all",
            "    errors.extend(ratchet_errors(recorded, current))",
            "    pass",
        ),
    ],
)


# The derivation core is registered separately because it is a different
# subject FILE, and because its guards fail in the opposite direction from the
# gate's: a broken derivation does not refuse a good fact, it silently reports a
# refl-shaped obligation as a combination and the gate then agrees with it.
# Note D1 in particular -- no committed certificate has a zero cofactor today
# (measured 2026-08-30: 0 of 45 across all ten), so the real ledger cannot
# exercise that rule and only this control does.

SUITES["cas-substance-derivation"] = (
    "scripts/cas_substance.py",
    Unittest("scripts.tests.test_check_cas_substance"),
    [
        (
            "D1 a zero cofactor must not count as an active generator",
            "        i for i, cofactor in enumerate(cofactors) if not is_zero_poly(cofactor)",
            "        i for i, cofactor in enumerate(cofactors) if not False",
        ),
        (
            "D2 the cofactor must be the constant ONE, not merely a constant",
            "    return den != 0 and num == den",
            "    return den != 0",
        ),
        (
            "D3 the generator must be identical to the conclusion for `refl`",
            "        if is_constant_one_poly(cofactors[i]) and generator == concl_poly:",
            "        if is_constant_one_poly(cofactors[i]):",
        ),
        (
            "D4 a certificate is only as strong as its WEAKEST conclusion",
            "        weakest = min(",
            "        weakest = max(",
        ),
        (
            "D5 an unparseable statement yields no signal, never `clean`",
            "    return top if len(stack) == 1 else None",
            "    return top if len(stack) >= 1 else None",
        ),
    ],
)

# --------------------------------------------------------------------------
# `artifact-ownership` -- ADR-0652. One producer per generated artifact.
#
# Two of these mutants deliberately kill more than one case, and that is the
# structure of the gate rather than a weak suite: CTRL is DEFINED as "the RUNS
# machinery must reject a planted second writer", so blinding the RUNS
# comparison necessarily blinds CTRL as well. A suite in which those two died
# separately would be testing two comparisons, and there is only one.
#
# Kill sets are reported as measured, survivors included.
# --------------------------------------------------------------------------

SUITES["artifact-ownership"] = (
    "scripts/check-generated-artifact-ownership.py",
    Unittest("scripts.tests.test_check_generated_artifact_ownership"),
    [
        (
            "KEYS names a dropped top-level key",
            "missing = [k for k in artifact.required_keys if k not in doc]",
            "missing = []",
        ),
        (
            "KEYS names a dropped nested tier count",
            "gone = [k for k in keys if k not in block]",
            "gone = []",
        ),
        (
            "KEYS refuses a top level that is not an object",
            "    if not isinstance(doc, dict):",
            "    if False:",
        ),
        (
            "KNOWN names a script that is not classified",
            "for path in sorted(found - classified):",
            "for path in sorted(set()):",
        ),
        (
            "KNOWN names a classification that has gone stale",
            "for path in sorted(classified - found):",
            "for path in sorted(frozenset()):",
        ),
        (
            "READS rejects a declared reader that can write",
            "        if calls:",
            "        if False:",
        ),
        (
            "RUNS compares the artifact before and after each producer",
            "    if after != before:",
            "    if False:",
        ),
        (
            "RUNS catches a producer that DELETES the artifact",
            "    if not target.is_file():",
            "    if False:",
        ),
        (
            "CTRL reports an inert RUNS arm",
            "    if verdict is None:",
            "    if False:",
        ),
        (
            "OWNER requires byte-for-byte restoration from a perturbed copy",
            "    if restored != good:",
            "    if False:",
        ),
        # -- COVER, the DENOMINATOR. The audit's fourth finding: every arm
        # above is correct and derives what it needs from the tree, while
        # `GUARDED` itself was a hand-written literal of length one reported as
        # `artifacts=1`, so an artifact with a second producer and no entry was
        # structurally invisible.
        (
            "COVER a NEW multi-writer artifact must be guarded or recorded",
            "    for base in sorted(set(current) - recorded - guarded):",
            "    for base in sorted(set()):",
        ),
        # -- COVER's ARTIFACT IDENTIFICATION, distinct from its writer
        # over-approximation. Matching a basename as a bare substring made
        # `schema.json` a three-producer artifact out of two mentions of
        # `fact.schema.json` and `obstruction-graph.schema.json`, and COVER
        # demanded the fiction be recorded. Restoring the substring semantics
        # must kill the tests that name it.
        (
            "COVER takes the WHOLE dotted component, so a name that is a "
            "suffix of another is not attributed to it",
            r"(?<![A-Za-z0-9_.\-])([A-Za-z0-9_.\-]+\.json)(?![A-Za-z0-9_\-])",
            r"(?<![A-Za-z0-9_.\-])([A-Za-z0-9_\-]+\.json)(?![A-Za-z0-9_\-])",
        ),
        (
            "COVER refuses a name that CONTINUES past `.json`",
            r"([A-Za-z0-9_.\-]+\.json)(?![A-Za-z0-9_\-])",
            r"([A-Za-z0-9_.\-]+\.json)",
        ),
        (
            "COVER a stale candidate row is named",
            "    for base in sorted(recorded - set(current) - guarded):",
            "    for base in sorted(frozenset()):",
        ),
        (
            "COVER a missing candidate list is refused",
            "    if recorded is None:",
            "    if False:",
        ),
        (
            "COVER guarding satisfies the arm without a candidate row",
            "    for base in sorted(set(current) - recorded - guarded):",
            "    for base in sorted(set(current) - recorded):",
        ),
        (
            "COVER the candidate set needs TWO producers, not one",
            "        if len(naming) >= 2:",
            "        if len(naming) >= 1:",
        ),
        (
            "COVER a comment line is not a candidate",
            "        if line.strip() and not line.lstrip().startswith(\"#\")",
            "        if line.strip()",
        ),
        # -- INVOKES, the third classification (2026-09-02). The KNOWN arm
        # went red on `scripts/lane-merge-land.sh`, which names a guarded
        # artifact to clear a merge conflict on it and stage it, and then
        # regenerates it by calling the OWNER. `runs` would execute a merge
        # driver inside the ownership sandbox and `reads` is false for a
        # script that redirects and stages, so the arm is BY INSPECTION.
        #
        # The LAST mutant kills FOUR cases, and that is the structure of the
        # arm rather than a weak suite. Following bindings is not one of the
        # arm's guards; it is its REACHABILITY -- what lets a path bound into
        # an array and staged through a loop variable be judged at all. Every
        # case whose fixture binds a name therefore depends on it: the array
        # case, the binding-that-writes case, the vacuity case, and the
        # real-tree false-positive control, whose script is the array shape.
        # Removing it does not blind the arm, it makes the arm judge the
        # BINDING line and refuse the real script -- so the four deaths are
        # over-firing, not a shared blind spot. The six guards above each kill
        # exactly one. Kill sets are reported as measured.
        (
            "INVOKES a line reaching the artifact must be a staging line",
            "            if not STAGING.search(line):",
            "            if False:",
        ),
        (
            "INVOKES a redirection INTO the artifact is not staging, whatever "
            "else is on the line",
            "            if redirects_into(line, pat):",
            "            if False:",
        ),
        (
            "INVOKES an invoker must name the OWNER it regenerates with",
            "        if artifact.owner.path not in text:",
            "        if False:",
        ),
        (
            "INVOKES a classification that stages nothing is vacuous",
            "        if not staged:",
            "        if False:",
        ),
        (
            "INVOKES a binding that also writes is judged, not exempted",
            "                if binding and not WRITE_SHAPE.search(line):",
            "                if binding:",
        ),
        (
            "INVOKES a comment reaching the artifact executes nothing",
            '                if line.lstrip().startswith("#") or not pat.search(line):',
            "                if not pat.search(line):",
        ),
        (
            "INVOKES bindings are FOLLOWED, so a name reaching the artifact "
            "is judged wherever it is used",
            "                binding = FOR_BINDING.match(line) or NAME_BINDING.match(line)",
            "                binding = None",
        ),
    ],
)



# --------------------------------------------------------------------------
# `merge-hygiene` -- `scripts/check-merge-hygiene.sh`, which landed on
# 2026-08-30 with ZERO registered controls. The 2026-08-30 session audit named
# it first among five survivors: `ls scripts/tests/ | grep -c merge-hygiene`
# returned 0 against a positive control of 1 for `aggregate-scope`, so every
# guard in it was a survivor by definition however well it behaved by hand.
#
# The controls drive the SHIPPED script against a throwaway git repository via
# `AXEYUM_MERGE_HYGIENE_ROOT`, with stub generators whose exit status the
# scenario chooses. Nothing is re-implemented.
#
# Two of these mutants kill more than one test, and it is the structure of the
# gate rather than a weak suite: the marker branch is ONE `if`, and three
# scenarios (a `.rs` file, a bare `=======` in a fact file, a control suite)
# reach failure through it. Kill sets are reported as measured.
#
# M8/M9 are the two halves of the ADR-1512 guard and are deliberately split:
# M8 removes the failure branch (a stale `prelude_fields.rs` stops being
# reported) and M9 removes the exit-2 branch (a host without `rustfmt` starts
# being reported as drift). Each must kill exactly one test -- a single mutant
# over the whole block could not tell the two apart.
#
# M10/M11/M12 are the ADR-1511 amendment (2026-09-02), and they are split three
# ways for the same reason M8/M9 are two. The shape-duplicates guard has an
# exit code that means two different things: `check-shape-duplicates.py` exits
# 2 both for a malformed allowlist (a committed defect, must block) and for an
# absent-or-stale prebuilt binary (a fact about this host, must not). M11
# removes the marker condition, so an unanswerable run starts blocking; M12
# removes the marker requirement's discrimination, so a malformed allowlist
# starts being swallowed as `skipped`. A single mutant over the whole block
# would report a kill without saying which direction is guarded, and the
# direction that matters most is the one that fails SILENTLY.
# --------------------------------------------------------------------------

SUITES["merge-hygiene"] = (
    "scripts/check-merge-hygiene.sh",
    Unittest("scripts.tests.test_check_merge_hygiene"),
    [
        (
            "M1 conflict markers in tracked files fail the gate",
            'if [ "$markers" -ne 0 ]; then',
            "if false; then",
        ),
        (
            "M2 a bare `=======` counts as a marker",
            "marker_re='^(<<<<<<< |>>>>>>> |={7}$)'",
            "marker_re='^(<<<<<<< |>>>>>>> )'",
        ),
        (
            "M3 the exemption is fixtures/, not the whole controls directory",
            "':!scripts/tests/fixtures/*'",
            "':!scripts/tests/*'",
        ),
        (
            "M4 a duplicate ADR number fails the gate",
            "if ! adr_out=$(python3 scripts/gen-adr-index.py --check 2>&1); then",
            "if false; then",
        ),
        (
            "M5 the ADR checker's own output is reported",
            """printf '%s\\n' "$adr_out" | /usr/bin/grep -E 'ADR_INDEX' | sed 's/^/    /'""",
            "true",
        ),
        (
            "M6 a stale generated file fails the gate",
            "if ! plan_out=$(python3 scripts/gen-plan.py --check 2>&1); then",
            "if false; then",
        ),
        (
            "M7 a stale creal STEPS table fails the gate",
            "if ! creal_out=$(python3 scripts/creal-declare-deps.py "
            "--check --strict --self-check 2>&1); then",
            "if false; then",
        ),
        (
            "M8 a stale Python prelude field table fails the gate",
            'elif [ "$py_fields_rc" -ne 0 ]; then',
            "elif false; then",
        ),
        (
            "M9 exit 2 (no rustfmt) is SKIPPED, not a failure",
            'if [ "$py_fields_rc" -eq 2 ]; then',
            "if false; then",
        ),
        (
            # Lane `shape-census`: widening the exit-2 arm to swallow every
            # nonzero status must split the two census scenarios -- the stale
            # run must die, the unanswerable run must survive. (Was M7 on that
            # lane's branch; renumbered at merge, three lanes appended here.)
            "M10 a stale shape census fails the gate, and exit 2 does not",
            'elif [ "$census_rc" -eq 2 ]; then',
            'elif [ "$census_rc" -ne 0 ]; then',
        ),
        (
            "M11 a reported duplicate declaration group fails the gate",
            'elif [ "$shape_dupes_rc" -ne 0 ]; then',
            "elif false; then",
        ),
        (
            "M12 an absent/stale prebuilt index is SKIPPED, not a failure",
            'if [ "$shape_dupes_rc" -eq 2 ] && [ -n "$shape_dupes_marker" ]; then',
            'if [ "$shape_dupes_rc" -eq 99 ]; then',
        ),
        (
            "M13 exit 2 WITHOUT the UNAVAILABLE marker still blocks",
            '[ "$shape_dupes_rc" -eq 2 ] && [ -n "$shape_dupes_marker" ]',
            '[ "$shape_dupes_rc" -eq 2 ]',
        ),
        (
            "M14 the opt-out is honoured and reported",
            'if [ "${AXEYUM_SKIP_SHAPE_DUPLICATES:-0}" = "1" ]; then',
            "if false; then",
        ),
        (
            # ADR-1550 (lane `partition-edge-gate`). Split the same two ways
            # M10 is: the blocking arm and the not-answerable arm are separate
            # decisions, and the one that fails SILENTLY is the second.
            "M15 a new partition-crossing edge fails the gate",
            'elif [ "$part_edges_rc" -eq 2 ]; then',
            'elif [ "$part_edges_rc" -ne 0 ]; then',
        ),
        (
            "M16 an unanswerable partition-edge check does NOT fail the gate",
            'if [ "$part_edges_rc" -eq 0 ]; then',
            'if [ "$part_edges_rc" -ne 1 ]; then',
        ),
        (
            # Lane `kernel-projection-regen` (2026-09-05). The projection's
            # own `--check` needs a debug kernel build (tens of minutes), so
            # this guard compares two numbers already on hand instead;
            # removing the comparison must kill exactly the stale-projection
            # test, leaving the current-projection and not-answerable
            # controls green (they never reach this branch either way).
            "M17 a stale kernel dependency projection fails the gate",
            'if [ "$kernel_projection_diff" -gt "$kernel_projection_tolerance" ]; then',
            "if false; then",
        ),
        (
            # Lane `hygiene-verdict` (2026-09-05): the finding in
            # evidence-and-checker-discipline.md, "A green summary line with
            # a guard that has no subject". `no-binary`/`stale-binary` stay
            # skip-compatible (host facts); only `tool-failed` -- a present,
            # fresh binary that still produced nothing -- is new. Mutating
            # this one condition away restores the old behaviour exactly, so
            # it must kill exactly the tool-failed test and leave the
            # no-binary/stale-binary/healthy-binary/opt-out controls green.
            "M18 a tool-failed shape-duplicates binary fails the gate "
            "(a guard with no subject, not a host fact)",
            'if [ "$shape_dupes_token" = "tool-failed" ]; then',
            "if false; then",
        ),
    ],
)


# --------------------------------------------------------------------------
# `partition-edges` -- `scripts/check-partition-edges.py`, the per-EDGE
# replacement for the component-level partition gate (ADR-1546 option 2,
# ADR-1550).
#
# This suite matters more than most, because the gate it supersedes for
# producer purposes is the one CLAUDE.md's rule was written about: it was kept
# green for four days by an exemption re-scoped 228 -> 230 -> 258 -> 274 to
# fit whatever it had just failed on. A replacement whose own guards were
# never driven to failure would be the same artifact with a newer date.
#
# EVERY MUTANT BELOW KILLS EXACTLY ONE TEST, and getting there changed the
# FIXTURES rather than the guards. M1 widens the "same partition" test to
# `False`, so every edge in the drawn population becomes a crossing; the first
# draft of the suite put a clean same-partition edge in nine fixtures and M1
# killed six of them. A mutant that kills six says less about the guard than
# one that kills the test whose subject it is, so only
# `one_crossing_and_one_clean` -- the fixture for the comparison itself --
# carries a clean edge now, and `one_crossing_only` serves the rest. Same for
# M4: the `new crossing blocks` scenario stopped asserting the baselined COUNT,
# because ignoring the baseline leaves that scenario's subject true and only
# the accept case is about the subtraction.
#
# M2 is the mutant this gate exists to make possible. `component_covered`
# holds every ordered pair a manifest's component exemption would suppress;
# the shipped line honours the per-edge amendments and nothing else, and M2
# unions the component pairs in. On the live tree that is not hypothetical:
# `component_exemptions_would_wave=154` of the 198 recorded crossings.
# --------------------------------------------------------------------------

SUITES["partition-edges"] = (
    "scripts/check-partition-edges.py",
    Unittest("scripts.tests.test_check_partition_edges"),
    [
        (
            "M1 an edge within one partition is not a crossing",
            "        if source == target:\n            return False",
            "        if source == target:\n            return True",
        ),
        (
            "M2 a component exemption is NOT honoured as an amendment",
            "    honoured = amendments\n",
            "    honoured = amendments | component_covered\n",
        ),
        (
            "M3 an amendment must name from/to/reason/date",
            'missing = [k for k in ("from", "to", "reason", "date")',
            "missing = [k for k in ()",
        ),
        (
            "M4 an edge already in the baseline is not a new violation",
            "    violations = [e for e in edges\n"
            "                  if not edge_is_amended(e, honoured, amendment_salt)\n"
            "                  and redacted_key(e, baseline_salt) not in baseline]",
            "    violations = [e for e in edges\n"
            "                  if not edge_is_amended(e, honoured, amendment_salt)\n"
            "                  and True]",
        ),
        (
            "M5 --record-baseline refuses to grow the baseline",
            "        if grew:",
            "        if False:",
        ),
        (
            "M6 no nursery manifest is UNANSWERABLE, not clean",
            "    if not manifests:",
            "    if False:",
        ),
        (
            "M7 --baseline without a baseline file says WHY it cannot answer",
            "    if not path.is_file():\n"
            "        raise Unanswerable(",
            "    if False:\n"
            "        raise Unanswerable(",
        ),
        (
            "M8 a fact drawn into two partitions is UNANSWERABLE",
            "            if fact_id in partition_of and partition_of[fact_id] != partition:",
            "            if False:",
        ),
        (
            "M9 the declined component exemptions are REPORTED, not merely unused",
            "    if violations or args.verbose:",
            "    if False:",
        ),
        (
            "M10 a repaired baseline edge is reported so the gain is locked in",
            "        repaired = sorted(baseline - {redacted_key(e, baseline_salt)\n"
            "                                      for e in edges})",
            "        repaired = []",
        ),
        (
            "M12 an amendment CLASS is re-derived from the live manifests",
            '        if target_partition != "longitudinal":',
            "        if False:",
        ),
        (
            "M13 an unrecognised class kills the amendment",
            "    if declared not in AMENDMENT_CLASSES:",
            "    if False:",
        ),
        (
            "M14 --record-baseline excludes the honoured amendments",
            "        return record(root, [e for e in edges\n"
            "                             if not edge_is_amended(e, amendments, amendment_salt)],\n"
            "                      manifests, partition_of, dependencies, previous)",
            "        return record(root, edges,\n"
            "                      manifests, partition_of, dependencies, previous)",
        ),
        # ADR-1564. The partition ROLES are read from the policy, and the
        # crossing rule is no longer "the endpoints differ". M17 restores the
        # old rule and must kill exactly one test -- which it can only do
        # because every OTHER scenario in the suite runs under the
        # PREREGISTERED policy (train evaluated) on purpose. A suite whose
        # fixtures all used the shipped roles could not tell "read from the
        # policy" from "the literal happens to have been updated".
        #
        # M19/M20's tests assert the MESSAGE, not just exit 2: four inputs
        # here are exit 2, and with M19 applied the empty-evaluation policy
        # still exits 2 through the blind check, so an exit-code-only test
        # would have survived it.
        (
            "M17 a training/evaluation pair is not a crossing",
            "        return peer not in self.evaluation\n",
            "        return True\n",
        ),
        (
            "M18 a BLIND partition is sealed in both directions",
            "        if peer in self.blind:\n",
            "        if False:\n",
        ),
        (
            "M19 a policy naming no evaluation partition is unanswerable",
            "    if not evaluation:\n        raise Unanswerable(",
            "    if False:\n        raise Unanswerable(",
        ),
        (
            "M20 blind_partitions may not be empty",
            "    if not blind or blind - evaluation:",
            "    if False:",
        ),
        (
            "M21 training and evaluation are disjoint roles",
            "    if training & evaluation:",
            "    if False:",
        ),
        (
            "M22 a manifest carrying no policy at all is unanswerable",
            "    if not found:\n        raise Unanswerable(",
            "    if False:\n        raise Unanswerable(",
        ),
        (
            "M23 two manifests disagreeing about the roles is unanswerable",
            "    if len(set(roles)) != 1:",
            "    if False:",
        ),
        # M11 KILLS TWO TESTS, AND THE SECOND ONE IS NOT AN ACCIDENT.
        # `redacted_key` is ONE rule with two readers: it decides what the
        # baseline records, and (ADR-1566) which representation an amendment
        # may name a blind endpoint in. Neutralising it therefore breaks both,
        # and the pair of kills is the coupling being visible rather than a
        # mutant with a vague subject. Retargeting M11 at `redacted_row` to
        # force a single kill was tried and is WORSE: it desynchronises the
        # written rows from the keys `record` and `render_baseline` compute,
        # so it kills three tests, two of them for a self-inconsistency the
        # shipped code cannot have. M29 below is the amendment half on its own.
        (
            "M11 a held-out endpoint is redacted before it is written to the "
            "baseline",
            '    frm = (digest_fact_id(edge["from"], salt)\n'
            '           if salt and edge["from_partition"] == "held-out" else edge["from"])\n'
            '    to = (digest_fact_id(edge["to"], salt)\n'
            '          if salt and edge["to_partition"] == "held-out" else edge["to"])',
            '    frm = edge["from"]\n'
            '    to = edge["to"]',
        ),
        (
            "M29 an amendment may name a blind endpoint in the REDACTED form",
            "    return (edge_key(edge) in amendments\n"
            "            or redacted_key(edge, salt) in amendments)",
            "    return edge_key(edge) in amendments",
        ),
        # ADR-1566. The `scored-evaluation-residue` class, one mutant per
        # clause. `ScoredEvaluationResidueTests` drives each from a REAL git
        # repository, because clause (b) is a question about the commit graph
        # and there is no honest way to fake the answer.
        #
        # M26 is the one worth reading twice. Its fixture satisfies every
        # OTHER clause -- scored row, scored family, scored record, edge after
        # the preregistration -- and differs only in which way the edge points.
        # That is only possible because clause (a) is written against the
        # edge's BLIND ENDPOINT rather than its source; written against the
        # source it would refuse the reversed edge too, and M26 would kill
        # nothing while looking exactly as present as it does now.
        (
            "M24 the class is keyed to the evaluation RECORD, never to a fact",
            "        if not isinstance(record_id, str) or record_id not in records:",
            "        if False:",
        ),
        (
            "M25 the blind endpoint must be a SCORED row of the record's family",
            "        if (context.families().get(blind_endpoint) != record.get(\"family\")\n"
            "                or blind_endpoint not in scored_ids):",
            "        if False:",
        ),
        (
            "M26 an edge INTO a blind row can never carry the class",
            "        if partition_of.get(source) not in blind or partition_of.get(target) in blind:",
            "        if False:",
        ),
        (
            "M27 the preregistration must PREDATE the edge that cites it",
            "        elif (not isinstance(protocol_commit, str)\n"
            "                or edge_commit is None\n"
            "                or not context.strictly_precedes(protocol_commit, edge_commit)):",
            "        elif False:",
        ),
        (
            "M28 a record that is not `scored` licenses nothing",
            "        if record.get(\"state\") != \"scored\":",
            "        if False:",
        ),
        # M30's subject is the ONE tolerance the class has: in a tree with no
        # version control the preregistration clause cannot be asked, so it is
        # skipped AND REPORTED. Asserting availability instead turns every such
        # tree -- the mutation harness's own copy, a lane snapshot, a fixture --
        # into a blanket refusal that reads like a finding about the ledger.
        (
            "M30 a tree with no version control REPORTS the skipped clause",
            "            done = self._git(\"rev-parse\", \"--is-inside-work-tree\")\n"
            "            self._git_available = (done is not None and done.returncode == 0\n"
            "                                   and done.stdout.strip() == \"true\")",
            "            self._git_available = True",
        ),
    ],
)


# --------------------------------------------------------------------------
# `creal-migrate-consumers` -- the workspace-wide consumer scan in
# `scripts/creal-migrate-registry.py`.
#
# The scan answers "would this move break something the rewriter cannot see?",
# and it exists because the answer was YES and nobody asked:
# `crates/axeyum-py/src/kernel/prelude_fields.rs` is generated, lives outside
# the kernel crate, names every `CRealPrelude` field, and the first migration
# batch left it addressing fields that had moved. Main stopped compiling.
#
# C1 is the refusal itself and kills four scenarios, because four scenarios
# reach the exit through one `sys.exit`. The rest are one apiece, and the two
# that matter most are the NEGATIVE controls (C2, C7): a scan that refused
# unconditionally would satisfy the refusal test and teach every lane to pass
# `--allow-external`. Kill sets are reported as measured.
# --------------------------------------------------------------------------

SUITES["creal-migrate-consumers"] = (
    "scripts/creal-migrate-registry.py",
    Unittest("scripts.tests.test_creal_migrate_registry"),
    [
        (
            "C1 an external consumer refuses the migration",
            "    sys.exit(1)",
            "    return",
        ),
        (
            "C2 files the rewriter WILL fix are not findings",
            "        if path in skip or not path.is_file():",
            "        if not path.is_file():",
        ),
        (
            "C3 an accessor in a COMMENT is not a finding",
            "        for m in accessor.finditer(cdd.strip_noise(raw)):",
            "        for m in accessor.finditer(raw):",
        ),
        (
            "C4 a rustdoc `CRealPrelude::<field>` link IS a finding",
            "        for m in doclink.finditer(raw):",
            "        for m in doclink.finditer(\"\"):",
        ),
        (
            "C5 --allow-external proceeds instead of refusing",
            "    if allow:",
            "    if False:",
        ),
        (
            "C6 a generated consumer is labelled GENERATED",
            '        kind = "GENERATED" if is_generated(path) else "hand-written"',
            '        kind = "hand-written"',
        ),
        (
            "C7 a clean tree is NOT refused (the vacuity control)",
            "    if not findings:",
            "    if False:",
        ),
    ],
)


# --------------------------------------------------------------------------
# `shell-antipatterns-scope` -- the SCAN SET of `check-shell-antipatterns.sh`.
#
# The 2026-08-30 session audit's fifth survivor. The gate's DETECTOR was
# verified in both directions by `scripts/tests/test-check-shell-antipatterns.sh`
# and is not re-tested here; what had no control at all was the gate's SCOPE.
# `git ls-files '*.sh'` never reached `hooks/pre-push` or `hooks/commit-msg`,
# and both violated -- including the nonzero-test-count guard this repository
# leans on hardest.
#
# Scope is the thing that reverts silently: narrowing the enumeration back to
# `*.sh` leaves every number in the summary line unchanged and every detector
# control green. So the first mutation is exactly that revert.
#
# Kill sets are reported as measured, survivors included.
# --------------------------------------------------------------------------

SUITES["shell-antipatterns-scope"] = (
    "scripts/check-shell-antipatterns.sh",
    Unittest("scripts.tests.test_check_shell_antipatterns_scope"),
    [
        (
            "S1 the scan set is derived, not the `*.sh` glob",
            'git ls-files -s | python3 -c',
            "git ls-files -s -- '*.sh' | python3 -c",
        ),
        (
            "S2 an executable file with a shell shebang is scanned",
            'if not head.startswith(b"100755 "):',
            "if True:",
        ),
        (
            "S2b a NON-executable file is not probed at all",
            'if not head.startswith(b"100755 "):',
            "if False:",
        ),
        (
            "S2c the first line must be a shell shebang",
            '    if SHEBANG.match(first.rstrip(b"\\r\\n") + b"\\n") or SHEBANG.match(first):',
            "    if True:",
        ),
        (
            "S3 `*.sh` files are scanned whatever their mode",
            'if path.endswith(".sh"):',
            "if False:",
        ),
        (
            "S4 a collapsed scan set is refused",
            'if [ "$scan_count" -lt "$MIN_SCAN" ]; then',
            "if false; then",
        ),
        (
            "S5 a required file absent from the scan set is refused",
            'if [ "$(grep -cxF "$required" "$scanned")" -eq 0 ]; then',
            "if false; then",
        ),
    ],
)


# --------------------------------------------------------------------------
# `aggregate-scope-failure` -- the FAILURE PATH of `check-aggregate-scope.sh`.
#
# The 2026-08-30 session audit's second survivor. Replacing
# `if [ -s "$new" ]; then` with `if false; then` left the whole registered
# suite green: all five registered controls test the NORMALIZER and none
# tested the gate's own decision to fail.
#
# `scripts/tests/test-check-aggregate-scope.sh` keeps the normalizer job.
# These scenarios drive the gate end to end on a synthetic tree via
# `AXEYUM_AGGREGATE_SCOPE_ROOT` -- hermetic, because the real tree costs
# 412 + 468 steps to enumerate and because the zero-side refusal cannot be
# reached on it at all.
#
# A1 is the survivor itself. A5 is the live normalizer bug fixed in the same
# change: `strip_wrappers` tested for a leading assignment with a quote-aware
# regex and stripped it with `line.split(" ", 1)`, which cuts inside the quotes.
#
# Kill sets are reported as measured, survivors included.
# --------------------------------------------------------------------------

SUITES["aggregate-scope-failure"] = (
    "scripts/check-aggregate-scope.sh",
    Unittest("scripts.tests.test_check_aggregate_scope"),
    [
        (
            "A1 an unrecorded divergence fails the gate",
            'if [ -s "$new" ]; then',
            "if false; then",
        ),
        (
            "A2 a side enumerating ZERO steps is refused with exit 2",
            'if [ "$sh_count" -eq 0 ] || [ "$just_count" -eq 0 ]; then',
            "if false; then",
        ),
        (
            "A3 a missing expectation file is refused",
            'if [ ! -f "$expected_file" ]; then',
            "if false; then",
        ),
        (
            "A4 the just-only arm of the comparison is compared at all",
            '  comm -13 "$sh_steps" "$just_steps" | sed \'s/^/just-only:     /\'',
            "  true",
        ),
        (
            "A5 a QUOTED environment assignment is stripped whole",
            '        assignment = re.match(r"^[A-Za-z_][A-Za-z0-9_]*=(\\"[^\\"]*\\"|\\S+)\\s+", line)',
            '        assignment = re.match(r"^[A-Za-z_][A-Za-z0-9_]*=\\S+\\s+", line)',
        ),
        (
            "A6 the strip consumes exactly what the regex matched",
            "        line = line[assignment.end():].strip()",
            '        line = line.split(" ", 1)[1].strip()',
        ),
    ],
)


# --------------------------------------------------------------------------
# holdout-adjacency (ADR-0763): ADR-0653's adjacency rule, as R11.
#
# The defect is the one this whole harness exists for, one arrow upstream.
# `guard()` carried ten rules and R9, the blindness screen, compares a
# candidate's Mathlib NAME against the kernel environment. ADR-0762 measured
# that a draw putting `Init.Data.Nat.Bitwise.Lemmas` and
# `Mathlib.Data.Nat.GCD.Basic` into HELD-OUT -- beside `natural-bitwise` and
# `natural-gcd`, both development -- is R9-clean 0/10 on each and returns
# `GUARD PASSED`. So a lane could author the ADR-0542 breach on purpose and
# see green.
#
# Two of the mutations below are aimed at the OPPOSITE failure, because it is
# the live risk: three consecutive draws have been declined, and a screen that
# refuses everything is indistinguishable from a broken flywheel. Dropping the
# library-root rule, the syntax filter or the plumbing rule each makes the
# screen refuse more, and each kills a false-positive control rather than a
# refusal test.
# --------------------------------------------------------------------------

SUITES["holdout-adjacency"] = (
    "scripts/check-holdout-adjacency.py",
    Unittest("scripts.tests.test_check_holdout_adjacency"),
    [
        (
            "the topic signal -- a shared module topic segment",
            "    if topic_hits:\n",
            "    if False:\n",
        ),
        (
            "the vocabulary signal -- rows about a published subject",
            "    if hit_rows > allowance:\n",
            "    if False:\n",
        ),
        (
            "the vocabulary allowance is a STRICT threshold",
            "    if hit_rows > allowance:\n",
            "    if hit_rows >= allowance:\n",
        ),
        (
            "a family may not be scored against itself",
            "    if family in published_rows:\n",
            "    if False:\n",
        ),
        (
            "a recorded review must still describe the environment",
            "        if recorded != env_hits:\n",
            "        if False:\n",
        ),
        (
            "a new held-out family with a non-empty sweep needs a review",
            "    elif require_disclosure and env_hits:\n",
            "    elif False:\n",
        ),
        (
            "the review DEMAND is scoped to draw time",
            "    elif require_disclosure and env_hits:\n",
            "    elif env_hits:\n",
        ),
        (
            "an acceptance that no longer matches the measurement",
            "    if accepted is not None and accepted.get(\"vocabulary_rows\") "
            "not in (None, hit_rows):\n",
            "    if False:\n",
        ),
        (
            "syntax is not mathematics",
            "    return any(p.search(constant) for p in SYNTAX_PATTERNS)\n",
            "    return False\n",
        ),
        (
            "a constant characteristic of many families is plumbing",
            "    return {c for c, k in seen.items() if k > ambient_families}\n",
            "    return set()\n",
        ),
        (
            "the leading module component is the library, not a topic",
            '    segments = module.split(".")[1:]\n',
            '    segments = module.split(".")\n',
        ),
        (
            "the environment sweep is deterministic over an unordered set",
            "    lowered = sorted((name, name.lower()) for name in env)\n",
            "    lowered = sorted(((name, name.lower()) for name in env), "
            "reverse=True)\n",
        ),
        (
            "a manifest contributing zero rows is an error, not a clean screen",
            '    if not counts["v1"] or not counts["extension"]:\n',
            "    if False:\n",
        ),
        (
            "an unreadable review file is not 'nothing to disclose'",
            "    if not isinstance(reviews, dict):\n",
            "    if False:\n",
        ),
        (
            "a same-draw development family counts as published",
            '        if new_partition.get(fam) in ("development", "train"):\n',
            "        if False:\n",
        ),
        (
            "only held-out families are screened",
            '        if new_partition.get(fam) != "held-out":\n',
            "        if False:\n",
        ),
        # ADR-1450. A `do-not-draw-held-out` row in the review file BINDS, and
        # until this landed nothing read `refused` at all: `screen_family`
        # looks up `reviews[family]`, so a refusal recorded under a MODULE name
        # was unreachable by every lookup the guard performed. Measured --
        # ADR-1100/ADR-1115 recorded `Mathlib.Data.Nat.Count` as
        # do-not-draw-held-out because our `Nat.countRange` already proves
        # several of its rows under other names; ADR-1430 then declared
        # `Nat.count` to open exactly that module for a held-out draw, and
        # every screen stayed green. Two of the four below aim at the OPPOSITE
        # failure, which is the live risk once a bar exists: a bar that applies
        # to development/train families would delete a 22-row dispatchable pool
        # for an argument that is only about blindness.
        (
            "a recorded do-not-draw-held-out verdict bars the draw",
            "    if blocked:\n        raise RefusalError(\n",
            "    if False:\n        raise RefusalError(\n",
        ),
        (
            "the recorded-refusal bar is scoped to held-out families",
            '                         if new_partition.get(f) == "held-out"]\n',
            "                         if True]\n",
        ),
        (
            "only a do-not-draw-held-out verdict bars, not any recorded note",
            '        if entry.get("verdict") != "do-not-draw-held-out":\n',
            "        if False:\n",
        ),
        (
            "an unreadable `refused` list is not 'nothing has been refused'",
            "    if not isinstance(refused, list):\n",
            "    if False:\n",
        ),
    ],
)


# --------------------------------------------------------------------------
# nursery-refill-adjacency (ADR-0763): R11's CALL SITE, not the screen.
#
# Deleting the call leaves every test in the suite above green: the screen
# stays correct and never runs. That is exactly the state ADR-0762 found the
# repository in, with the rule written down and nothing invoking it, so the
# call site needs its own control.
# --------------------------------------------------------------------------

SUITES["nursery-refill-adjacency"] = (
    "scripts/gen-autogenesis-nursery-refill.py",
    Unittest("scripts.tests.test_check_holdout_adjacency"),
    [
        (
            "R11 runs at all",
            "        _adjacency_screen(new_entries, env)\n",
            "        pass\n",
        ),
        (
            "a failure to LOAD the screen is a refusal, not a skip",
            '        raise RefillError(\n'
            '            "R11 the adjacency screen '
            '(scripts/check-holdout-adjacency.py) "\n',
            "        return  # noqa\n"
            '        raise RefillError(\n'
            '            "R11 the adjacency screen '
            '(scripts/check-holdout-adjacency.py) "\n',
        ),
    ],
)


# --------------------------------------------------------------------------
# declaration-spec (L3 phase D1, ADR-0965): the four pre-construction guards
# gen-declaration-spec.py runs over a declaration-spec file BEFORE any kernel
# construction is attempted, plus the dependency-consistency and
# empty-corpus checks added alongside them. Each mutation disables exactly
# one guard's reporting (not its surrounding control flow, which several
# guards share), so a mutation that "succeeds" here means one specific
# adversarial fixture (artifacts/declaration-spec/negative-fixtures/*.json)
# would silently validate.
# --------------------------------------------------------------------------

SUITES["declaration-spec"] = (
    "scripts/gen-declaration-spec.py",
    "scripts.tests.test_declaration_spec",
    [
        (
            "in-corpus duplicate name guard",
            "        violations.extend(check_in_corpus_duplicates(specs))\n",
            "        pass\n",
        ),
        (
            "cross-prelude duplicate name guard",
            "            violations.extend(check_cross_prelude_duplicates(specs, args.snapshot))\n",
            "            pass\n",
        ),
        (
            "dependency cycle guard",
            "        violations.extend(check_dependency_cycles(specs))\n",
            "        pass\n",
        ),
        (
            "phase order guard",
            "        violations.extend(check_phase_order(specs))\n",
            "        pass\n",
        ),
        (
            "dependency/const_ref consistency guard",
            "        violations.extend(check_dependency_consistency(specs))\n",
            "        pass\n",
        ),
        (
            "missing-phase guard (the reporting line, not the `if`, which a "
            "downstream KeyError would otherwise turn into a build failure "
            "rather than a silent pass)",
            '            violations.append(Violation("MISSING_PHASE", f"{where}: no \'phase\' field"))\n',
            "            pass\n",
        ),
        (
            "empty-corpus guard (zero spec files found)",
            '        print("GUARD:EMPTY_CORPUS no spec files found -- nothing was checked", file=sys.stderr)\n',
            '        print("GUARD:MUTATED this text deliberately omits the phrase this test checks for", file=sys.stderr)\n',
        ),
    ],
)

SUITES["l0-gate-enforcement"] = (
    "scripts/check-l0-gate-enforcement.py",
    "scripts.tests.test_l0_gate_enforcement",
    [
        # Measured 2026-08-31: all seven L0 safety gates ran in NO automated
        # context -- 0 references in ci.yml, hooks/pre-push and local-ci.sh
        # against positive controls of 44, 28 and 10 `scripts/` references in
        # those same files. Each guard below must be killed by exactly the one
        # test that names it; the acceptance test
        # (`test_committed_tree_passes`) is what kills a guard rewritten so it
        # can never fire, and must keep passing for every mutation here.
        (
            "a gate absent from CI is refused",
            "        if not hits:                                              # GUARD:G1",
            "        if False:",
        ),
        (
            "an L0 step with continue-on-error is refused",
            "            if coe:                                               # GUARD:G2",
            "            if False:",
        ),
        (
            "an L0 command spelled `|| true` is refused",
            "            if SWALLOW.search(block):                             # GUARD:G3",
            "            if False:",
        ),
        (
            "a cheap gate absent from pre-push is refused",
            "        if gate not in code:                                      # GUARD:G4",
            "        if False:",
        ),
        # G5 is the finding this lane exists for: below the Rust/TOML early
        # exit, a push touching only artifacts/ or docs/ -- exactly what these
        # gates protect -- is gated by nothing.
        (
            "an L0 block below the pre-push early exit is refused",
            "        if last > exit_at:                                        # GUARD:G5",
            "        if False:",
        ),
        (
            "a pre-push block with no failure branch is refused",
            "    if SWALLOW.search(prepush_text) or \"L0 gate rejected this push\" not in prepush_text:",
            "    if False:",
        ),
        # G7/G8 close the third context this lane's own task named:
        # scripts/local-ci.sh -- ci.yml calls it "the authoritative gate for
        # main" and it ran none of the seven either, until this lane wired
        # them in with the file's own `run <cmd> || rc=$?` idiom.
        (
            "a gate absent from local-ci.sh is refused",
            "        if not gate_lines:                                        # GUARD:G7",
            "        if False:",
        ),
        (
            "a local-ci.sh gate call missing `|| rc=$?` is refused",
            "        if not any(RC_CAPTURE.search(ln) for ln in gate_lines):    # GUARD:G8",
            "        if False:",
        ),
    ],
)

SUITES["curriculum-bucket-cohesion"] = (
    "scripts/measure-curriculum-kernel-coverage.py",
    "scripts.tests.test_curriculum_bucket_cohesion",
    [
        # ADR-1215. The curriculum classifier attributes by NAME against an
        # ordered pattern table whose tail entries are catch-alls, so a
        # declaration attributed to the WRONG bucket is attributed, counted,
        # and invisible -- twice in two days (ADR-1140 `det2|det3`, ADR-1205
        # `gauss_fold_injective`). Each mutation below removes one of the
        # three guards or one of the two input refusals; the suite's two
        # RED cases replay the historical pattern tables against a slice of
        # the real projection, and its control asserts the SHIPPED table is
        # green on the same slice -- so a guard that fired on everything
        # would not pass.
        (
            "G1: an unpinned split bucket set is refused",
            "            if splits.get(key) != nodes:",
            "            if False:",
        ),
        (
            "G2: an unpinned pure-catch-all family is refused",
            "                if families.get(key) != node:",
            "                if False:",
        ),
        (
            "G3: a stale split pin is refused",
            "    for key in sorted(set(splits) - seen_split):",
            "    for key in sorted(set() - seen_split):",
        ),
        (
            "G3: a stale family pin is refused",
            "    for key in sorted(set(families) - seen_family):",
            "    for key in sorted(set() - seen_family):",
        ),
        # The floor is what keeps G2 from reddening on ordinary new work. A
        # floor of 1 turns every single-declaration family in a carrier
        # bucket into a finding, which is the design the brief for this lane
        # ruled out ("disabled within a week").
        (
            "the family floor bounds G2's false positives",
            "FAMILY_FLOOR = 8",
            "FAMILY_FLOOR = 1",
        ),
        # `det2`, `det3` and `det` must be ONE family or ADR-1140's exact
        # shape -- a pattern naming the numbered instances while the general
        # construction grows past them -- never produces a split at all.
        (
            "trailing digits are stripped from a name stem",
            '    return carrier, (stem.rstrip("0123456789") or stem)',
            "    return carrier, stem",
        ),
        # `Nat.gaussFold` and `Nat.gauss_neg_count_succ` must be ONE family:
        # this kernel spells a single mathematical family both ways, and a
        # guard keyed on the raw spelling sees two families and compares
        # neither.
        (
            "camelCase folds into the same stem as snake_case",
            "    words = _STEM_WORDS.findall(first)",
            "    words = [first]",
        ),
        # A short projection makes a newly-landed family look like it was
        # always in the catch-all -- the failure these guards exist to catch,
        # arriving through the INPUT rather than the table.
        (
            "a stale or truncated projection is refused",
            "PROJECTION_FLOOR = 2500",
            "PROJECTION_FLOOR = 0",
        ),
        # A missing pin file reads as an EMPTY pin, which is right for a
        # hand run and catastrophic for the gate: every guard would examine
        # nothing and exit 0.
        (
            "--require-pin refuses a missing pin file",
            "    if args.require_pin and not os.path.isfile(args.cohesion_pin):",
            "    if False:",
        ),
    ],
)


# --------------------------------------------------------------------------
# `prelude-inventory-ownership` -- the gate that reads a prelude's inventory
# from the AUTHORITY rather than from a namespace prefix.
#
# Every "every X is checked and axiom-free" test in the kernel was fixed once
# already (the `creal` array that found twelve unchecked declarations), and each
# fix filters `kernel.environment()` by a NAMESPACE PREFIX that is itself a
# hand-written literal. Measured 2026-08-31, 27 introduced declarations sit
# outside their introducing prelude's filter and seven are reached by no
# completeness guard at all.
#
# The mutations below each remove one guard of the replacement gate. The suite
# they run is the cheap control module (`logic` + `nat` only, ~5 s); the gate
# itself builds ten preludes and takes ~180 s, which no mutation loop can pay.
# --------------------------------------------------------------------------

SUITES["prelude-inventory-ownership"] = (
    "crates/axeyum-lean-kernel/src/cross_prelude_collision_tests.rs",
    Cargo(
        (
            "-p",
            "axeyum-lean-kernel",
            "--lib",
            "cross_prelude_collision_tests::inventory_control",
        ),
        "prelude-inventory-ownership",
    ),
    [
        # A declaration admitted with NO checked proof body, introduced by a
        # prelude `ASSUMED_BY` does not license. Every prelude but `axreal`
        # measures zero and that is the headline claim.
        (
            "an unlicensed prelude introducing an axiom is reported",
            "                    if allowed == 0 {",
            "                    if false {",
        ),
        # Exact in both directions: an axiom LEAVING `axreal` changes the
        # trusted base as much as one arriving, and `>=` would not see it.
        (
            "the licensed trusted count is exact, not a ceiling",
            "        if trusted != allowed {",
            "        if false {",
        ),
        # A proof reaching something assumed.
        (
            "a declaration resting on an axiom is reported",
            "                        && !footprint.is_empty()",
            "                        && false",
        ),
        # The footprints are computed only when the environment carries
        # something trusted -- emptiness follows by construction otherwise.
        # Switching that off makes the guard above unreachable, which is a
        # DIFFERENT way for the same finding to disappear.
        (
            "footprints are measured once anything is assumed",
            "        let footprints = if any_trusted {",
            "        let footprints = if false {",
        ),
        # The record that licenses skipping those footprints. If a prelude
        # holding an axiom were still recorded as carrying nothing trusted,
        # the by-construction argument would be applied where it is false.
        (
            "an environment carrying nothing trusted is recorded as such",
            "        if !group.any_trusted() {",
            "        if false {",
        ),
        # Exhaustiveness of the ownership partition. A declaration in some
        # prelude's environment that no prelude on its dependency chain
        # introduces was inspected under no owner, while the gate's `checked`
        # count stayed large and reassuring.
        (
            "a declaration owned by no prelude is reported",
            "                        report.unattributed.push(format!(\"{label}: {name}\"));",
            "                        let _ = format!(\"{label}: {name}\");",
        ),
        (
            "a declaration owned by two preludes on one chain is reported",
            "                _ => report\n                    .doubly_attributed\n"
            "                    .push(format!(\"{label}: {name} introduced by {owners:?}\")),",
            "                _ => {\n                    let _ = &owners;\n                }",
        ),
    ],
)

# --------------------------------------------------------------------------
# spivak-cas-column (ADR-1300): the Spivak spine table must state a CAS
# (ADR-0603 row 3) verdict on every row.
#
# The defect this gate exists to prevent already happened. `spivak.md`'s legend
# read "Three routes, not two: S / K / X", the string `axeyum-cas` appeared once
# in the whole file, and chapter 20 read `| 20 | Taylor polynomials | - | open |`
# while `crates/axeyum-cas/src/taylor.rs` shipped Taylor's theorem with the
# Lagrange remainder, naming ADR-0603 row 3 and Spivak ch. 20 in its own module
# doc. Chapter 19 had no row at all. The wrong answer was then reported to the
# user from that column.
#
# The guards are split so that each fails on something the others cannot see --
# a blank cell (R3), an unexplained "none" (R4), an assertion with no citation
# (R5), a missing chapter (R6), a dangling fact id (R7), a dropped pipe (R2), a
# stale legend (R8), and an absent table that would make every per-row guard
# iterate over nothing (R1). CLAUDE.md records a suite where six of seven guards
# were removable with everything green because all seven rejected through one
# shared check; that is the shape being avoided here.
# --------------------------------------------------------------------------

SUITES["spivak-cas-column"] = (
    "scripts/check-spivak-cas-column.py",
    Unittest("scripts.tests.test_check_spivak_cas_column"),
    [
        (
            "R1 an absent table is not a vacuous pass",
            '        fail(errors, f"{doc}: no spine table found '
            '(no line starting {HEADER_START!r})")',
            "        return errors",
        ),
        (
            "R2 a row whose cell count does not match the header",
            "        if len(cells) != len(header):",
            "        if False:",
        ),
        (
            "R3 an empty or dashed C cell (the original defect)",
            '        if not bare or bare in {"-", "—", "–", "?", "TBD", "UNAUDITED"}:',
            "        if False:",
        ),
        (
            "R4 audited-none carrying no reason",
            "            if len(reason) < MIN_REASON_CHARS:",
            "            if False:",
        ),
        (
            "R5 a C cell asserting a route and citing nothing",
            "        elif not names_artifact:",
            "        elif False:",
        ),
        (
            "R7 a C cell citing a non-cas-certificate fact id",
            "            if fid not in cas_ids:",
            "            if False:",
        ),
        (
            "R6 a Spivak chapter with no row",
            "    missing = sorted(set(range(1, 31)) - seen_chapters)",
            "    missing = []",
        ),
        (
            "R8 the legend still advertising three routes",
            '    if re.search(r"Three routes, not two", text):',
            "    if False:",
        ),
    ],
)

# `header-settled-fact-statements` rewrites the `formal.statement` of SETTLED
# facts -- the field `check-settled-fact-statements.py` exists to keep from
# moving quietly. What makes that safe is not the rewrite; it is the four
# refusals, each declining a case the tool cannot prove is a pure prefix. So the
# mutations below delete refusals, not the happy path: a suite exercising only
# the fix would let every refusal be removed while staying green, and the tool
# would then head a statement it had no authority to head.
#
# Note why each refusal test asserts the REASON. Deleting the ABSENT guard alone
# leaves the same fact refused as DIVERGENT (an empty candidate set contains no
# statement), so a test checking only "the statement did not change" cannot tell
# the two guards apart and one deletion would kill zero tests.
# --------------------------------------------------------------------------

SUITES["header-settled-fact-statements"] = (
    "scripts/header-settled-fact-statements.py",
    Unittest("scripts.tests.test_header_settled_fact_statements"),
    [
        # A name absent from the projection is a proof-isolated import with no
        # persistent declaration. Heading it fabricates a rendering.
        (
            "a declaration absent from the projection is refused",
            '        if not found:\n            refused.append((data["id"], name, "ABSENT"))\n'
            "            continue",
            '        if not found:\n            found = {("theorem", statement)}',
        ),
        # The byte-identity against `canonical_type` is the ENTIRE argument that
        # the prefix preserves the proposition. Without it the tool heads a
        # hand-written paraphrase as though it were the kernel's own rendering.
        (
            "a statement that is not the declaration's rendering is refused",
            '        if statement not in canonicals:\n'
            '            refused.append((data["id"], name, "DIVERGENT"))\n            continue',
            "        if False:\n            pass",
        ),
        # Two renderings of one name means the tool cannot know which
        # proposition the fact is about.
        (
            "one name rendering to two types is refused",
            "        if len(canonicals) > 1:\n"
            '            refused.append((data["id"], name, "AMBIGUOUS"))\n            continue',
            "        if False:\n            pass",
        ),
        # `theorem` is not a safe default: a definition headed `theorem` claims
        # a proof exists where there is only a body.
        (
            "a kind with no header keyword is refused",
            "        if len(keywords) != 1:\n"
            '            refused.append((data["id"], name, "UNKNOWN-KIND"))\n            continue',
            '        if len(keywords) != 1:\n            keywords = {"theorem"}',
        ),
        # The keyword must track the kind, or every `def` lands headed
        # `theorem` and the ledger reads as carrying proofs it does not.
        (
            "the header keyword follows the declaration kind",
            "        keyword = keywords.pop()",
            '        keyword = "theorem"',
        ),
        # `--check`'s exit status must depend on the finding. This repository
        # has shipped checkers that exit 0 on completion alone.
        (
            "--check exits nonzero on a finding",
            "    if fixable:\n        print(",
            "    if False:\n        print(",
        ),
        # An amendment is what `check-settled-fact-statements.py` requires
        # before a changed pin may be rewritten. Without one the next `--write`
        # refuses -- or, if the refusal were ever relaxed, launders the change.
        (
            "an applied fix records an amendment",
            "        amendments.append(",
            "        [].append(",
        ),
        # Re-running must not record one act twice. The ledger's amendment list
        # is a history, and a duplicated row misreports how often a claim moved.
        (
            "a re-run does not duplicate an amendment",
            '        if row["fact_id"] in already:\n            continue',
            "        if False:\n            continue",
        ),
        # A tool whose authority is empty must error, not report PASS. An empty
        # projection would otherwise make every fact read as ABSENT and the run
        # as clean.
        (
            "an empty projection is an error, not a quiet pass",
            "    if not decls:\n        raise HeaderError(",
            "    if False:\n        raise HeaderError(",
        ),
    ],
)

# `constant-canonicity` -- one canonical definition per mathematical object.
#
# The registry this gate reads is a DECLARATIVE adjudication, because
# `CReal.Equiv` is undecidable and no tool can answer "is this constructed
# real the same real as that one". A declarative registry is exactly the
# shape this repository has been burned by: a list maintained by hand
# measures the maintainer's memory. What keeps it honest is that the
# POPULATION is derived from the kernel and every guard below is removable
# in one edit -- so each one has to be shown to kill a test.
#
# Note why the failure tests assert `evaluate()` rather than `main()`'s exit
# status. If they all went through `main()`, the single mutation
# `return 1` -> `return 0` would kill eleven tests at once, and a control
# that kills eleven tests measures nothing about the eleven guards it was
# supposed to distinguish. `MainExitStatusTests` is the one place the status
# is asserted, so that mutation kills exactly one test -- and that mutation
# is the most important one here, because a checker that exits 0 on
# completion alone is the defect this file exists to prevent.
# --------------------------------------------------------------------------

SUITES["constant-canonicity"] = (
    "scripts/check-constant-canonicity.py",
    Unittest("scripts.tests.test_check_constant_canonicity"),
    [
        # G1 is the guard with no evasion: a constant the kernel declares and
        # the registry does not mention. Every other guard here constrains how
        # an adjudication may be written; this one forces there to BE one.
        (
            "G1 a kernel constant with no registry row",
            '            findings.append(\n                f"G1 UNADJUDICATED',
            '            [].append(\n                f"G1 UNADJUDICATED',
        ),
        # Without the stale half the registry silently accumulates rows for
        # constants that were renamed or removed, and "this is adjudicated"
        # reads as still-considered when it is not.
        (
            "G2 a row naming a constant the kernel no longer declares",
            '            findings.append(\n                f"G2 STALE',
            '            [].append(\n                f"G2 STALE',
        ),
        (
            "G3 a row whose carrier is not the kernel's type",
            '            findings.append(\n                f"G3 CARRIER-MISMATCH',
            '            [].append(\n                f"G3 CARRIER-MISMATCH',
        ),
        # Two canonical constants for one object IS the twenty-pi outcome,
        # written down. Without this guard the registry records it and passes.
        (
            "G4 two canonical constants for one mathematical object",
            '            findings.append(\n                f"G4 AMBIGUOUS',
            '            [].append(\n                f"G4 AMBIGUOUS',
        ),
        (
            "G5 an alternate whose object has no canonical constant",
            '            findings.append(\n                f"G5 ORPHAN-ALTERNATE',
            '            [].append(\n                f"G5 ORPHAN-ALTERNATE',
        ),
        # An alternate with no bridge is a second definition wearing a label.
        (
            "G6 an alternate naming no bridge theorem",
            '            findings.append(\n                f"G6 MISSING-BRIDGE',
            '            [].append(\n                f"G6 MISSING-BRIDGE',
        ),
        (
            "G7 a bridge that is not a theorem in the environment",
            '            findings.append(\n                f"G7 ABSENT-BRIDGE',
            '            [].append(\n                f"G7 ABSENT-BRIDGE',
        ),
        # G8 is what stops the registry being self-certifying: without it any
        # real theorem name satisfies an alternate row, and the "bridge" column
        # becomes a field nobody reads.
        (
            "G8 a bridge whose stated type relates neither constant",
            '            findings.append(\n                f"G8 VACUOUS-BRIDGE',
            '            [].append(\n                f"G8 VACUOUS-BRIDGE',
        ),
        (
            "G9 a row carrying no reason",
            '            findings.append(\n                f"G9 NO-REASON',
            '            [].append(\n                f"G9 NO-REASON',
        ),
        # G10 is the heuristic that fires on `CReal.pi` + `CReal.piMachin`
        # without anyone having anticipated the pair.
        (
            "G10 prefix-matching names registered as different objects",
            '                findings.append(\n                    f"G10 NAME-COLLISION',
            '                [].append(\n                    f"G10 NAME-COLLISION',
        ),
        # The escape hatch must stay an escape hatch. Removing it makes G10
        # unappealable, which is how a gate gets deleted rather than obeyed.
        (
            "G10's explicit distinct-from claim is honoured",
            "                if token in other.reason or "
            'f"distinct-from:{other.object}" in shorter.reason:',
            "                if False:",
        ),
        (
            "G11 two rows for one constant",
            '            findings.append(\n                f"G11 DUPLICATE-ROW',
            '            [].append(\n                f"G11 DUPLICATE-ROW',
        ),
        # The `Prop` exclusion is DERIVED (the head symbol's own declaration is
        # looked up and its result sort read), not a hand-written exemption
        # list. Deleting it demands a registry row for every proof-valued
        # nullary definition -- the shape of gate lanes turn off.
        (
            "a nullary Prop-valued definition is excluded as a proof",
            "        and not is_proof_valued(d.canonical_type, decls)",
            "        and True",
        ),
        # A bridge must be stated, not merely used. Reading the all-kinds
        # dependency column instead of the type column accepts any theorem
        # whose PROOF happens to touch both constants.
        (
            "a bridge is read from the theorem's type, not its proof term",
            "        _label, kind, name, _footprint, type_deps_field, _all_deps, _thm_deps, ctype = fields",
            "        _label, kind, name, _footprint, _type_deps, type_deps_field, _thm_deps, ctype = fields",
        ),
        # An empty population is a broken projection, not a clean tree. This
        # repository has shipped gates that exit 0 on completion alone.
        (
            "an empty authority is an error, not a quiet pass",
            "    if not pop:",
            "    if False:",
        ),
        # The exit status must depend on the finding.
        (
            "a finding exits nonzero",
            "        return 1\n\n    print(",
            "        return 0\n\n    print(",
        ),
        (
            "a projection row with the wrong field count is rejected",
            "        if len(fields) != 8:",
            "        if False:",
        ),
        (
            "a registry with no header line is rejected",
            "            if tuple(f.strip() for f in fields) != COLUMNS:",
            "            if False:",
        ),
        (
            "an unknown role is rejected",
            "        if role not in ROLES:",
            "        if False:",
        ),
    ],
)


# --------------------------------------------------------------------------
# nursery-refill-headroom-screen (ADR-1405, 2026-09-01).
#
# Two blind spots found screening Mathlib.Data.Nat.Log for a nursery draw,
# both in the OVERSTATING direction: propose-nursery-refill.py's
# used_source_names() never read the fact ledger (a directly-flipped mirror
# stayed "unused" forever -- 20 of 37 reported Nat.Log survivors), and it
# never applied the generator's HELD_OUT_CONSTRUCTIONS screen at all (a
# module whose candidates all mention a held-out-guarding constant could
# read as ready here while select() would refuse it). The second mutation
# below is the more important one: it is the guard on Nat.sqrt, the last
# construction still protecting a v1 held-out family
# (natural-square-root), and until this suite existed nothing but a
# comment enforced it.
# --------------------------------------------------------------------------

SUITES["nursery-refill-headroom-screen"] = (
    "scripts/propose-nursery-refill.py",
    Unittest("scripts.tests.test_propose_nursery_refill"),
    [
        (
            "a fact-catalog name (drawn or flipped directly) is not headroom",
            "    names |= catalogued_source_names()",
            "    pass  # removed for mutation testing",
        ),
        (
            "Nat.sqrt and Nat.log2 must stay in HELD_OUT_CONSTRUCTIONS -- "
            "Nat.sqrt guards the only surviving v1 held-out family, and "
            "Nat.log2 guards an unrelated already-drawn held-out family "
            "(natural-elementary-bounds) from a measured alphabetical-slice "
            "displacement, not from its own topic",
            'HELD_OUT_CONSTRUCTIONS = {"Nat.log2", "Nat.sqrt"}',
            'HELD_OUT_CONSTRUCTIONS = {"Nat.evil"}',
            "scripts/gen-autogenesis-nursery-refill.py",
        ),
    ],
)

# --------------------------------------------------------------------------
# check-autogenesis-nursery.py's split-exemption guards (ADR-1455).
#
# The suite is `test_nursery_exemption_guards`, NOT the fuller
# `test_check_autogenesis_nursery`, and the reason is mechanical rather than
# stylistic: this harness refuses a suite whose baseline is not green, and that
# module's `LiveManifestTests` reads the committed `nursery-v2-extension.json`,
# whose cross-population exemption is stale for a reason belonging to another
# lane. Pointing the mutation at it would print `BASELINE IS NOT GREEN` and
# measure nothing at all -- the outcome this harness exists to stop being
# mistaken for coverage.
#
# Each mutation kills tests on BOTH report paths where the guard sits on both,
# which is the point: `validate_exemptions` is shared by the v1 and the
# cross-population reports, and a guard that only bit on one of them would be
# half a guard.
# --------------------------------------------------------------------------

SUITES["nursery-split-exemption-guards"] = (
    "scripts/check-autogenesis-nursery.py",
    Unittest("scripts.tests.test_nursery_exemption_guards"),
    [
        (
            "an exemption naming a held-out row is refused, on both report paths",
            "        if held_out_members:",
            "        if False:",
        ),
        (
            "a v1 exemption matching no live crossing component fails the gate",
            "    if unused_exemptions:\n"
            "        violation_blocks.append(describe_stale_exemptions(unused_exemptions))",
            "    if False:\n"
            "        violation_blocks.append(describe_stale_exemptions(unused_exemptions))",
        ),
        (
            "a cross-population exemption matching no live crossing component "
            "fails the gate",
            "    if unused_exemptions:\n"
            "        violation_blocks.append(\n"
            '            describe_stale_exemptions(unused_exemptions, label="cross-population ")\n'
            "        )",
            "    if False:\n"
            "        violation_blocks.append(\n"
            '            describe_stale_exemptions(unused_exemptions, label="cross-population ")\n'
            "        )",
        ),
        # ADR-1563. The per-edge amendment contraction. N2 is the one worth
        # reading twice: it does not DELETE the contraction, it makes it
        # undirected, which is the mutation that would clear the leaking
        # `longitudinal -> evaluation` direction along with the benign one and
        # leave both reports green. A guard whose only mutant is `if False:`
        # never gets asked whether it is doing the RIGHT contraction.
        (
            "N1 an amended edge is contracted out of the component graph",
            "            if amended(fact_id, dependency):\n"
            "                continue",
            "            if False:\n"
            "                continue",
        ),
        (
            "N2 the contraction is DIRECTED, so the leaking direction stays",
            "            if amended(fact_id, dependency):\n"
            "                continue",
            "            if (amended(fact_id, dependency)\n"
            "                    or amended(dependency, fact_id)):\n"
            "                continue",
        ),
        (
            "N3 an unhonoured amendment stops the report, never restores edges",
            "    if complaints:\n"
            "        raise NurseryError(",
            "    if False:\n"
            "        raise NurseryError(",
        ),
        # ADR-1564. `EVALUATION_PARTITIONS` was a module literal three lines
        # from a `validate_policy` that asserted the manifest said the same
        # triple -- two copies of one decision, with the gate answering from
        # the copy that was never the authority. N4 restores the literal.
        # `AmendedPartitionRoleTests` is a BEFORE/AFTER pair over ONE fixture
        # (same facts, same entries, same edge; only the policy differs), so
        # N4 kills the AFTER half alone and leaves the BEFORE half green --
        # which is what distinguishes a derived set from a lucky literal.
        (
            "N4 the evaluated partitions are read from the policy",
            '    return set(policy["required_evaluation_partitions"])',
            '    return {"train", "development", "held-out"}',
        ),
        (
            "N5 a policy naming no evaluation partition is refused",
            "        or not required\n",
            "        or False\n",
        ),
        (
            "N6 blind_partitions may not be empty or foreign",
            "    if not isinstance(blind, list) or not blind or set(blind) - set(required):",
            "    if False:",
        ),
        # ADR-1565. N4 above made the evaluated set derived, and in doing so
        # ADR-1564 silently dropped a seal: the leak check filtered to the
        # EVALUATED rows before counting a component's partitions, so a
        # `held-out`/`train` component collapsed to one evaluated partition
        # and raised nothing once `train` stopped being evaluated. N7 deletes
        # the restored clause; N8 is the one worth reading twice, because it
        # does not delete the clause but WIDENS it to every training-touching
        # component -- the mutation that would call `train`/`development`
        # a leak again and undo ADR-1564 while still "having a seal". A guard
        # whose only mutant is `if False:` never gets asked whether it is
        # sealing the right pair.
        (
            "N7 a blind row sharing a component with a training row is a leak",
            "        elif partitions & blind and partitions & training:\n"
            "            leaking.append(component_id)",
            "        elif False:\n"
            "            leaking.append(component_id)",
        ),
        (
            "N8 the seal is BLIND-specific, not every training-touching component",
            "        elif partitions & blind and partitions & training:\n"
            "            leaking.append(component_id)",
            "        elif partitions & training:\n"
            "            leaking.append(component_id)",
        ),
    ],
)


# --------------------------------------------------------------------------
# `mathlib-nursery-split` -- the AMENDMENT REQUIREMENT on the partition roles
# (ADR-1564).
#
# `required_evaluation_partitions` is part of what `split_freeze:
# before-target-outcomes` froze. Editing it in place would be
# indistinguishable from having always meant it -- ADR-1546's exemption
# re-scoped 228 -> 230 -> 258 -> 274 at a coarser unit. So the generator
# carries a `PREREGISTERED_PARTITION_ROLES` constant (the shape frozen on
# 2026-08-18, NOT the shape that ships) and refuses a departure with no dated
# `policy_amendments` entry.
#
# S2 is the direction that is easy to leave out, and the reason it is here:
# without it a lane could record an amendment, change nothing, and the file
# would carry a dated claim about a change that never happened.
# --------------------------------------------------------------------------

SUITES["mathlib-nursery-split"] = (
    "scripts/create-autogenesis-mathlib-nursery-split.py",
    Unittest("scripts.tests.test_create_autogenesis_mathlib_nursery_split"),
    [
        (
            "S1 a role change with no policy_amendments entry is refused",
            "    if departed and not amendments:",
            "    if False:",
        ),
        (
            "S2 an amendment recorded against unchanged roles is refused",
            "    if amendments and not departed:",
            "    if False:",
        ),
        (
            "S3 blind_partitions may not be empty",
            '    if not lists["blind_partitions"]:',
            "    if False:",
        ),
    ],
)

# --------------------------------------------------------------------------
# rescope-nursery-exemption.py's gate-output parser (ADR-1455).
#
# The tool had NO tests. Its parser scraped every `F:… -> partition` line out
# of the gate's combined output with one regex, which -- because the gate
# validates nursery-v1 first and raises before the cross-population report runs
# -- returned V1 fact ids and would have written them over the 258-member
# cross-population exemption. Both guards below are what stop that, and they
# cover DISJOINT cases: counting components does not catch a v1 error that
# reports exactly one component, and the header check does not catch two
# genuine cross-population components. Each mutation must therefore kill its
# own test and leave the other's alive.
# --------------------------------------------------------------------------

SUITES["nursery-rescope-parser"] = (
    "scripts/rescope-nursery-exemption.py",
    Unittest("scripts.tests.test_rescope_nursery_exemption"),
    [
        (
            "members are attributed only to a CROSS-POPULATION component, "
            "never to nursery-v1's own crossing",
            "            current = component.group(1) if in_cross_population else None",
            "            current = component.group(1)",
        ),
        (
            "two reported components are refused rather than unioned into a "
            "component that exists nowhere",
            "    if len(blocks) > 1:",
            "    if False:",
        ),
    ],
)

# --------------------------------------------------------------------------
# check-autogenesis-holdout-isolation.py's pinned population size.
#
# The pin (`held_out=186` in `test_the_committed_repository_passes`) exists to
# make a change in the blind population's size impossible to land silently.
# What it is worth depends entirely on the assertion reading the gate's LIVE
# output rather than a constant that happens to agree with it, and nothing
# proved that: the pin has been stale five times (116, 136, 156, 146, 186) and
# each repair transcribed a new number.
#
# So mutate the SUBJECT -- perturb the count the gate reports -- and require
# the pin to die. A pin that survives a wrong count is a rubber stamp, which
# is exactly what the repair procedure risks turning it into.
# --------------------------------------------------------------------------

SUITES["holdout-isolation-population-pin"] = (
    "scripts/check-autogenesis-holdout-isolation.py",
    Unittest("scripts.tests.test_check_autogenesis_holdout_isolation"),
    [
        (
            "the pinned population size is read from the gate's live output, "
            "not asserted against a constant that merely agrees with it",
            '        f"AUTOGENESIS_HOLDOUT_ISOLATION|held_out={len(held)}|"',
            '        f"AUTOGENESIS_HOLDOUT_ISOLATION|held_out={len(held) + 1}|"',
        ),
    ],
)

# --------------------------------------------------------------------------
# inductive-universe-guard (ADR-1495, pinned by ADR-1500): Lean's
# `check_constructor` universe constraint in `Kernel::add_inductive`.
#
# Without it, `U : Sort 1` with `mk : Sort 1 -> U` is admitted; large
# elimination then gives `el : U -> Sort 1` with `el (mk X)` def-eq `X`,
# making `Sort u` a retract of an inhabitant of `Sort u` -- the `Type : Type`
# precondition for Girard's paradox, from which `False` is derivable. This is
# the one trust anchor the whole project's axiom-freedom claim rests on.
#
# The guard shipped with its rejection assertion and its two admission
# controls in ONE `#[test]`, which measured less than it looked: the test dies
# on its FIRST assertion, so the admission controls were unreachable in the
# only configuration where their answer matters. They are separate `#[test]`s
# now, and the three integration suites the fix touched
# (`kernel_seam_fuzz`, `mutual_inductive_group_grammar`,
# `nested_inductive_grammar`) SURVIVE the guard's removal -- confirmed
# independently, 1 passed / exit 0 each -- because the grammar generator was
# moved to emitting only Lean-legal shapes. So `--lib inductive` is the only
# thing in the workspace that dies, which is exactly why it is registered here.
#
# The two mutations below fail in OPPOSITE directions and are killed by
# different tests: dropping the guard admits the paradox shape, and dropping
# the `Prop` exemption refuses `Exists` and `Acc`.
# --------------------------------------------------------------------------

SUITES["inductive-universe-guard"] = (
    "crates/axeyum-lean-kernel/src/inductive.rs",
    Cargo(
        ("-p", "axeyum-lean-kernel", "--lib", "inductive"),
        "inductive-universe-guard",
    ),
    [
        # THE GUARD ITSELF. `false &&` makes the whole `if` dead, which is
        # semantically removal. Killed by
        # `reject_ctor_field_universe_above_result_universe`,
        # `..._polymorphic`, and `universe_check_precedes_positivity_check`.
        (
            "a constructor field above the family's result universe is refused",
            "            if !self.level_is_zero(group.result_level)",
            "            if false && !self.level_is_zero(group.result_level)",
        ),
        # THE OTHER DIRECTION: a guard that refuses too much is also a defect,
        # and this one sits in the path of every inductive the project
        # declares. Dropping the `Prop` exemption makes the constraint apply
        # to impredicative families, refusing `Exists` and `Acc`. Killed by
        # `admit_prop_family_with_sort1_field` and
        # `prop_exemption_is_sound_because_large_elimination_is_denied`.
        (
            "Prop is exempt because it is impredicative",
            "            if !self.level_is_zero(group.result_level)",
            "            if true",
        ),
    ],
)


# ADR-1545. The `nat-testbit-bool-codomain` row said `new-construction` and
# gave as its reason that a Bool-valued testBit view and its bridge theorem
# were not built. Both WERE built, axiom-free, and had moved no mirror for a
# week. A stale claim about the tree, sitting in the field a selector reads,
# next to the generator docstring's own record of the same mistake made about
# `fastFib`. Prose did not stop the second one, so the corrected row is pinned
# by tests instead.
SUITES["obstruction-testbit-classification"] = (
    "scripts/gen-obstruction-producers.py",
    "scripts.tests.test_gen_obstruction_producers",
    [
        (
            "the Bool-codomain row is not-removable",
            '"id": "nat-testbit-bool-codomain",\n'
            '            "capability_gap": "definitional-non-equivalence",\n'
            '            "removability": "not-removable",',
            '"id": "nat-testbit-bool-codomain",\n'
            '            "capability_gap": "definitional-non-equivalence",\n'
            '            "removability": "new-construction",',
        ),
        (
            "the row cites the ADR its removability rests on",
            '                "docs/research/09-decisions/adr-1545-the-testbit-codomain-is-the-"\n'
            '                "outermost-link-of-a-chain-and-the-bool-view-is-already-built.md",\n',
            "",
        ),
        (
            "every path-shaped evidence entry names a real file",
            '"crates/axeyum-lean-kernel/examples/nat_testbit_bool_bridge.rs",',
            '"crates/axeyum-lean-kernel/examples/nat_testbit_bool_bridge_absent.rs",',
        ),
        (
            "the List-Bool group is split out by what the statements say",
            '        if "bits" in stmt or "getI" in stmt or "List" in stmt:',
            "        if False:",
        ),
        # --- the ADR-1510 settlement policy (2026-09-02) ------------------
        #
        # Both mutations reinstate a shape this generator actually shipped.
        # The first restores the P2 behaviour that was red on `main`: a
        # contract whose whole population closed died with exit 2 before any
        # artifact was written, so success and defect were indistinguishable
        # at the exit status. The second is the half that no version of this
        # generator ever had: on a PARTIAL close it kept every settled target
        # in `applicability`, where G7 would (correctly) fire on a contract
        # that is actually healthy.
        (
            # `raise SystemExit`, not the `die()` this generator really used:
            # `die` prints `ERROR: ...` to stderr, and `classify_unittest`'s
            # death regex reads that line as a SECOND dead test, so the run
            # comes back INCONSISTENT (1 counted, 2 named) and measures
            # nothing. The exit path being reinstated is identical.
            "an exhausted population retires instead of erroring",
            '    if spent:\n        return "fulfilled"\n',
            "    if spent:\n        raise SystemExit(2)\n",
        ),
        (
            "a partial settlement keeps its live targets live",
            '        if status_of(facts[fid]) == "open":\n            live.append(fid)\n',
            "        if False:\n            live.append(fid)\n",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nursery-components` -- `scripts/nursery-components.py`, the measurement
# ADR-1546 option 1 needed and the refusal ADR-1551 records.
#
# This suite's subject is unusual: the tool's entire output is a REFUSAL, so
# the guards that must be driven to failure are the ones that would tell the
# next lane the refusal has expired. A `--check` that cannot go red asserts
# "option 1 is still impossible" forever with nobody able to falsify it --
# which is the exemption shape ADR-1550 replaced, wearing a newer date.
#
# N6 and N7 are the two that carry the artifact's ownership rather than a
# finding: the ledger block is carried forward on `--record` because
# `check-generated-artifact-ownership.py`'s OWNER arm perturbs the committed
# file and demands a byte-identical restore, and `--remeasure` is the mode
# that keeps that carry-forward from being a permanent snapshot. Each mutant
# kills exactly one test.
# --------------------------------------------------------------------------

SUITES["nursery-components"] = (
    "scripts/nursery-components.py",
    Unittest("scripts.tests.test_nursery_components"),
    [
        (
            "N1 a family holding two partitions is a finding",
            '    if manifest["families_holding_two_partitions"]:',
            "    if False:",
        ),
        (
            "N2 the blob no longer spanning two evaluation partitions is a finding",
            "        if len(evaluation) < 2:",
            "        if False:",
        ),
        (
            "N3 a blob containing neither pinned family is a finding",
            '    if blob is not None and not blob["pinned_families"]:',
            "    if False:",
        ),
        (
            "N4 the pinned crossings disappearing is a finding",
            '    if ledger["pinned_incident_edge_count"] == 0:',
            "    if False:",
        ),
        (
            "N5 an internally inconsistent census FAILS rather than drifting",
            '        if fams.get("count") != len(fams["components"]):',
            "        if False:",
        ),
        (
            "N6 --record carries the ledger block forward",
            "    if previous is not None and not remeasure:",
            "    if False:",
        ),
        (
            "N7 --remeasure actually re-measures",
            "    if args.record:\n"
            "        path.write_text(render(root, measured, previous, args.remeasure))",
            "    if args.record:\n"
            "        path.write_text(render(root, measured, previous, False))",
        ),
        (
            "N8 a pinned family is never proposed for a move",
            "    free = sorted(f for f in rows_of\n"
            "                  if f not in PINNED_FAMILIES",
            "    free = sorted(f for f in rows_of\n"
            "                  if True",
        ),
        (
            "N9 numeric drift from the snapshot is advisory, not a failure",
            "    return 1 if (complaints or inconsistent) else 0",
            "    return 1 if (complaints or inconsistent or drift) else 0",
        ),
        (
            # The defect this caught for real. A dict keyed by component SIZE
            # is written in numeric order and read back in lexicographic
            # order, so the carried-forward block changes shape on the second
            # write and the artifact stops being a fixed point of its own
            # writer -- which is precisely what
            # `check-generated-artifact-ownership.py`'s OWNER arm measures.
            "N11 --record is a fixed point on its own output",
            '            "size_distribution": [\n'
            '                {"size": size, "components": count}\n'
            "                for size, count in sorted(collections.Counter(\n"
            "                    len(m) for m in facts).items())],",
            '            "size_distribution": dict(sorted(collections.Counter(\n'
            "                len(m) for m in facts).items())),",
        ),
        (
            "N10 a component's families really do take ONE partition",
            "        if best is None or best[0] >= cut(assignment):",
            "        if True:",
        ),
    ],
)


# --------------------------------------------------------------------------
# `cas-internal-residue` (ADR-0601 SS2, roadmap W1-13).
#
# Distinct from `cas-substance`/`cas-substance-derivation` above: those floor
# WHAT the 14 kernel-reconstructed facts' kernel obligations establish (shape:
# combination/refl/evaluation/...). This floors WHICH facts are
# kernel-reconstructed at all -- the residue that does not reconstruct through
# the trust anchor and is labelled `cas-internal` instead. Each guard below is
# independent by construction (a vanished-fact fixture never triggers the
# reclassification branch and vice versa, and the unrecognized check lives on
# a code path no ratchet fixture touches), so each kills exactly one test.
# --------------------------------------------------------------------------

SUITES["cas-internal-residue"] = (
    "scripts/check-cas-internal-residue.py",
    Unittest("scripts.tests.test_check_cas_internal_residue"),
    [
        (
            "G1 a cas-certificate fact classifying as `unrecognized` is refused",
            "    if unrecognized:",
            "    if False:",
        ),
        (
            "G2 a missing ratchet file is refused",
            "    if recorded is None:",
            "    if False:",
        ),
        (
            "G3 a fact that regressed from kernel-reconstructed to cas-internal is refused",
            '        if now_classification != "kernel-reconstructed":',
            "        if False:",
        ),
        (
            "G4 a ratcheted kernel-reconstructed fact that vanished is refused",
            "        if fid not in current:",
            "        if False:",
        ),
    ],
)


# The extraction-time surface screen (ADR-1662). Each mutation removes exactly
# one of the screen's load-bearing decisions; the negative controls in the suite
# are what make the over-flagging mutations killable at all, because a screen
# that flags everything passes every positive-only test.
SUITES["lean-surface-screen"] = (
    "scripts/lean_surface_screen.py",
    "scripts.tests.test_lean_surface_screen",
    [
        # GLYPH SET. U+22EF is the printer's elision for a proof term and is
        # the only reason `Nat.le_induction` does not re-parse.
        (
            "the elision glyph is part of the glyph set",
            'GLYPH_RE = re.compile(r"[⋯✝…]")',
            'GLYPH_RE = re.compile(r"[✝…]")',
        ),
        # TYPED SIBLING. The decision that separates a screen from a coercion
        # grep: one uncoerced operand of known type fixes the whole group.
        (
            "a bare operand in the group means the coercion target is determined",
            "        if _IDENT_START.match(char):\n            return False",
            "        if _IDENT_START.match(char):\n            return True",
        ),
        # COERCED PROJECTION. The signature itself.
        (
            "dot notation on an all-coerced group is a finding",
            "        if _group_is_all_coerced(inner):",
            "        if False:",
        ),
        # LAMBDA ASCRIPTION. Field notation on an unascribed binder.
        (
            "field notation on an unascribed lambda binder is a finding",
            '            if re.search(rf"\\b{re.escape(binder)}\\.[A-Za-z_]", body):',
            "            if False:",
        ),
        # EXIT STATUS. A screen whose exit status does not depend on the
        # finding is worse than no screen.
        (
            "the exit status depends on the finding",
            "    return 1 if flagged else 0",
            "    return 0",
        ),
    ],
)

SUITES["carrier-correspondence"] = (
    "scripts/check-carrier-correspondence.py",
    Unittest("scripts.tests.test_check_carrier_correspondence"),
    [
        (
            "G0 a duplicate id across rows is refused",
            "        if rid in seen_ids:",
            "        if False:",
        ),
        (
            "G1 a grade outside the closed enum is refused",
            "        if grade not in GRADES:",
            "        if False:",
        ),
        (
            "G2 witness required for every grade except no-counterpart",
            "            if not witness_list:",
            "            if False:",
        ),
        (
            "G2 witness forbidden for no-counterpart",
            "            if witness_list:",
            "            if False:",
        ),
        (
            "G3 a no-counterpart row's mathlib side must be null",
            "                if mathlib.get(field) is not None:",
            "                if False:",
        ),
        (
            "G4 a witness claiming kernel-projection verification must resolve",
            '                if not isinstance(name, str) or name not in kernel_ids:',
            "                if False:",
        ),
        (
            "G5 an empty ledger fails closed",
            '    if stats["rows"] == 0:',
            "    if False:",
        ),
        (
            "G6 zero kernel-projection-verified witnesses fails closed",
            '    if stats["rows"] > 0 and stats["kernel_verified_names"] == 0:',
            "    if False:",
        ),
        (
            "G7 the Next Ten item 4 coverage floor is enforced",
            "    if missing_coverage:",
            "    if False:",
        ),
        (
            "G8 mathlib_theorem/mathlib_location must be null together",
            "            if (mv is None) != (ml is None):",
            "            if False:",
        ),
        (
            "a missing kernel projection file is its own violation, not a silent empty set",
            "    if not KERNEL_PROJECTION.exists():",
            "    if False:",
        ),
    ],
)


# --------------------------------------------------------------------------
# `cas-trust-registry` (math-department file 13, Next Ten item 10, first
# half).
#
# Distinct from `cas-internal-residue` above: that floors the FACT LEDGER's
# cas-certificate classification. This floors the axeyum-cas SOURCE's own
# `pub fn` surface -- whether each function's return type carries a
# certificate at all. The floor is its own `COUNT` ratchet row, deliberately
# decoupled from the per-function `FN` rows (see the gate's `read_ratchet`
# docstring), which is what lets G4 below be tested independently of G2/G3:
# on any ordinary fixture a single function regressing or vanishing ALSO
# drops the current certified count below whatever floor was recorded for
# it, so a test that did not decouple the two would have G2/G3's mutation
# survive (G4 would still refuse on its own). Each guard below has its own
# fixture in `test_check_cas_trust_registry.py` built to trip ONLY that
# check, so each kills exactly one test.
# --------------------------------------------------------------------------

SUITES["lra-shared-expression-admission"] = (
    "scripts/check-lra-hypothesis-binding.py",
    Unittest("scripts.tests.test_check_lra_shared_terms"),
    [("expanded shared expression bound", "        if nodes > max_nodes or depth > 128:", "        if depth > 128:")],
)

SUITES["lra-current-carrier-vocabulary"] = (
    "scripts/check-lra-hypothesis-binding.py",
    Unittest("scripts.tests.test_check_lra_current_carriers"),
    [("explicit route type vocabulary", "    return ty in allowed", "    return True")],
)

SUITES["fib-child-unlock-dependencies"] = (
    "scripts/check-autogenesis-nat-fib-child-qualification.py",
    Unittest("scripts.tests.test_check_autogenesis_nat_fib_child_qualification"),
    [("exact direct unlock dependencies", '            if unlock.get("depends_on") != dependencies:', "            if False:")],
)

SUITES["private-helper-census-artifact"] = (
    "scripts/private-helper-census.py",
    Unittest("scripts.tests.test_private_helper_census"),
    [
        ("stale artifact refusal", "        if have != text:", "        if False:"),
        ("missing artifact refusal", "        if not ARTIFACT.is_file():", "        if False:"),
    ],
)

SUITES["cas-trust-registry"] = (
    "scripts/check-cas-trust-registry.py",
    Unittest("scripts.tests.test_check_cas_trust_registry"),
    [
        (
            "G1 a missing ratchet file is refused",
            "    if recorded is None:",
            "    if False:",
        ),
        (
            "G2 a certified function that reclassified is refused",
            '        if cls != "certified":',
            "        if False:",
        ),
        (
            "G3 a certified function that vanished from the source is refused",
            "        if fn is None:",
            "        if False:",
        ),
        (
            "G4 the certified count falling below the recorded floor is refused",
            '    if counts["certified"] < floor:',
            "    if False:",
        ),
        (
            "G5 a recorded certificate-vocabulary type that disappeared is refused",
            "        if vname not in vocab_names:",
            "        if False:",
        ),
        (
            "G6 a new certified function not recorded in the ratchet is refused",
            "    if new_certified:",
            "    if False:",
        ),
        # G7-G10 added 2026-09-05, math-department file 13 item 10 wave two:
        # the vocabulary derivation now also admits a `Certified*`-prefixed
        # type name (found missing: `CertifiedGosperSum`) and tightens the
        # existing verify/check-method rule to require a `self` receiver and
        # a `Result`/`bool` return, so an associated function or a
        # non-verdict return type cannot admit a type on the strength of a
        # method name alone.
        (
            "G7 the Certified* prefix rule admitting a type to the vocabulary",
            "    return any(name.startswith(p) and name != p for p in VOCAB_PREFIXES)",
            "    return False",
        ),
        (
            "G8 the bare word 'Certified' (no suffix) is excluded from the prefix rule",
            "    return any(name.startswith(p) and name != p for p in VOCAB_PREFIXES)",
            "    return any(name.startswith(p) for p in VOCAB_PREFIXES)",
        ),
        (
            "G9 a verify/check method needs a self receiver to admit its type",
            "        if not fn.has_self:",
            "        if False:",
        ),
        (
            "G10 a verify/check method needs a Result/bool return to admit its type",
            "        if not _VERIFY_CHECK_RETURN_RE.match(fn.return_type.strip()):",
            "        if False:",
        ),
    ],
)


# The primorial and the odd central binomial bound (ADR-1637, lane chebyshev-pi).
#
# Both subjects are kernel proof scripts, so most mutations here are killed the
# same blunt way: the mutated declaration is REJECTED by
# `Kernel::add_declaration`, `build_nat_prelude` returns `Err`, and every test
# in the module dies at `Fixture::new()`. That is a real measurement -- the
# harness reports the count it observed -- but it is a coarse one, so each row
# below records what it is actually distinguishing.
SUITES["primorial-in-kernel"] = (
    "crates/axeyum-lean-kernel/src/nat_prelude/primorial.rs",
    Cargo(
        ("--release", "-p", "axeyum-lean-kernel", "--lib", "nat_prelude::primorial"),
        "primorial-in-kernel",
    ),
    [
        (
            "the predicate compares minFac to the index itself, not to its successor",
            "    let mf = d.const_app(p.min_fac, &[i]);\n    let body = d.beq(mf, i);",
            "    let mf = d.const_app(p.min_fac, &[i]);\n    let bumped = d.succ(i);\n"
            "    let body = d.beq(mf, bumped);",
        ),
        (
            "the product runs up to AND INCLUDING n",
            "    let bound = d.succ(n);\n    let body = primorial_body(d, &p, bound);",
            "    let bound = n;\n    let body = primorial_body(d, &p, bound);",
        ),
        (
            "the prime successor equation multiplies by the index, not by 1",
            "        let concl = {\n            let rhs = d.mul(prior, sn);\n            d.eq(lhs, rhs)\n        };",
            "        let concl = {\n            let one = d.num(1);\n            let rhs = d.mul(prior, one);\n"
            "            d.eq(lhs, rhs)\n        };",
        ),
        (
            "the composite successor equation really consumes its `2 <= succ n` premise",
            "            let prime = d.const_app(p.prime_of_min_fac_eq_self, &[sn, h2, he]);",
            "            let prime = d.const_app(p.prime_of_min_fac_eq_self, &[sn, he, he]);",
        ),
    ],
)


SUITES["central-binomial-in-kernel"] = (
    "crates/axeyum-lean-kernel/src/nat_prelude/central_binomial.rs",
    Cargo(
        (
            "--release",
            "-p",
            "axeyum-lean-kernel",
            "--lib",
            "nat_prelude::central_binomial",
        ),
        "central-binomial-in-kernel",
    ),
    [
        (
            "the bound is 4^m and not 3^m -- the brief's own mutant, on the statement that landed",
            "            let four = d.num(4);\n            let two = d.num(2);\n"
            "            let pow4 = d.pow(four, m);",
            "            let four = d.num(3);\n            let two = d.num(2);\n"
            "            let pow4 = d.pow(four, m);",
        ),
        (
            "the doubling lemma really is `a * 2`, not `a * 1`",
            "            let two = d.num(2);\n            let lhs = d.mul(a, two);\n"
            "            let rhs = d.add(a, a);",
            "            let two = d.num(1);\n            let lhs = d.mul(a, two);\n"
            "            let rhs = d.add(a, a);",
        ),
    ],
)


SUITES["geo-incidence"] = (
    "crates/axeyum-lean-kernel/src/geo.rs",
    # Deliberately NOT `--release`. All FOUR mutants fail at PRELUDE-BUILD
    # time, not at test-execution time, so the run is dominated by compiling
    # the kernel crate once per mutant and the debug profile is several times
    # cheaper. The suite's tests all go through `on_a_deep_stack`, so the debug
    # frame growth CLAUDE.md warns about for the `--release`-only example
    # binaries does not apply here.
    #
    # The filter is the SINGLE prelude-build test, not the whole `geo::`
    # module, and that is a measurement rather than a preference. Once the ℝ
    # model landed (ADR-1652) the module grew to 20 tests, each of which
    # CLONES the built kernel; run in debug at cargo's default thread count
    # the baseline produced `running 20 tests` and then no `test result:` line
    # at all — the harness's own INCONSISTENT verdict, and the signature of the
    # 24 G memory ceiling firing on several concurrent kernel clones. The one
    # test kept is the one every mutation here actually kills, and it is
    # measured at 435.72 s in debug, 1 passed / 0 failed. Run the whole module
    # in `--release` instead (20 passed in 117 s); it is not what a mutation
    # sweep needs.
    Cargo(
        ("-p", "axeyum-lean-kernel", "--lib", "geo::geo_tests::geo_prelude_builds"),
        "geo-incidence",
    ),
    [
        # ADR-1635. The whole design rests on `apart` being CONSUMED by
        # exactly one axiom; drop it from that axiom's statement and the
        # rational model's own `joinUnique` (which still carries it) no longer
        # has the field's type, so `Geo.qplane` cannot be assembled.
        (
            "axiom I.1's uniqueness half keeps its distinctness hypothesis",
            "            let body = arrow(k, oql, body);\n"
            "            let body = arrow(k, opl, body);\n"
            "            let body = arrow(k, a, body);",
            "            let body = arrow(k, oql, body);\n"
            "            let body = arrow(k, opl, body);",
        ),
        # The line through two points is `(y Q - y P, x P - x Q, …)`, in that
        # order. Swap the first two and `Geo.QPlane.joinOnLeft`'s ring proof
        # -- which is emitted at the coefficients spelled out, not at the
        # projections -- no longer has the type its own statement claims.
        (
            "the join's a and b coefficients are not swapped",
            "        let body = lmk(d, q, big_a, big_b, big_c);",
            "        let body = lmk(d, q, big_b, big_a, big_c);",
            "crates/axeyum-lean-kernel/src/geo/qplane.rs",
        ),
        # ADR-1652, the REAL model's load-bearing design decision. Line
        # non-degeneracy is a witnessed `CReal.PosBound`, not a negation.
        # The negated form type-checks perfectly well AS A PREDICATE -- which
        # is exactly why it is worth a mutant -- and constructs no modulus, so
        # nothing downstream that has to divide can consume it.
        (
            "the real line's non-degeneracy is a PosBound witness, not a negation",
            "        let nat = d.nat_ty();\n"
            "        let k_fv = d.fresh_fvar();\n"
            "        let k = d.kernel().fvar(k_fv);\n"
            "        let pb = pos_bound(d, cr, n, k);\n"
            "        let pred = d.lam_fv(k_fv, nat, pb);\n"
            "        let body = exists_ty(d, nat, pred);",
            "        let zero = rn_czero(d, cr);\n"
            "        let eqz = ceq(d, cr, n, zero);\n"
            "        let f = false_ty(d);\n"
            "        let body = d.arrow(eqz, f);",
            "crates/axeyum-lean-kernel/src/geo/rplane.rs",
        ),
        # `Geo.RPlane.joinUnique` proves extensional line equality in BOTH
        # directions from one lemma, by flipping the three defects with
        # `defectSwap`. Feed the backward direction the UNFLIPPED defects --
        # the l/m order swapped in the conclusion -- and `onOfDefects` is
        # applied at arguments whose types name the wrong line.
        (
            "joinUnique's backward direction flips the defects",
            "                    aa, bb, cc, a, b, c, xx, xy, km, hkm, hdab2, hdac2, hdbc2, hx,",
            "                    aa, bb, cc, a, b, c, xx, xy, km, hkm, hdab, hdac, hdbc, hx,",
            "crates/axeyum-lean-kernel/src/geo/rplane.rs",
        ),
    ],
)


# --------------------------------------------------------------------------
# The affine layer's two guards (ADR-1659, lane `playfair`).
#
# Kept as its own suite rather than appended to `geo-incidence` because it runs
# in a DIFFERENT profile. `geo-incidence` is deliberately debug: its four
# mutants all fail at prelude-build time, so the run is dominated by compiling
# the crate and debug is cheaper. That reasoning inverted once the affine layer
# landed -- measured 2026-09-06, the single prelude-build test costs ~45 s in
# release against ~435 s in debug, while the mutant's recompile costs ~4 min in
# release against ~30 s in debug, so release is the cheaper total here and the
# two suites disagree on purpose.
#
# Both mutants below also fail at PRELUDE-BUILD time, and that is the finding
# worth stating: neither predicate can be weakened and left provable. The
# positive parallel is not a convention this development happens to adopt, it
# is the only shape from which the models' obligations follow.
# --------------------------------------------------------------------------

SUITES["geo-affine"] = (
    "crates/axeyum-lean-kernel/src/geo/affine.rs",
    Cargo(
        (
            "--release",
            "-p",
            "axeyum-lean-kernel",
            "--lib",
            "geo::geo_tests::geo_prelude_builds",
        ),
        "geo-affine",
    ),
    [
        # Playfair's uniqueness half concludes `lEq m n` -- the two parallels
        # in the order the hypotheses named them. Swap the conclusion and both
        # models' `playfairUnique`, which prove extensional line equality in
        # that order, no longer have the field's type: extensional equality is
        # `forall P, (on P l -> on P m) AND (on P m -> on P l)`, and swapping
        # gives `And A B` against `And B A`, which is symmetric propositionally
        # and NOT definitionally. So the instance cannot be assembled.
        (
            "Playfair's uniqueness concludes at the two parallels in order",
            "            let concl = app_all(k, leq, &[m, n]);",
            "            let concl = app_all(k, leq, &[n, m]);",
        ),
        # ADR-1659's load-bearing decision, and ADR-1652 section 5's finding
        # acted on. `parPos` is same-direction AND a witnessed distinctness;
        # drop the second conjunct and the direction identity alone is left,
        # which a line satisfies against ITSELF by a ring identity (computed at
        # the line (1, 0, 0) in
        # `dropping_the_distinctness_conjunct_would_make_a_line_parallel_to_itself`).
        # `Geo.RPlane.parPosDisjoint` then has no witness to contradict and
        # `Geo.Affine.parallelPos_irrefl` would be false at the real model.
        (
            "positive parallelism carries a distinctness witness, not only a direction",
            "        let distinct = bounded(d, cr, sq);\n"
            "        let body = and_ty(d, dir, distinct);",
            "        let distinct = bounded(d, cr, sq);\n"
            "        let _ = distinct;\n"
            "        let body = dir;",
            "crates/axeyum-lean-kernel/src/geo/raffine.rs",
        ),
    ],
)


# --------------------------------------------------------------------------
# The CAS summation / Gaussian guards (lane cas-sum-gaps).
#
# Both new routes here can only ever turn a decline into a value, so the risk
# is not a regression but an over-eager acceptance: a near-miss series read as
# `e^λ`, or an erf antiderivative claimed for a shape that is not a Gaussian.
# Each mutation below removes exactly one of the guards that refuse those.
# The runner is the whole crate `--lib` sweep because the four tests involved
# live in different modules and `cargo test` takes only ONE filter.
# --------------------------------------------------------------------------

SUITES["cas-summation-and-gaussian"] = (
    "crates/axeyum-cas/src/lib.rs",
    Cargo(("-p", "axeyum-cas", "--lib"), "cas-summation-and-gaussian"),
    [
        (
            # The recognized series is stated at lower bound 0. Without the
            # guard, `Σ_{k≥1} 3ᵏ/k!` silently returns `e³` (the k=0 term, 1,
            # is not subtracted).
            "the exponential series is only claimed from a lower bound of 0",
            "    if integer_constant(lower)? != 0 {\n        return None;\n    }\n    let shape = exponential_series_shape(f, var)?;",
            "    if false {\n        return None;\n    }\n    let shape = exponential_series_shape(f, var)?;",
        ),
        (
            # `λᵏ/(k!·(k+1))` leaves `(k+1)` in the residual denominator. Drop
            # the check and its `P` extraction reads the summand as `λᵏ/k!`.
            "a `var` surviving in the residual denominator refuses the shape",
            "    let denominator = deatomize_from(&rf.den.to_expr(), &product);\n"
            "    if expr_contains_var(&denominator, var) {\n        return None;\n    }",
            "    let denominator = deatomize_from(&rf.den.to_expr(), &product);\n"
            "    if false {\n        return None;\n    }",
        ),
        # THE TWO ENTRIES BELOW SURVIVE, and that is the finding, not an
        # oversight. Both are fail-closed SELF-checks: the extraction reads the
        # same canonical atom form `equal` decides on, so whenever the
        # extraction succeeds the reconstruction is equal by construction, and
        # the Newton expansion is exact rational arithmetic that fails only on
        # overflow. No input distinguishes them, so no test can die when they
        # are deleted. They stay because a later change to the extractor or to
        # `normalize_rational`'s atom conventions would be caught by them and
        # by nothing else. Per CLAUDE.md: the impossibility IS the finding.
        (
            # Obligation 1: the heuristic extraction's reconstruction must be
            # decided equal to the summand itself.
            "the shape reconstruction must certify against the summand",
            "    if !matches!(\n        equal(f, &reconstruction),\n        ZeroTest::Certified { equal: true, .. }\n    ) {\n        return None;\n    }\n    Some(ExponentialSeriesShape {",
            "    if false {\n        return None;\n    }\n    Some(ExponentialSeriesShape {",
        ),
        (
            # Obligation 2: the falling-factorial expansion of `P`.
            "the Newton falling-factorial expansion must certify",
            "    if !matches!(\n        equal(&polynomial, &rebuilt),\n        ZeroTest::Certified { equal: true, .. }\n    ) {\n        return None;\n    }\n\n    // `\u03bc = e^{rate}`. The base identity is stated in `\u03bc`, so this is where the",
            "    if false {\n        return None;\n    }\n\n    // `\u03bc = e^{rate}`. The base identity is stated in `\u03bc`, so this is where the",
        ),
        (
            # An UPWARD Gaussian is not an erf antiderivative; the finder would
            # hand `integrate` a candidate for `∫e^{+x²}`.
            "an upward Gaussian (a <= 0) is refused",
            "    if c2.numerator() >= 0 {\n        return None; // need a downward (convergent-shaped) Gaussian\n    }",
            "    if false {\n        return None; // need a downward (convergent-shaped) Gaussian\n    }",
        ),
        (
            # `(−A)^{2k} = A^{2k}` needs the even exponent: without it
            # `(−√2)³` loses its sign.
            "the negation is absorbed only under an even exponent",
            "            if exponent.is_multiple_of(2)\n                && let CasExpr::Neg(inner) = &simplified_base\n            {",
            "            if let CasExpr::Neg(inner) = &simplified_base {",
        ),
        (
            # `√(c·u) = √c·√u` needs `c > 0`; without it `√(−2·π)` splits into
            # `√(−2)·√π`.
            "the sqrt split takes only a positive rational factor",
            "                        CasExpr::Const(c) if c.numerator() > 0 => match constant.checked_mul(*c) {",
            "                        CasExpr::Const(c) if true => match constant.checked_mul(*c) {",
        ),
        (
            # Without the surd-normalized retry the Gaussian certificate never
            # closes for an irrational `√a` and the whole route declines.
            "prove_derivative retries under simplify_radicals",
            "    if derivative_radical != derivative || claimed_radical != *claimed {",
            "    if false {",
        ),
    ],
)


# `hall-marriage-in-kernel` -- Hall's marriage theorem (ADR-1645).
#
# Three guards, one per thing the assembly could get wrong while still
# compiling as Rust. All three are caught by the KERNEL rather than by an
# assertion: the trusted gate is what rejects a weakened measure, a swapped
# branch and a collapsed pair of conjuncts, so the tests that die are every
# test in the filter that builds the prelude.
#
# The second and third are the two the lane's brief named. The first is the
# one `hall_descent_tests::the_subset_measure_conclusion_is_strict` exists to
# catch independently of the induction, by inferring the applied lemma's type
# and comparing it against the weak relation.
# --------------------------------------------------------------------------

SUITES["hall-marriage-in-kernel"] = (
    "crates/axeyum-lean-kernel/src/nat_prelude/hall_marriage.rs",
    Cargo(
        ("--release", "-p", "axeyum-lean-kernel", "--lib", "nat_prelude::hall_"),
        "hall-marriage-in-kernel",
    ),
    [
        (
            # The descent measure must be STRICT. `Nat.lt a b` unfolds to
            # `Nat.le (succ a) b`, which is not `Nat.le a b`, so the weakened
            # statement no longer has the proof's type.
            "the subset descent measure is a strict inequality",
            "        let concl = d.lt(card_t, card_s);",
            "        let concl = d.le(card_t, card_s);",
            "crates/axeyum-lean-kernel/src/nat_prelude/hall_descent.rs",
        ),
        (
            # The critical branch consumes `anySubset ... = true` and the
            # non-critical one `= false`. Exchanging them is type-correct in
            # Rust and rejected by the kernel.
            "the critical and non-critical branches are not exchanged",
            "            goal,\n            on_search_true,\n            right_case,",
            "            goal,\n            right_case,\n            on_search_true,",
        ),
        (
            # `0 < card t` and `0 < card (sdiff s t)` are the two nonemptiness
            # facts the two recursive calls need, on opposite sides of the
            # split. Collapsing them leaves the critical branch offering
            # `Le 1 (card t)` where `Le 1 (card (sdiff s t))` is demanded.
            "the two positivity conjuncts are not the same test twice",
            "    let included = d.const_app(p.finset_subset_fixed, &[s, t]);\n"
            "    let nonempty = d.ble(one, card_t);\n"
            "    let proper = d.ble(one, card_diff);",
            "    let included = d.const_app(p.finset_subset_fixed, &[s, t]);\n"
            "    let nonempty = d.ble(one, card_t);\n"
            "    let proper = d.ble(one, card_t);",
        ),
    ],
)


# `psatz` -- the Positivstellensatz producer (ADR-1649).
#
# Two things this suite measures, and they are not the same thing.
#
# The SEARCH mutants (the LDL^T pivot guards) ask whether the PSD decision is
# load-bearing: a search that says "PSD" of an indefinite matrix would hand the
# emitter a certificate for a polynomial that is negative somewhere.  That is
# caught downstream -- `ring::rat` will not confirm the identity -- so these
# measure the search's own honesty, not soundness.
#
# The REFUSAL mutants (`PsdNotSos`, the dual-witness check) ask whether the
# producer's two FINDING declines mean what they say.  `PsdNotSos` is the one
# refusal here that is a claim about mathematics rather than about the
# producer, and a claim nobody can falsify is the defect CLAUDE.md names.
# --------------------------------------------------------------------------

SUITES["psatz"] = (
    "crates/axeyum-lean-kernel/src/psatz.rs",
    Cargo(
        ("-p", "axeyum-lean-kernel", "--release", "--lib", "psatz"),
        "psatz",
    ),
    [
        (
            # THE BRIEF'S FIRST MUTANT as a source mutation: a form
            # coefficient's SIGN is dropped, so `(x - y)^2` is emitted as
            # `(x + y)^2` -- a certificate for the wrong difference.
            "a cleared form's coefficient sign reaches the emitted term",
            "        let signed = if c < 0 { rneg(d, base) } else { base };",
            "        let signed = base;",
            "crates/axeyum-lean-kernel/src/psatz/rat.rs",
        ),
        (
            # THE BRIEF'S SECOND MUTANT: the Motzkin refusal reason.
            "the verified-witness refusal is PsdNotSos and not something else",
            "                Err(Decline::PsdNotSos)",
            "                Err(Decline::DualWitnessInvalid)",
            "crates/axeyum-lean-kernel/src/psatz/rat.rs",
        ),
        (
            # `PsdNotSos` must mean the witness was CHECKED, not offered.
            "a supplied dual witness is verified rather than believed",
            "            return if witness.verifies(&difference, vars)? {",
            "            return if true {",
            "crates/axeyum-lean-kernel/src/psatz/rat.rs",
        ),
        (
            "a negative LDL pivot is a NotPsd finding",
            "            if pivot.is_negative() {\n"
            "                return Err(Decline::NotPsd { pivot: i });\n"
            "            }",
            "            if false {\n"
            "                return Err(Decline::NotPsd { pivot: i });\n"
            "            }",
        ),
        (
            "a zero pivot beside a nonzero entry is a NotPsd finding",
            "                if work[i][(i + 1)..n].iter().any(|entry| !entry.is_zero()) {\n"
            "                    return Err(Decline::NotPsd { pivot: i });\n"
            "                }",
            "                if false {\n"
            "                    return Err(Decline::NotPsd { pivot: i });\n"
            "                }",
        ),
        (
            # Without the division the emitted term proves `0 <= 4p`, not
            # `0 <= p`, so the KERNEL is what refuses it.
            "the denominator-clearing scale is divided back out",
            "    if scale <= 1 {\n        return h_total;\n    }",
            "    if true {\n        return h_total;\n    }",
            "crates/axeyum-lean-kernel/src/psatz/rat.rs",
        ),
    ],
)


SUITES["arith-upoly-certificates"] = (
    "crates/axeyum-arith/src/upoly.rs",
    Cargo(("-p", "axeyum-arith", "--lib", "upoly::"), "arith-upoly-certificates"),
    [
        # -- BezoutCertificate::verify, one mutation per guard ----------------
        (
            # Bezout certifies a gcd only up to sign (design note 3.2), so the
            # normalization is pinned rather than assumed.
            "the integer gcd's sign is pinned non-negative",
            "    if certificate.gcd.sign() != Sign::Plus {\n        return false;\n    }",
            "    if false {\n        return false;\n    }",
        ),
        (
            "the Bezout identity is re-multiplied",
            "    if combination != certificate.gcd {\n        return false;\n    }",
            "    let _ = &combination;\n    if false {\n        return false;\n    }",
        ),
        (
            # `u*a + v*b` is a multiple of the true gcd for ANY cofactors, so
            # the identity alone admits `6*1 + 4*1 = 10`, which divides neither.
            "the claimed integer gcd must divide both inputs",
            "        if !int_is_zero(&(input % &certificate.gcd)) {\n            return false;\n        }",
            "        let _ = input;\n        if false {\n            return false;\n        }",
        ),
        # -- SturmCertificate::verify ----------------------------------------
        (
            # A member rescaled by a positive constant changes NO sign
            # variation, so the count guard is blind to it and only the
            # rebuild can catch it.
            "the chain is rebuilt from its own recorded first member",
            "    if rebuilt.members() != recorded.as_slice() {\n        return false;\n    }",
            "    let _ = rebuilt.members();\n    if false {\n        return false;\n    }",
        ),
        (
            "the claimed root count is recounted from the recorded chain",
            "    at_lower.saturating_sub(at_upper) == certificate.root_count",
            "    let _ = (at_lower, at_upper);\n    true",
        ),
        (
            # `saturating_sub` reads 0 on an inverted interval, so a
            # zero-root certificate would otherwise be accepted backwards.
            "the interval must not be inverted",
            "    if certificate.lower > certificate.upper {\n        return false;\n    }",
            "    if false {\n        return false;\n    }",
        ),
        # -- PolyBezoutCertificate::verify (Q[x]) -----------------------------
        (
            "the Q[x] gcd is monic",
            "        if self.gcd.leading() != rat_one() {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            "the Q[x] Bezout identity is re-multiplied",
            "        if combination != self.gcd {\n            return false;\n        }",
            "        let _ = &combination;\n        if false {\n            return false;\n        }",
        ),
        (
            # `x*(x-1) - x*(x-2) = x` hits the identity and divides neither.
            "the claimed Q[x] gcd must divide both inputs",
            "            if !remainder.is_zero() {\n                return false;\n            }",
            "            let _ = &remainder;\n            if false {\n                return false;\n            }",
        ),
        # -- PolyGcdCertificate::verify (Z[x], not a Bezout domain) -----------
        (
            "the Z[x] gcd's leading coefficient is positive",
            "        if self.gcd.leading().sign() != Sign::Plus {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            "the first divisibility quotient is re-multiplied",
            "        if self.gcd.mul(&self.quotient_a) != self.input_a {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            # The producer computes the content SEPARATELY from the primitive
            # part, so the receipt records it separately (design note 6).
            "the recorded content is the gcd of the two contents",
            "        if self.gcd.content() != self.content {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            # Z[x] is not a Bezout domain, so `g divides both` does not make g
            # GREATEST; the Q[x] witness on the primitive parts is what does.
            "the Q[x] maximality witness is checked",
            "        if !self.maximality.verify() {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
    ],
)


# --------------------------------------------------------------------------
# `cas-atom-key` -- the canonical form a transcendental atom is keyed on
# (`crates/axeyum-cas/src/lib.rs`, `atom_argument_canonical_key`).
#
# `equal` refuted `exp(-((1/2)/s)*u^2) = exp(-u^2/(2*s))`, one function under
# two spellings, because `atom_name` keyed the atom on the rendering of an
# unreduced `RatFunc`.  `RatFunc::canonical_key_form` picks a representative:
# divide the `num`/`den` pair by the denominator's signed content, after a GCD
# reduction where there is a polynomial factor to cancel.  These five mutants
# take out one part of that each, plus the guard that turns what the key still
# cannot reach into a decline.
#
# A guard here is falsifiable only against a SATISFIABLE query -- an equal pair
# for the parts that make two spellings meet, an unequal pair for the part that
# keeps two functions apart -- which is why the suite's tests come in both
# directions.
#
# MEASURED 2026-09-06, baseline green at 14 tests:
#
#   content cancellation gone   killed 4
#   sign normalization gone     killed 1  a_sign_moved_into_the_denominator
#   key ignores the denominator killed 1  the_denominator_is_part_of_the_key
#   GCD reduction gone          killed 1  a_common_polynomial_factor_is_cancelled
#   uncanonical guard gone      killed 1  a_content_beyond_i128_declines_...
#
# Four of five isolate exactly one test. The content mutant kills four because
# the reported input IS a moved constant scale, and the module states it three
# ways on purpose -- through `equal`, through every head, and at the key itself
# -- plus its own fixture. That is one distinction with four views, not four
# guards, and the number is left here rather than tuned down to one.
# --------------------------------------------------------------------------

SUITES["cas-atom-key"] = (
    "crates/axeyum-cas/src/lib.rs",
    Cargo(
        (
            "-j",
            "4",
            "-p",
            "axeyum-cas",
            "--lib",
            "atom_argument_canonical_key::",
        ),
        "cas-atom-key",
    ),
    [
        (
            "the content cancellation is gone: the key keeps whatever integer "
            "scale the source spelling happened to write",
            "        let magnitude = Rational::checked_new(numerator_gcd, denominator_lcm)?;",
            "        let magnitude = Rational::integer(1);",
        ),
        (
            "the sign normalization is gone: a minus sign in the denominator "
            "keys differently from the same sign in the numerator",
            "        if self.leading_term()?.1.checked_numerator()? < 0 {\n"
            "            magnitude.checked_neg()\n"
            "        } else {\n"
            "            Some(magnitude)\n"
            "        }",
            "        Some(magnitude)",
        ),
        (
            "the key ignores the denominator entirely, so two functions that "
            "differ only there collide",
            "        let num = rf.num.to_expr();\n"
            "        if rf.den == MultiPoly::constant(Rational::integer(1)) {\n"
            "            num\n"
            "        } else {\n"
            "            CasExpr::Div(Box::new(num), Box::new(rf.den.to_expr()))\n"
            "        }",
            "        rf.num.to_expr()",
        ),
        (
            "the GCD reduction is gone: a common polynomial factor survives in "
            "the key",
            "        let base = if multipoly_as_constant(&self.den).is_some() {\n"
            "            self.clone()\n"
            "        } else {\n"
            "            self.reduced().unwrap_or_else(|| self.clone())\n"
            "        };",
            "        let base = self.clone();",
        ),
        (
            "the uncanonical-atom guard is gone: an argument the key could not "
            "canonicalize is refuted instead of declined",
            "        Ok(witness) if witness.mentions_uncanonical_atom() => "
            "Err(ZeroTestDecline::RelationBlind(\n"
            "            RelationLimit::UncanonicalAtomKey,\n"
            "        )),",
            "",
        ),
    ],
)




# Item 5 wave five (`docs/math-department/13-computer-algebra.md`): matrix
# groups over ℚ. Every mutation below deletes or weakens ONE guard in
# `FiniteRationalGroupCertificate::verify`,
# `InfiniteRationalGroupCertificate::verify`, or the producer's two cheap
# infiniteness tests.
#
# Two guards are deliberately absent from this list, and the reason is the
# finding rather than an omission:
#
# - a CONNECTIVITY check (every listed element reachable from the identity)
#   was written first and then removed, because it cannot fail: a finite set
#   containing the identity and closed under right multiplication by the
#   generators already contains the group they generate, so with the count
#   guard in place the two sets are equal. `verify`'s doc carries the argument.
# - the ORDER-DIVIDES-`M(n)` guard is a cross-check, not an independent
#   constraint on a valid certificate -- a real finite subgroup's order divides
#   the Minkowski bound by the theorem. It is mutated below anyway because its
#   POSITION in the check order is load-bearing: it runs before the element
#   list is examined, which is what makes a bogus order-5 "finite" certificate
#   report the mathematically informative failure instead of a count mismatch.
SUITES["cas-matgroup-q"] = (
    "crates/axeyum-cas/src/matgroup_q.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "matgroup_q"), "cas-matgroup-2"),
    [
        (
            "the reduction modulus must be ODD (Minkowski is false at 2)",
            "    if prime <= 2 || !is_prime(prime) {",
            "    if !is_prime(prime) {",
        ),
        (
            "the carried Minkowski bound is recomputed, not trusted",
            """        if self.minkowski_bound != minkowski_bound(self.n) {
            return Err(RationalGroupFailure::MinkowskiBoundWrong);
        }
""",
            "",
        ),
        (
            "a finite group's order divides M(n)",
            """        if (&self.minkowski_bound % BigInt::from(self.reduced_order)) != BigInt::from(0) {
            return Err(RationalGroupFailure::OrderDoesNotDivideMinkowskiBound);
        }
""",
            "",
        ),
        (
            "the element list is sorted and distinct",
            """        if !self.elements.windows(2).all(|w| w[0] < w[1]) {
            return Err(RationalGroupFailure::ElementsNotDistinct);
        }
""",
            "",
        ),
        (
            "the element count is the reduced order",
            """        if u128::try_from(self.elements.len()).unwrap_or(u128::MAX) != self.reduced_order {
            return Err(RationalGroupFailure::ElementCountWrong {
                claimed: self.reduced_order,
                listed: self.elements.len(),
            });
        }
""",
            "",
        ),
        (
            "the identity is in the element list",
            """        if !set.contains(&id) {
            return Err(RationalGroupFailure::IdentityMissing);
        }
""",
            "",
        ),
        (
            "every generator is in the element list",
            """        for (gi, g) in self.generators.iter().enumerate() {
            if !set.contains(g) {
                return Err(RationalGroupFailure::GeneratorMissing {
                    generator_index: gi,
                });
            }
        }
""",
            "",
        ),
        (
            "the element list is closed under the generators",
            """        for (ei, e) in self.elements.iter().enumerate() {
            for (gi, g) in self.generators.iter().enumerate() {
                if !set.contains(&mat_mul(e, g)) {
                    return Err(RationalGroupFailure::NotClosed {
                        element_index: ei,
                        generator_index: gi,
                    });
                }
            }
        }
""",
            "",
        ),
        (
            "the producer's trace bound is |tr| > n, not |tr| > n + 1",
            """                let tr = trace_q(&product);
                if tr.abs() > n_as_rational {""",
            """                let tr = trace_q(&product);
                if tr.abs() > &n_as_rational + &one() {""",
        ),
        (
            "the producer tests each generator's determinant for being a unit",
            """        let det = det_q(g);
        if det.abs() != one() {
            return Some(InfiniteRoute::DeterminantNotUnit {
                word: vec![gi],
                determinant: det,
            });
        }
""",
            "",
        ),
        (
            "the overflow route's witnesses are pairwise distinct",
            """                    if !values.insert(value) {
                        return Err(RationalGroupFailure::WitnessesNotDistinct);
                    }""",
            "                    values.insert(value);",
        ),
        (
            "the overflow route needs MORE witnesses than the reduced order",
            "                if u128::try_from(distinct).unwrap_or(u128::MAX) <= *reduced_order {",
            "                if u128::try_from(distinct).unwrap_or(u128::MAX) < *reduced_order {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `cas-fallback-gate` -- when the zero-test hands an input to the unbounded
# fallback (`crates/axeyum-cas/src/lib.rs`, `fallback_entry_gate`).
#
# The fallback (ADR-1670) used to run on every `ZeroTest::Unknown` the bounded
# `i128` core produced, and `Unknown` meant BOTH "exact arithmetic overflowed"
# (the unbounded ring is the fix) and "this left the fragment" (the unbounded
# ring runs the same normal form and stops in the same place).  Wave four
# classifies the exit and routes on the class.
#
# The gate is the only thing in the zero-test that can turn a DECISION into an
# `Unknown` by declining to look, and in the head-gated class the verdict is
# `Unknown` either way -- so nothing but the entry COUNT can see the difference.
# That is why the two route tests read a per-thread counter rather than a
# verdict, and why the mutants below are pointed at the routing rather than at
# the arithmetic.
#
# MEASURED 2026-09-06, baseline green at 14 tests, all six killed:
#
#   gate always enters          killed 1  a_head_gated_input_never_reaches_the_fallback
#   gate never enters           killed 4  a_multiplicative_atom_relation_..._still_enters,
#                                         a_relation_blind_input_..._still_certifies,
#                                         an_overflow_is_classified_..._decides_it,
#                                         a_plain_overflow_still_reaches_the_fallback
#   head precedence gone        killed 3  an_exp_coefficient_past_u32_...,
#                                         a_declined_head_is_named_...,
#                                         a_head_gated_input_never_reaches_the_fallback
#   gate stops consulting ring  killed 4  the_entry_gate_names_exactly_the_heads_...,
#                                         plus the three above
#   division-by-zero merged     killed 1  a_division_by_the_zero_function_is_named_...
#   exp u32 range merged        killed 1  an_exp_coefficient_past_u32_is_out_of_fragment_...
#
# Three of six isolate exactly one test, and the one the slice is FOR is among
# them: "the gate always enters" -- the state of the world before this lane --
# is killed by exactly `a_head_gated_input_never_reaches_the_fallback`, which is
# the only test that can see it, because the verdict is `Unknown` either way and
# only the entry COUNT differs.
#
# The other three are not guards but capability, and a one-test kill would have
# been the wrong outcome for them:
#
#   "gate never enters" removes the unbounded fallback from the engine, so it
#   should take every test that depends on the fallback deciding, and it does.
#
#   "head precedence gone" and "gate stops consulting ring" are two ways to sever
#   the same wire, so they kill overlapping sets.  Note what the SECOND one shows
#   and the first cannot: an earlier draft of this family mutated
#   `big_ring_declines_head` instead, and that mutant CANNOT kill
#   `the_entry_gate_names_exactly_the_heads_the_ring_declines` -- the normalizer
#   and the gate both read that one predicate, so they stay in agreement and the
#   consistency test passes over a broken engine.  A single-source predicate makes
#   its own consistency test unfalsifiable; the mutant that falsifies it is the
#   one that severs the gate from the ring, which is why that is the one here.
# --------------------------------------------------------------------------

SUITES["cas-fallback-gate"] = (
    "crates/axeyum-cas/src/lib.rs",
    Cargo(
        (
            "-j",
            "4",
            "-p",
            "axeyum-cas",
            "--lib",
            "fallback_entry_gate::",
        ),
        "cas-fallback-gate",
    ),
    [
        (
            "the gate always enters: every decline is handed to the fallback "
            "again, including the heads it cannot normalize",
            "            ZeroTestDecline::Overflowed | ZeroTestDecline::RelationBlind(_) => true,\n"
            "            ZeroTestDecline::OutOfFragment(_) => false,",
            "            _ => true,",
        ),
        (
            "the gate never enters: the unbounded fallback is unreachable, so "
            "an overflow can no longer be decided",
            "            ZeroTestDecline::Overflowed | ZeroTestDecline::RelationBlind(_) => true,\n"
            "            ZeroTestDecline::OutOfFragment(_) => false,",
            "            _ => false,",
        ),
        (
            "the head precedence is gone: a mixed input (an overflowing "
            "polynomial plus one `exp`) classifies by its arithmetic and enters",
            "    match unbounded_ring_declined_head(a).or_else(|| unbounded_ring_declined_head(b)) {\n"
            "        Some(head) => {\n"
            "            note_head_gated_decline(&reason);\n"
            "            ZeroTestDecline::OutOfFragment(FragmentLimit::UnboundedRingDeclinesHead(head))\n"
            "        }\n"
            "        None => reason,\n"
            "    }",
            "    reason",
        ),
        (
            "the gate stops consulting the ring: `unbounded_ring_declined_head` "
            "never names a head, while the normalizer still declines `exp`",
            "            if big_ring_declines_head(*func) {\n"
            "                Some(func.name())\n"
            "            } else {\n"
            "                unbounded_ring_declined_head(arg)\n"
            "            }",
            "            unbounded_ring_declined_head(arg)",
        ),
        (
            "a division by the zero function is classified as an overflow, so "
            "the fallback is entered to reach the same `None`",
            "            if divisor.num.is_zero() {\n"
            "                return Err(ZeroTestDecline::OutOfFragment(\n"
            "                    FragmentLimit::DivisionByZeroFunction,\n"
            "                ));\n"
            "            }",
            "",
        ),
        (
            "an `exp` coefficient past the shared `u32` exponent range is "
            "classified as an overflow instead of a fragment limit",
            "            let power = u32::try_from(coeff.numerator().unsigned_abs()).map_err(|_| {\n"
            "                ZeroTestDecline::OutOfFragment(FragmentLimit::ExpCoefficientOutOfRange)\n"
            "            })?;",
            "            let power = u32::try_from(coeff.numerator().unsigned_abs())\n"
            "                .map_err(|_| ZeroTestDecline::Overflowed)?;",
        ),
    ],
)

# `arith-enclosure-rounding` -- the outward dyadic rounding of the `sqrt` and
# `ln` enclosure kernels (ADR-1710 migration slice 2,
# `crates/axeyum-arith/src/lib.rs` + `crates/axeyum-cas/src/enclosure*.rs`).
#
# Slice 2 moved three roundings onto `Dyadic` and added two ARGUMENT roundings
# that were not there before.  Every one of them is a soundness claim, and the
# family below is one mutation per claim.  Two things about it are worth
# reading rather than counting.
#
# **The two fallbacks are textually identical and live in the same file.**
# `sqrt_point` and `ln_point` both spell the below-the-grid-step guard as
# `let low_argument = { let floor = dyadic_floor(p, bits); if
# floor.is_positive() { floor } else { p.clone() } };`, so the bare body is an
# AMBIGUOUS ANCHOR -- two matches, nobody can say which copy was mutated.  M1
# and M2 therefore anchor on the body PLUS the comment above it, which is the
# only text that differs between them.
#
# **The filter is narrow on purpose, and M3 is not in this family at all.**
# M3 removes the per-iterate grid rounding, which does not make Newton *wrong*
# -- it makes it EXACT, and an exact rational Newton iterate squares its
# denominator on every step.  So the mutant does not fail fast; it computes, in
# debug `BigRational`, for as long as you let it.  The slice-2 lane reported
# about nine CPU-minutes for the precision-200 `sqrt 2` digit test, which is
# why the filter here stops at order 128 and never reaches that test.  That was
# not enough: measured 2026-09-06, M3 inside this seven-test filter was still
# running after **47 CPU-minutes** and had to be killed, while the same seven
# tests unmutated finish in **7.2 s**.  The expensive test is
# `sqrt_point_brackets_the_root_over_a_deterministic_corpus` -- 600
# `sqrt_point` calls -- not the digit test the earlier warning named.
#
# So M3 lives in `arith-enclosure-rounding-iterate` below, against the ONE
# bounded test written to catch it.  Splitting it is not bookkeeping: a
# mutation that runs forever is reported as neither `killed` nor `SURVIVED`,
# and an unmeasurable mutation sitting in a family is exactly the "the harness
# could not tell" outcome this file exists to keep separate from a finding.
#
# M6 (the direction of `dyadic_ceil`) kills **five** of the seven, measured
# 2026-09-06, and that is the correct outcome rather than a defect in the
# family: `dyadic_ceil` is the single entry both kernels' upper endpoint goes
# through, so reversing it breaks the `sqrt` bracket, the `ln` hull and the
# legacy differential at once.  A guard that only one test could remove would
# be the surprising result here.  The two survivors are the two that never
# touch the upper endpoint: `coarsen_to_bits_...`, which calls
# `Dyadic::rationals_outward_at_exponent` directly rather than through
# `dyadic_ceil`, and `sqrt_point_keeps_a_positive_lower_endpoint_...`, which is
# about the FLOOR.  M4 kills two for the mirror-image reason: `coarsen` in
# `enclosure_special.rs` is one call to `coarsen_to_bits`, so the legacy
# differential dies with it.
# --------------------------------------------------------------------------

SUITES["arith-enclosure-rounding"] = (
    "crates/axeyum-cas/src/enclosure.rs",
    Cargo(
        (
            "-p",
            "axeyum-cas",
            "--lib",
            "--",
            "enclosure::tests::sqrt_point",
            "enclosure::tests::ln_point",
            "enclosure::tests::coarsen_to_bits",
            "enclosure_special::tests::the_dyadic_route",
        ),
        "arith-enclosure-rounding",
    ),
    [
        (
            # M1. Below the grid step `floor` is 0, so `low_argument/x` is 0 and
            # the lower endpoint collapses: still sound, and useless.
            "sqrt_point falls back to the exact argument below the grid step",
            "    // Rounding DOWN can reach 0 for a `p` below the grid step; the exact `p` is\n"
            "    // the sound fallback there, as in `ln_point`.\n"
            "    let low_argument = {\n"
            "        let floor = crate::enclosure_special::dyadic_floor(p, bits);\n"
            "        if floor.is_positive() {\n"
            "            floor\n"
            "        } else {\n"
            "            p.clone()\n"
            "        }\n"
            "    };",
            "    let low_argument = crate::enclosure_special::dyadic_floor(p, bits);",
        ),
        (
            # M2. The same guard in `ln_point`, where the failure is louder:
            # `ln 0` is not a number, so the head DECLINES for an ordinary
            # argument rather than returning a wide answer.
            "ln_point falls back to the exact argument below the grid step",
            "    // Rounding DOWN can reach 0 for a `p` below the grid step, and `ln 0` is\n"
            "    // not a number. Falling back to the exact `p` there is sound (it is the\n"
            "    // identity rounding) and costs only the speed-up, never the answer.\n"
            "    let low_argument = {\n"
            "        let floor = crate::enclosure_special::dyadic_floor(p, bits);\n"
            "        if floor.is_positive() {\n"
            "            floor\n"
            "        } else {\n"
            "            p.clone()\n"
            "        }\n"
            "    };",
            "    let low_argument = crate::enclosure_special::dyadic_floor(p, bits);",
        ),
        (
            # M4. `coarsen_to_bits` is the module's ONE dyadic entry point.
            # Returning the input unchanged is sound (it contains itself) and
            # loses the bounded denominator that is the whole point.
            "coarsen_to_bits actually rounds onto the grid",
            "            Some((lo, hi)) => BigInterval {\n"
            "                lo: lo.to_rational(),\n"
            "                hi: hi.to_rational(),\n"
            "            },\n"
            "            None => self.clone(),",
            "            Some((lo, hi)) => {\n"
            "                let _ = (lo, hi);\n"
            "                self.clone()\n"
            "            }\n"
            "            None => self.clone(),",
        ),
        (
            # M5. `ln` is increasing, so `[ln(floor p), ln(ceil p)]` contains
            # `ln p` and either endpoint alone does not.  Keeping only the
            # lower one returns an interval that is strictly BELOW the value --
            # a wrong answer, not a wide one.
            "ln_point hulls both rounded endpoints",
            "    let high = crate::enclosure_special::ln_large(&high_argument, order)?;\n"
            "    BigInterval::new(low.lo.clone(), high.hi)",
            "    let high = crate::enclosure_special::ln_large(&high_argument, order)?;\n"
            "    let _ = high;\n"
            "    BigInterval::new(low.lo.clone(), low.hi.clone())",
        ),
        (
            # M6. The direction itself.  `dyadic_ceil` rounds directly rather
            # than as `-floor(-x)` precisely so that one `Round::` names the
            # answer; this mutation is the defect that spelling exists to make
            # visible.  Kills more than one; see the note above.
            "dyadic_ceil rounds UP",
            "    Dyadic::from_rational_at_exponent(x, grid_exponent(bits), Round::Up)",
            "    Dyadic::from_rational_at_exponent(x, grid_exponent(bits), Round::Down)",
            "crates/axeyum-cas/src/enclosure_special.rs",
        ),
    ],
)


# Item 5 wave five: character tables. Each mutation removes one check from
# `CharacterTableCertificate::verify` or one bound from the abelian producer.
#
# COLUMN orthogonality is deliberately NOT mutated here, and that is a
# measurement rather than an oversight: for a SQUARE table the two
# orthogonality relations are the two halves of `U U* = I` and `U* U = I` for
# the same unitary matrix, so column orthogonality cannot fail once row
# orthogonality holds. It is kept as a cross-check on the row computation and
# documented as such, not claimed as an independent constraint.
SUITES["cas-chartable"] = (
    "crates/axeyum-cas/src/chartable.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "chartable"), "cas-matgroup-2"),
    [
        (
            "the carried conjugacy classes are verified before anything else",
            """        if self.classes.verify().is_err() {
            return Err(CharacterTableFailure::ClassesInvalid);
        }
""",
            "",
        ),
        (
            "the table is square on the classes",
            """        if self.table.len() != count {
            return Err(CharacterTableFailure::NotSquare {
                classes: count,
                rows: self.table.len(),
            });
        }
""",
            "",
        ),
        (
            "every row is as wide as the class list",
            """            if row.len() != count {
                return Err(CharacterTableFailure::RowWidthWrong {
                    row: i,
                    width: row.len(),
                });
            }
""",
            "",
        ),
        (
            "the conductor is the RECOMPUTED exponent, not a padded field",
            """        if self.conductor != data.exponent {
            return Err(CharacterTableFailure::ConductorIsNotTheExponent {
                claimed: self.conductor,
                exponent: data.exponent,
            });
        }
""",
            "",
        ),
        (
            "every entry lives in the field the conductor names",
            """                if entry.conductor != self.conductor || entry.coefficients.len() != width {
                    return Err(CharacterTableFailure::EntryOutsideTheField { row: i, column: k });
                }
""",
            "",
        ),
        (
            "row orthogonality",
            "        self.check_row_orthogonality(&data)?;\n",
            "",
        ),
        (
            "the degrees are positive integers dividing |G|, one trivial row",
            "        self.check_degrees_and_trivial_row(&data)?;\n",
            "",
        ),
        (
            "the Galois relation sigma_t(chi(g)) = chi(g^t)",
            "        self.check_galois(&data)",
            "        let _ = self.check_galois(&data);\n        Ok(())",
        ),
        (
            "the abelian producer refuses a nonabelian group",
            """        if class.len() != 1 {
            return Err(CharacterTableError::NotAbelian {
                class: index,
                size: class.len(),
            });
        }
""",
            "",
        ),
        (
            "the abelian producer's search bound",
            "    if tuples > ABELIAN_SEARCH_BOUND {",
            "    if tuples > ABELIAN_SEARCH_BOUND * 1_000 {",
        ),
    ],
)


# --------------------------------------------------------------------------
# The exact asymptotic amplitude guards (lane cas-fps-4, file 13 item 3 wave
# four).
#
# Every route here can only turn a decline into a NUMBER, so the risk is an
# over-eager acceptance: an amplitude computed for a function whose dominant
# singularity is not unique, not real, or not the one the certificate names.
# Each mutation below removes exactly one of the guards in
# `AmplitudeCertificate::verify` that refuse those, and each is paired with the
# forged certificate that dies when it is gone.
#
# The order of the two amplitude checks is load-bearing and is why both are
# killable: the partial-fraction cross-check runs BEFORE the residue
# recomputation, so a forged rational amplitude is refused by the cross-check
# and a forged ALGEBRAIC one (which the machine-width partial-fraction route
# cannot express) by the recomputation. Put the recomputation first and the
# cross-check becomes unkillable.
# --------------------------------------------------------------------------

SUITES["cas-fps-amplitude"] = (
    "crates/axeyum-cas/src/fps_amplitude.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "fps_amplitude::"), "cas-fps-amplitude"),
    [
        (
            # The certificate must describe the same function its radius does.
            "the amplitude and radius certificates must name one function",
            "        if self.radius.numerator != numerator || self.radius.denominator != denominator {\n"
            "            return Err(AmplitudeError::FunctionMismatch);\n        }",
            "        if false {\n            return Err(AmplitudeError::FunctionMismatch);\n        }",
        ),
        (
            # A stated tolerance looser than the module's cap would let a forger
            # buy acceptance by widening the claim.
            "a tolerance above the module cap is refused",
            "        if !self.tolerance.is_positive() || self.tolerance > tolerance_cap() {\n"
            "            return Err(AmplitudeError::ToleranceTooLoose);\n        }",
            "        if false {\n            return Err(AmplitudeError::ToleranceTooLoose);\n        }",
        ),
        (
            # A non-monic factor is not the minimal polynomial of anything, and
            # the number-field arithmetic downstream assumes it is.
            "the dominant factor must be monic",
            "        if declared_degree == 0 || !declared[declared_degree].is_one() {\n"
            "            return Err(AmplitudeError::DominantFactorNotMonic);\n        }",
            "        if false {\n            return Err(AmplitudeError::DominantFactorNotMonic);\n        }",
        ),
        (
            # TWO factors attaining the radius means two singularities of equal
            # modulus and no single amplitude. Without this the last one wins.
            "exactly one factor may attain the radius",
            "        if attaining != 1 {\n"
            "            return Err(AmplitudeError::SharedDominantModulus { factors: attaining });\n        }",
            "        if false {\n"
            "            return Err(AmplitudeError::SharedDominantModulus { factors: attaining });\n        }",
        ),
        (
            # The declared factor and multiplicity must be the ones the radius
            # certificate's own factorization carries.
            "the declared dominant factor and multiplicity must match the factorization",
            "        if monic(&bound.factor) != declared || bound.multiplicity != self.multiplicity {\n"
            "            return Err(AmplitudeError::DominantFactorMismatch);\n        }",
            "        if false {\n            return Err(AmplitudeError::DominantFactorMismatch);\n        }",
        ),
        (
            # `f^m * s = q` is what makes `m` the pole's ORDER rather than a
            # number the certificate asserts.
            "the factor/cofactor split must reproduce the reduced denominator",
            "        if let Some(degree) = first_disagreement(&rebuilt, &self.radius.reduced_denominator) {\n"
            "            return Err(AmplitudeError::CofactorMismatch { degree });\n        }",
            "        if let Some(degree) = first_disagreement(&rebuilt, &rebuilt) {\n"
            "            return Err(AmplitudeError::CofactorMismatch { degree });\n        }",
        ),
        (
            # A rational pole that is not a root of the factor is not a pole.
            "a rational pole must be a root of the dominant factor",
            "                if !eval(&factor, value).is_zero() {\n"
            "                    return Err(AmplitudeError::PoleNotARoot);\n                }",
            "                if false {\n"
            "                    return Err(AmplitudeError::PoleNotARoot);\n                }",
        ),
        (
            # An algebraic pole is named by a bracket; a bracket naming a
            # different polynomial's root names nothing.
            "an algebraic pole's minimal polynomial must be the dominant factor",
            "                if trim(minimal_polynomial.clone()) != factor {\n"
            "                    return Err(AmplitudeError::MinimalPolynomialMismatch);\n                }",
            "                if false {\n"
            "                    return Err(AmplitudeError::MinimalPolynomialMismatch);\n                }",
        ),
        (
            # `lower >= upper` is not a bracket. Killed by the degenerate
            # bracket; the STRADDLING half of the same condition is caught
            # downstream by `modulus_interval`, so only the ordering half is
            # load-bearing here.
            "a pole bracket must be properly ordered",
            "                if lower >= upper || !(lower.is_positive() || upper.is_negative()) {\n"
            "                    return Err(AmplitudeError::MalformedPoleBracket);\n                }",
            "                if !(lower.is_positive() || upper.is_negative()) {\n"
            "                    return Err(AmplitudeError::MalformedPoleBracket);\n                }",
        ),
        (
            # A bracket holding two roots does not say WHICH root is the pole.
            "the pole bracket must isolate exactly one root",
            "                if count != 1 {\n"
            "                    return Err(AmplitudeError::PoleNotIsolated {\n"
            "                        expected: 1,\n                        found: count,\n                    });\n                }",
            "                if false {\n"
            "                    return Err(AmplitudeError::PoleNotIsolated {\n"
            "                        expected: 1,\n                        found: count,\n                    });\n                }",
        ),
        (
            # The pole's modulus must be inside the radius's certified bracket;
            # without it the SUBDOMINANT root of the same factor is accepted.
            "the pole's modulus must lie inside the radius bracket",
            "        if modulus_lower < *bracket_lower || modulus_upper > *bracket_upper {\n"
            "            return Err(AmplitudeError::PoleModulusMismatch);\n        }",
            "        if false {\n            return Err(AmplitudeError::PoleModulusMismatch);\n        }",
        ),
        (
            # THIS ONE SURVIVES, and the impossibility is the finding, not an
            # oversight. It is a fail-closed self-check: the modulus polynomial
            # divides the global one, the radius certificate has already been
            # verified to have exactly one root of that product at or below the
            # bracket's upper end, and the modulus-polynomial theorem puts
            # |zeta| among its roots -- so with the containment guard above
            # holding, `below` can only be 1. It stays because it is what would
            # catch a future modulus route whose polynomial does not carry every
            # root modulus, and nothing else would.
            "the pole must be the factor's minimal-modulus root",
            "        if below != 1 {\n"
            "            return Err(AmplitudeError::PoleModulusNotMinimal { found: below });\n        }",
            "        if false {\n"
            "            return Err(AmplitudeError::PoleModulusNotMinimal { found: below });\n        }",
        ),
        (
            # The uniqueness test: without it a conjugate pair or a +-rho pair
            # inside ONE irreducible factor is accepted and an amplitude is
            # reported for a periodic sequence.
            "the minimal modulus must be attained by exactly one root",
            "            Some(false) => return Err(AmplitudeError::DominantModulusNotSimple),",
            "            Some(false) => {}",
        ),
        (
            # The independent second route to C.
            "the partial-fraction cross-check must agree",
            "            Some(value) if value != *claimed => Err(AmplitudeError::PartialFractionDisagrees),",
            "            Some(value) if value == *claimed && value != *claimed => {\n"
            "                Err(AmplitudeError::PartialFractionDisagrees)\n            }",
        ),
        (
            # The residue recomputation itself, in the number field. Anchored on
            # the ALGEBRAIC branch, which the cross-check cannot reach.
            "the residue recomputation must reproduce an algebraic amplitude",
            "                if value.coeffs() != coefficients.as_slice() {\n"
            "                    return Err(AmplitudeError::AmplitudeMismatch);\n                }",
            "                if false {\n"
            "                    return Err(AmplitudeError::AmplitudeMismatch);\n                }",
        ),
        (
            # A tail bound at or below the radius says nothing at all.
            "the tail bound must be above the radius",
            "                if bound <= bracket_upper {\n"
            "                    return Err(AmplitudeError::TailBoundNotAboveRadius);\n                }",
            "                if false {\n"
            "                    return Err(AmplitudeError::TailBoundNotAboveRadius);\n                }",
        ),
        (
            # ...and the gap it claims must actually be empty.
            "the claimed tail gap must hold no further singularity",
            "        if found != 0 {\n"
            "            return Err(AmplitudeError::TailBoundNotCertified { found });\n        }",
            "        if false {\n"
            "            return Err(AmplitudeError::TailBoundNotCertified { found });\n        }",
        ),
        (
            # A window of the wrong length is not the window this module states.
            "the window must have the stated length",
            "        if self.samples.len() != WINDOW_LEN {\n"
            "            return Err(AmplitudeError::MalformedWindow);\n        }",
            "        if false {\n"
            "            return Err(AmplitudeError::MalformedWindow);\n        }",
        ),
        (
            # Samples below the floor are pre-asymptotic and say nothing.
            "the window must start at or above the floor",
            "        if base < MIN_WINDOW_BASE {\n"
            "            return Err(AmplitudeError::MalformedWindow);\n        }",
            "        if false {\n            return Err(AmplitudeError::MalformedWindow);\n        }",
        ),
        (
            # A window with a gap is a hand-picked sample, not a window.
            "the window's indices must be consecutive",
            "            if sample.index != base + offset {\n"
            "                return Err(AmplitudeError::MalformedWindow);\n            }",
            "            if false {\n                return Err(AmplitudeError::MalformedWindow);\n            }",
        ),
        (
            # Each carried coefficient must be the expansion's own.
            "each window coefficient must be the reused expansion's",
            "            if *coefficient != sample.coefficient {\n"
            "                return Err(AmplitudeError::CoefficientMismatch { index: offset });\n            }",
            "            if false {\n"
            "                return Err(AmplitudeError::CoefficientMismatch { index: offset });\n            }",
        ),
        (
            # ...and each carried error bound must be the recomputed one.
            "each window error bound must be the recomputed one",
            "            if bound != sample.error_bound {\n"
            "                return Err(AmplitudeError::ErrorBoundMismatch { index: offset });\n            }",
            "            if false {\n"
            "                return Err(AmplitudeError::ErrorBoundMismatch { index: offset });\n            }",
        ),
        (
            # ...and be inside the stated tolerance.
            "each window error bound must meet the stated tolerance",
            "            if bound > self.tolerance {\n"
            "                return Err(AmplitudeError::ToleranceExceeded { index: offset });\n            }",
            "            if false {\n"
            "                return Err(AmplitudeError::ToleranceExceeded { index: offset });\n            }",
        ),
        (
            # ...and the window must show convergence, not divergence.
            "the window's error must not grow",
            "        if last.error_bound > first.error_bound {\n"
            "            return Err(AmplitudeError::ErrorDoesNotShrink);\n        }",
            "        if false {\n            return Err(AmplitudeError::ErrorDoesNotShrink);\n        }",
        ),
    ],
)

# `arith-enclosure-rounding-iterate` -- M3 of the family above, on its own,
# against the ONE test written to catch it.  See that family's note for why it
# cannot share a filter: unmutated the seven tests take 7.2 s, and this single
# mutation inside them was still running at 47 CPU-minutes.
#
# The test it must kill is worth reading, because the OBVIOUS assertion does
# not work.  Removing the per-iterate rounding leaves the bracket correct --
# AM-GM only needs `x >= sqrt p`, which an exact iterate satisfies -- so no
# soundness property can see it.  Nor can a denominator BOUND: the slice-2 lane
# measured that unrounded Newton from `x0 = 2` passes the order-32 grid step in
# six iterations with a denominator of 77 bits, comfortably under the 161-bit
# bound, and a bound-only assertion SURVIVED this mutation.  What kills it is
# grid MEMBERSHIP -- that `hi * 2^bits` is an integer -- because 470832 is not
# a power of two.
# --------------------------------------------------------------------------

SUITES["arith-enclosure-rounding-iterate"] = (
    "crates/axeyum-cas/src/enclosure.rs",
    Cargo(
        (
            "-p",
            "axeyum-cas",
            "--lib",
            "enclosure::tests::sqrt_point_bounds_its_endpoint_denominators_by_the_grid",
        ),
        "arith-enclosure-rounding-iterate",
    ),
    [
        (
            "each Newton iterate is rounded back onto the grid",
            "        let next = crate::enclosure_special::dyadic_ceil(&((&x + &lower) / &two), bits);",
            "        let next = (&x + &lower) / &two;",
        ),
    ],
)

# ---------------------------------------------------------------------------
# ADR-1710 lane `arith-finish`: the three families this lane added.
#
# Kept as one appended block, separate from everything above, because a
# sibling lane was registering slice 2's mutants in this same file at the same
# time and two lanes appending to one Python file is the conflict shape
# `lane-merge-additive.py` exists for.
# ---------------------------------------------------------------------------

SUITES["arith-normalization-receipt"] = (
    "crates/axeyum-arith/src/rational.rs",
    Cargo(("-p", "axeyum-arith", "--lib", "rational::"), "arith-normalization-receipt"),
    [
        (
            "there was a rational to reduce (the pre-reduction denominator is nonzero)",
            "        if self.denominator_before.sign() == Sign::NoSign {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            # The sign half of the policy: -3/-4 reducing to 3/-4 satisfies
            # every other guard and denotes the same number, but is not the
            # normal form this crate promises.
            "the reduced denominator is strictly positive",
            "        if self.denominator_after.sign() != Sign::Plus {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            "the two multiplications re-derive the pre-reduction pair",
            "        if !(positive || negative) {\n            return false;\n        }",
            "        let _ = (positive, negative);\n        if false {\n            return false;\n        }",
        ),
        (
            # The product guard passes for ANY common divisor, so this is the
            # guard that pins the value rather than merely a divisor of it.
            "the reduced pair is coprime, so the whole gcd was divided out",
            "        if binary_gcd(\n            self.numerator_after.magnitude(),\n            self.denominator_after.magnitude(),\n        ) != BigUint::from(1u8)\n        {\n            return false;\n        }",
            "        if false\n        {\n            return false;\n        }",
        ),
        (
            # The receipt is read by a benchmark; a bit count nobody checks is
            # a measurement nobody can trust.
            "the recorded bit counts are the recorded numerators' bit counts",
            "        self.numerator_bits_before == self.numerator_before.magnitude().bits()\n            && self.numerator_bits_after == self.numerator_after.magnitude().bits()",
            "        true",
        ),
    ],
)


SUITES["arith-hensel-lift"] = (
    "crates/axeyum-arith/src/hensel.rs",
    Cargo(("-p", "axeyum-arith", "--lib", "hensel::"), "arith-hensel-lift"),
    [
        (
            "the prime is at least two and the precision at least one",
            "        if self.prime < BigUint::from(2u8) || self.precision == 0 {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            # A chain padded with a duplicate of its own last rung is made
            # entirely of true roots, so only the length guard rejects it.
            "the chain has exactly one rung per doubling step",
            "        if self.chain.len() != steps.len() {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            # Hensel's uniqueness is a theorem about this hypothesis; without
            # it the certificate claims much less than it looks like it does.
            "the seed is a SIMPLE root: f'(a_1) is invertible mod p",
            "        if invert_mod(&slope, &self.prime).is_none() {\n            return false;\n        }",
            "        if false {\n            return false;\n        }",
        ),
        (
            "every rung is a root at its own precision",
            "            if value.bits() != 0 {\n                return false;\n            }",
            "            let _ = &value;\n            if false {\n                return false;\n            }",
        ),
        (
            # Without this, a sequence that jumps between two DIFFERENT roots
            # of the same polynomial passes: every rung is a genuine root.
            "each rung lifts the previous one rather than being an unrelated root",
            "            if let Some((previous_rung, previous_modulus)) = &previous\n                && rung % previous_modulus != previous_rung % previous_modulus\n            {\n                return false;\n            }",
            "            if false\n            {\n                return false;\n            }",
        ),
        (
            "the final rung is the claimed root, reduced",
            "        self.chain.last() == Some(&self.root) && self.root < final_modulus",
            "        let _ = &final_modulus;\n        true",
        ),
    ],
)


SUITES["arith-boundary-gate"] = (
    "scripts/check-arith-boundary.sh",
    Unittest("scripts.tests.test_check_arith_boundary"),
    [
        (
            "a Rust source outside axeyum-arith naming the upstream crate is a violation",
            '  code_hits+=("$path")',
            "  :",
        ),
        (
            "a manifest outside axeyum-arith declaring one of the four crates is a violation",
            '    manifest_hits+=("$path")',
            "    :",
        ),
        (
            # A stale exception is a hole nobody can see, so the gate has to
            # fail in the other direction too.
            "a stale allowlist entry fails the gate",
            "if [[ $stale -gt 0 ]]; then\n  status=1\nfi",
            "if false; then\n  status=1\nfi",
        ),
        (
            "an unallowed violation actually sets the exit status",
            "if [[ $violations -gt 0 ]]; then",
            "if false && [[ $violations -gt 0 ]]; then",
        ),
    ],
)

# `arith-ky-differential` -- the K[y] layer's differential corpus against
# `axeyum_arith::QPoly` (ADR-1710 slice 4, `crates/axeyum-cas/src/qe_fibre.rs`).
#
# Slice 4 declined to migrate this layer -- `K = Q[x]/(m)` with `m` deliberately
# reducible is a ring with zero divisors, not a field -- and found that it had
# NO differential oracle of any kind.  The corpus it added compares K[y] against
# `QPoly` under a DEGREE-1 modulus, the one case where `K` really is Q.
#
# This family exists because that corpus is a new checker, and a checker nobody
# can make fail is decoration.  Each mutation below is a defect the corpus is
# claimed to catch, in a routine the end-to-end fibre tests exercise only
# transitively -- and those tests cannot catch any of them, because their oracle
# (`FibreCertificate::verify`) is the same K[y] code.
#
# A FOURTH mutation was tried and withdrawn, and it is worth recording rather
# than quietly dropping.  Halving `kdivrem`'s quotient shift
# (`r_degree - b_degree`) does not produce a wrong quotient -- it produces a
# HANG.  That loop's termination argument is that the leading term cancels
# EXACTLY at `deg r` on every pass; with the wrong shift the subtraction lands
# elsewhere, `remainder[r_degree]` never changes, and the degree never drops.
# A mutation that runs forever is neither `killed` nor `SURVIVED`, so it is not
# a result and does not belong in a coverage claim.  (It is separately a fact
# about `kdivrem` worth knowing: its termination rests on exact cancellation,
# not on a step counter.)
# --------------------------------------------------------------------------

SUITES["arith-ky-differential"] = (
    "crates/axeyum-cas/src/qe_fibre.rs",
    Cargo(
        ("-p", "axeyum-cas", "--lib", "qe::fibre::tests::the_ky_"),
        "arith-ky-differential",
    ),
    [
        (
            # The formal derivative's factor is the exponent.  Off by one and
            # every coefficient is wrong while the DEGREE is unchanged, so
            # nothing structural notices.
            "the K[y] derivative scales by the exponent",
            "            .map(|(k, c)| scale_element(c, &BigRational::from_integer(BigInt::from(k))))",
            "            .map(|(k, c)| scale_element(c, &BigRational::from_integer(BigInt::from(k + 1))))",
        ),
        (
            # `kgcd` is specified monic, and `ksquarefree` and `KSturm` both
            # rely on it.  A non-monic gcd still divides both inputs, so a
            # divisibility check would not see this.
            "the K[y] gcd is normalized monic",
            "        self.kmonic(&left)" "\n" "    }",
            "        Ok(left)" "\n" "    }",
        ),
        (
            # Horner needs the point.  Dropping the scale makes `keval` return
            # the SUM of the coefficients whatever `q` is -- and `KSturm`'s
            # sign counting is `keval` at each endpoint, so the chain then
            # counts the same thing at both ends.
            "the K[y] evaluation multiplies by the point at each Horner step",
            "            acc = add_elements(&scale_element(&acc, q), coeff);",
            "            acc = add_elements(&acc, coeff);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `wide-int-narrowing` -- ADR-1702 slice 2's one hazard, made falsifiable.
#
# `WideInt::to_i128` returns `i128` and PANICS on a value that does not fit,
# rather than truncating or saturating.  That is a soundness contract, not a
# style choice: an out-of-range bound silently narrowed to a different number is
# how a wrong `sat`/`unsat` gets produced.  A contract nobody can break is
# untested, so each mutation below is a plausible "simplification" a future
# reader might make, and each must kill a test.
# --------------------------------------------------------------------------

SUITES["wide-int-narrowing"] = (
    "crates/axeyum-ir/src/int_wide.rs",
    Cargo(("-p", "axeyum-ir", "--lib", "int_wide"), "wide-int-narrowing"),
    [
        (
            "to_i128 truncates to the low 128 bits instead of panicking",
            """        match self.0.to_i128() {
            Some(value) => value,
            None => panic!(
                "to_i128 on a {}-bit integer literal (`{}`); use checked_i128 or big",
                self.bits(),
                self.0
            ),
        }""",
            """        match self.0.to_i128() {
            Some(value) => value,
            None => {
                let bytes = self.0.to_signed_bytes_le();
                let mut low = [0u8; 16];
                for (slot, byte) in low.iter_mut().zip(bytes.iter()) {
                    *slot = *byte;
                }
                i128::from_le_bytes(low)
            }
        }""",
        ),
        (
            "to_i128 saturates instead of panicking",
            """        match self.0.to_i128() {
            Some(value) => value,
            None => panic!(
                "to_i128 on a {}-bit integer literal (`{}`); use checked_i128 or big",
                self.bits(),
                self.0
            ),
        }""",
            """        match self.0.to_i128() {
            Some(value) => value,
            None if self.0.is_negative() => i128::MIN,
            None => i128::MAX,
        }""",
        ),
    ],
)


# --------------------------------------------------------------------------
# `wide-int-eval` -- the exact-arithmetic half of the same slice.  These
# mutations leave the panic alone and make the WIDE path compute a slightly
# wrong number, which is what the differential fuzz against the independent
# `BigInt` reference exists to catch.
# --------------------------------------------------------------------------

SUITES["wide-int-eval"] = (
    "crates/axeyum-ir/src/eval.rs",
    Cargo(("-p", "axeyum-ir", "--test", "wide_int_eval_fuzz"), "wide-int-eval"),
    [
        (
            "wide `mod` returns the quotient instead of the remainder",
            "                Value::from_wide_int(x.rem_euclid(&y))",
            "                Value::from_wide_int(x.div_euclid(&y))",
        ),
        (
            "wide `div` by zero returns the dividend instead of the SMT-LIB 0",
            """            if y.is_zero() {
                Value::Int(0)
            } else {
                Value::from_wide_int(x.div_euclid(&y))
            }""",
            """            if y.is_zero() {
                Value::from_wide_int(x)
            } else {
                Value::from_wide_int(x.div_euclid(&y))
            }""",
        ),
        (
            "the wide path stops demoting an addition that fits i128 again",
            "        Op::IntAdd => Value::from_wide_int(int(&vals[0]).add(&int(&vals[1]))),",
            "        Op::IntAdd => Value::WideInt(int(&vals[0]).add(&int(&vals[1]))),",
        ),
    ],
)


# --------------------------------------------------------------------------
# `admission-limit-attribution` — the coverage ratchet on silent declines.
#
# Twelve admission-class bounds cross with no branch a caller can observe.
# Eleven recorded nothing at all, so a run that lost a decision to one could
# not say so — which is why the loss ranking in
# docs/research/12-performance/admission-limit-basis-2026-09-08.md has a row
# reading `unknown`, not a number.
#
# Two guards, and they fail on disjoint things: one requires a `note_crossed`
# call site for every silent bound, the other stops the exemption list excusing
# a bound this crate can plainly reach. The second exists because a coverage
# check satisfiable by editing its own exemption list is not a check, and that
# is a failure a mutation of the FIRST guard's subject cannot expose.
# --------------------------------------------------------------------------

SUITES["admission-limit-attribution"] = (
    "crates/axeyum-solver/src/config_registry.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "config_registry::"),
        "admission-limit-attribution",
    ),
    [
        (
            # The dl_online gate, chosen because it has no behavioural test of
            # its own (MAX_DL_ATOMS is 1 << 20; no unit test can drive it), so
            # the derived coverage guard is the ONLY thing standing behind it.
            "a silent decline records no crossing",
            """            crate::config_registry::note_crossed(
                "crates/axeyum-solver/src/dl_online.rs::MAX_DL_ATOMS",
                self.raw.len() as u64,
                MAX_DL_ATOMS as u64,
            );
""",
            "",
            "crates/axeyum-solver/src/dl_online.rs",
        ),
        (
            # The tempting failure mode, exactly: an entry's `rests_on` goes red
            # and the cheap way out is to drop the date rather than re-derive or
            # re-base. This is that edit, on the entry that actually went red on
            # 2026-09-08.
            "a dated entry is downgraded to undated instead of re-derived",
            '        justification: dated(\n            "ADR-1752",\n            "2026-09-07",\n            None,\n            // NOT the constant\'s own name, and not `MAX_ONLINE_LRA_ATOMS`. Both\n            // were, and `79a7c5297` tripped this entry STALE on a single added\n            // line: a rustdoc reference to `DEFAULT_ONLINE_LRA_BUDGET_BYTES`\n            // inside a doc comment. `git log -G` cannot tell that from a code\n            // change, and it should not try. These two name the MECHANISMS\n            // ADR-1752\'s decision is about — the derivation of the coefficient\n            // ceilings out of the budget, and the route that takes it — so a\n            // change to either is a change to what was measured.\n            &[\n                sym("crates/axeyum-solver/src/lra_online.rs", "for_budget"),\n                sym(\n                    "crates/axeyum-solver/src/lra_theory.rs",\n                    "check_qf_lra_online_cdclt",\n                ),\n            ],\n            &[adr("ADR-1752")],\n        ),\n',
            '        justification: undated("ADR-1752"),\n',
        ),
        (
            # The undated share is this module's honest headline, and a headline
            # only a checker prints is one most readers never see.
            "the trace line stops reporting what is unmeasured",
            '"; config digest={:016x} entries={} dated={} undated={}"',
            '"; config digest={:016x} entries={} dated={} seen={}"',
        ),
        (
            # ADDS a line rather than replacing one, so the first guard is
            # untouched: `MAX_DL_ATOMS` stays wired and stays covered. Only the
            # discipline on the exemption list is broken.
            "the exemption list excuses a bound in this very crate",
            """pub static SILENT_UNINSTRUMENTED: &[(&str, &str)] = &[(""",
            """pub static SILENT_UNINSTRUMENTED: &[(&str, &str)] = &[
    (
        "crates/axeyum-solver/src/dl_online.rs::MAX_DL_ATOMS",
        "excused for no reason at all",
    ),
    (""",
        ),
    ],
)


# --------------------------------------------------------------------------
# `admission-crossing-numbers` — what the textual coverage guard cannot see.
#
# `every_silent_admission_bound_is_instrumented` reads source text, so a call
# site that fires on the WRONG condition, or reports the wrong numbers, passes
# it. Both mutations below leave the call site exactly where it is; both are
# caught only by driving the real decision function.
#
# The second is the one that matters: `add_entailed_bound_lemmas` returns
# `(0, 0)` both when a bound declined the work and when there was no work to
# do. A recorder that cannot tell those apart reports "was consulted" while the
# trace line claims "decided the route" — the exact laundering this registry
# exists to prevent.
# --------------------------------------------------------------------------

SUITES["admission-crossing-numbers"] = (
    "crates/axeyum-solver/src/nia_linearize.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nia_linearize::"),
        "admission-crossing-numbers",
    ),
    [
        (
            "the crossing is recorded with a placeholder observed value",
            "        u64::try_from(c.unsigned_abs()).unwrap_or(u64::MAX),",
            "        0,",
        ),
        (
            "an empty product set is recorded as a crossing",
            "    if triples.len() > MAX_MCCORMICK_PRODUCTS {",
            "    if triples.is_empty() || triples.len() > MAX_MCCORMICK_PRODUCTS {",
        ),
        (
            # The boundary value itself. This is the mutation the negatives
            # were written for, and the first draft of them SURVIVED it: they
            # were read inside the guard that had already recorded the key, and
            # `note_crossed` keeps only the first crossing per key, so a
            # wrongly recorded second call could not grow the set. Each
            # negative now runs under its own guard and asserts EMPTY.
            "an endpoint exactly on the bound is dropped and recorded",
            "    if c.abs() <= MCCORMICK_MAX_ABS_BOUND {",
            "    if c.abs() < MCCORMICK_MAX_ABS_BOUND {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nra-fbbt-checker` — the Farkas check that stands between an untrusted
# interval propagation and a NEW `unsat` producer.
#
# `nra_fbbt::derive_bounds` proposes constant bounds on a nonlinear component's
# variables; `nra_fbbt::verify` is the only thing that lets one through, and a
# bound tighter than the linear atoms entail is a WRONG UNSAT. So every guard in
# `verify` is soundness-critical, and each one below has its own killer test —
# the point being that deleting any single guard must leave a test red, not that
# some test somewhere goes red.
#
# The rejection REASON is asserted in each test, not just `is_err()`. Without
# that, several guards share one killer: a certificate that violates two guards
# is rejected by whichever runs first, and deleting the second changes nothing
# observable. Asserting the reason makes the guards separable.
# --------------------------------------------------------------------------

SUITES["nra-fbbt-checker"] = (
    "crates/axeyum-solver/src/nra_fbbt.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nra_fbbt"),
        "nra-fbbt-checker",
    ),
    [
        (
            # THE guard. Without it a bound tighter than the facts entail is
            # accepted, and the component it bounds is refuted on a claim
            # nothing supports.
            "a bound tighter than the facts entail is refused",
            "    if residual < Rational::zero() {",
            "    if false {",
        ),
        (
            "a nonpositive Farkas multiplier is refused",
            "        if lambda <= Rational::zero() {",
            "        if false {",
        ),
        (
            "an uncancelled variable is refused",
            "        if a != b {",
            "        if false {",
        ),
        (
            "an unjustified strict bound is refused",
            "    if claim.strict && !combo_strict && residual <= Rational::zero() {",
            "    if false {",
        ),
        (
            "an empty certificate is refused",
            "    if cert.is_empty() {",
            "    if false {",
        ),
        (
            "a citation outside the pool is refused",
            "        if idx >= pool.len() {",
            "        if idx >= usize::MAX {",
        ),
        (
            "a fact cited twice is refused",
            "        if !seen.insert(idx) {",
            "        if !seen.insert(idx) && false {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nra-fbbt-route` — the same route end to end.
#
# The route's negative tests are all over SATISFIABLE queries whose
# satisfiability rests on a derived bound being no tighter than the linear atoms
# entail. Two mutations below, and they say different things:
#
# - reversing the derived bound's SENSE is caught by `verify` (every bound is
#   dropped, `rejected` goes nonzero and the debug assertion in the glue fires),
#   so what dies is the POSITIVE control — the checker did its job and no wrong
#   verdict appeared;
# - the combination of a too-tight derivation with GUARD 3 deleted is what a
#   checker without its residual test would do, and it kills the ADVERSARIAL
#   test with a wrong `unsat` on a satisfiable query. That is the mutation that
#   proves the adversarial test is not vacuous. It is a two-anchor edit, which
#   this harness's single-anchor mutations cannot express; it is recorded with
#   its measured result in
#   `docs/research/12-performance/nra-fbbt-derived-bounds-2026-09-09.md`.
# --------------------------------------------------------------------------

SUITES["nra-fbbt-route"] = (
    "crates/axeyum-solver/src/nra_fbbt.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "nra_fbbt_route"),
        "nra-fbbt-route",
    ),
    [
        (
            # The derivation, weakened: every bound proposed on the wrong side
            # of the isolated variable. `verify` refuses them all, so the route
            # produces no refutation and the positive control dies -- which is
            # the checker working, not failing.
            "the propagation's bound sense is load-bearing",
            "    let (side, value) = if a_k > Rational::zero() {",
            "    let (side, value) = if a_k < Rational::zero() {",
        ),
        (
            # The component-size policy is what puts this route on the cheap
            # deciders at all. Zeroing it turns the route off for every shape.
            "the nonlinear component reaches the cheap deciders",
            "        max_component_vars: 2,",
            "        max_component_vars: 0,",
        ),
    ],
)



SUITES["nra-point-lemma-abstraction"] = (
    "crates/axeyum-solver/src/nra.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "nra_point_lemma_abstraction",
        ),
        "nra-point-lemma-abstraction",
    ),
    [
        (
            # THE 2026-09-12 DEFECT. Without the rewrite, a refinement point
            # lemma built from an operand that CONTAINS a product carries that
            # product into the linear relaxation, which cannot linearize it and
            # answers `Unsupported` -- propagated out of the dispatcher as an
            # Err. It was the largest single cause in the QF_NRA census
            # (20 of 77), and this one rewrite is the whole fix.
            "a point lemma refines over the ABSTRACTED operands",
            "            let pa = replace_subterms(arena, pa, abstraction, &mut memo)\n"
            "                .map_err(|e| SolverError::Backend(e.to_string()))?;\n"
            "            let pb = replace_subterms(arena, pb, abstraction, &mut memo)\n"
            "                .map_err(|e| SolverError::Backend(e.to_string()))?;",
            "            let _ = (abstraction, &mut memo);",
        ),
    ],
)


SUITES["preprocessed-timeout-reason"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "preprocessed_timeout_carries_the_reason",
        ),
        "preprocessed-timeout-reason",
    ),
    [
        (
            # Drops the carrier phrase, restoring the pre-2026-09-12 situation
            # where the relabel says only that the clock ran out. That fixed
            # sentence was the top named `Timeout` detail in three separate
            # censuses (QF_NIA 41/110, all-divisions 30/260, QF_NRA 18/77).
            "the relabel carries the reduced solve's own reason",
            "solve's own reason was [{:?}] {}\",",
            "solve reason redacted [{:?}] {}\",",
        ),
    ],
)


SUITES["dt-capability-1935"] = (
    "crates/axeyum-solver/src/datatype_native.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "dt_capability_1935",
        ),
        "dt-capability-1935",
    ),
    [
        (
            # ADR-1920's soundness condition, restated by ADR-1935 as
            # exactness. Without it the congruence antecedent may be weaker
            # than real equality, which makes the congruence constraint
            # STRONGER than the true axiom.
            #
            # The bare one-line anchor was unique until ADR-1946 (`47f3d61d8`)
            # added a SECOND exactness check -- on the RESULT datatype, at the
            # same indentation -- after which it matched twice and the harness
            # reported `AMBIGUOUS ANCHOR`, which is not a result. The preceding
            # `let Sort::Datatype(dt) = arena.sort_of(arg)` lines pin the
            # ARGUMENT-side check, which is the one this mutation was written to
            # break; the RESULT-side one is mutated by `dt-valued-result-1946`.
            # `dt-constructor-arg-1942` pins this same source line with the same
            # anchor under a different test binary -- one guard, two independent
            # measurements, which is deliberate and not duplication to collapse.
            "congruence needs an EXACT expansion of its datatype argument",
            '                let Sort::Datatype(dt) = arena.sort_of(arg) else {\n'
            '                    unreachable!("datatype-sorted");\n'
            "                };\n"
            "                if !datatype_expansion_is_exact(arena, dt) {",
            '                let Sort::Datatype(dt) = arena.sort_of(arg) else {\n'
            '                    unreachable!("datatype-sorted");\n'
            "                };\n"
            "                if false {",
        ),
        (
            # An array whose element sort mentions a datatype would carry
            # datatype content into the residual on an expansion variable --
            # ADR-1920's divert-vs-content non-termination cycle.
            "an array field whose element sort mentions a datatype gets no variable",
            "        Sort::Array { .. } => !crate::datatype_elim::sort_mentions_datatype(arena, sort),",
            "        Sort::Array { .. } => true,",
        ),
        # REMOVED, not re-anchored: "a datatype-valued UF result is refused
        # rather than Ackermannized". ADR-1935 refused that rung by name and this
        # mutation pinned the refusal. ADR-1946 (`47f3d61d8`) ADMITTED it -- that
        # was the whole point of the ADR -- replacing the blanket
        # `if sort_mentions_datatype(result) { refuse }` with a `match` that takes
        # `Sort::Datatype(dt)` subject to exactness. The guard this mutation was
        # written to break no longer exists, so there is nothing here to anchor
        # to and inventing one would make this suite green over a distinction the
        # code stopped making. Its two successors are both controlled, in
        # `dt-valued-result-1946`: the admission itself by "a datatype-VALUED
        # result makes an application a site", and the surviving half of the old
        # refusal -- an array over a datatype -- by "an array-over-a-datatype
        # result is refused rather than fallen through". Coverage moved suites; it
        # was not lost. ADR-1935's own mutation table is stale on this row.
        (
            # Ackermann over a datatype argument that is none of the admitted
            # shapes has nothing to build an argument equality from. ADR-1942
            # widened this arm to admit constructors and ADR-1946 (`47f3d61d8`)
            # widened it again to admit another COLLECTED application, so the
            # anchor carries all three conjuncts; the arm being pinned is the
            # same one, and `if false {` still deletes the shape refusal whole.
            # The third conjunct has its own mutation in `dt-valued-result-1946`
            # ("a datatype argument is admitted only when this pass will replace
            # it"), which removes just that conjunct rather than the whole arm.
            "an Ackermannized datatype argument must be a variable, a constructor, "
            "or another collected application",
            "                if !matches!(arena.node(arg), TermNode::Symbol(_))\n"
            "                    && construct_of(arena, arg).is_none()\n"
            "                    && !collected.contains(&arg)\n"
            "                {",
            "                if false {",
        ),
        (
            # The capability half: without the uninterpreted-sort admission the
            # SPARK/Ada records (`integer`, `us_private`, …) go back to being
            # refused at `register_datatype`.
            "an uninterpreted-sorted datatype field gets an expansion variable",
            "        Sort::Bool | Sort::BitVec(_) | Sort::Int | Sort::Real | Sort::Uninterpreted(_) => true,",
            "        Sort::Bool | Sort::BitVec(_) | Sort::Int | Sort::Real => true,",
        ),
        (
            # The congruence clause itself. Without it the pre-pass still
            # replaces applications by witnesses but constrains nothing, so
            # every congruence-unsat degrades to `sat`.
            "the congruence clause is actually emitted",
            "                congruence.push(clause);",
            "                let _ = clause;",
        ),
    ],
)


# --------------------------------------------------------------------------
# `dt-constructor-arg-1942` — the congruence antecedent built from the datatype
# axioms (ADR-1942).  Each mutation below deletes exactly one conjunct-producing
# step of `congruence_arg_eq` / `construct_eq_term` and must turn a SATISFIABLE
# query into a wrong `unsat`, which is the only failure this code can have.
#
# What is NOT listed, and why: `reject_datatype_constructor_argument` is
# unreachable under the exactness precondition (an exact datatype has no
# datatype-typed field, so a constructor's arguments are never datatype-sorted),
# so no mutation of it can be killed and listing it would make this control
# report a survivor forever.  It is a fence against a future widening of
# `field_sort_expands`, and the ADR says so rather than this file implying it is
# tested.
# --------------------------------------------------------------------------

SUITES["dt-constructor-arg-1942"] = (
    "crates/axeyum-solver/src/datatype_native.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "dt_constructor_arg_1942",
        ),
        "dt-constructor-arg-1942",
    ),
    [
        (
            # DISTINCTNESS. Without it `c(…) = d(…)` falls through to the
            # same-constructor arm, whose field loop compares nothing for a
            # field-free enum, so the antecedent becomes `true` and `p` is
            # forced to agree on `red` and `green`.
            "two different constructors are never equal",
            "        (Some(ca), Some(cb)) if ca != cb => Ok(None),",
            "        (Some(ca), Some(cb)) if false && ca != cb => Ok(None),",
        ),
        (
            # The other half of distinctness: recognising the provably-false
            # conjunct and dropping the whole clause. Emitting it anyway with
            # the conjunct silently missing leaves a `true` antecedent.
            "a provably-false conjunct drops the whole congruence clause",
            "                        vacuous = true;",
            "                        vacuous = false;",
        ),
        (
            # INJECTIVITY. With no field comparison, `c(x) = c(y)` is `true` and
            # `p(mk(1,0))` and `p(mk(2,0))` are merged.
            "same-constructor equality compares the constructor arguments",
            "            for (&x, &y) in xs.iter().zip(&ys) {",
            "            for (&x, &y) in xs.iter().zip(&ys).take(0) {",
        ),
        (
            # The MIXED case's tester. Without it `c(x) = o` no longer requires
            # `o` to have been built by `c`, so a field variable of an INACTIVE
            # constructor can satisfy the antecedent.
            "the mixed case requires the variable's tag to match",
            "    let mut conj = arena\n"
            "        .dt_test(ctor, other)\n"
            "        .map_err(|e| SolverError::Backend(e.to_string()))?;\n"
            "    for (index, &field) in fields.iter().enumerate() {",
            "    let mut conj = arena.bool_const(true);\n"
            "    for (index, &field) in fields.iter().enumerate() {",
        ),
        (
            # The MIXED case's field comparison, truncated after the first
            # field: enough to make the antecedent implied by what is asserted
            # while a later field is still free.
            "the mixed case compares EVERY field, not the first",
            "    for (index, &field) in fields.iter().enumerate() {",
            "    for (index, &field) in fields.iter().take(1).enumerate() {",
        ),
        (
            # ADR-1920's soundness condition. On the CONSTRUCTOR path it is
            # load-bearing where ADR-1935 measured it as a survivor on the
            # variable path: the mixed case's `sel` into a datatype-typed field
            # becomes an unconstrained child, and a nested child equality is a
            # free Boolean, so the antecedent can hold of two values that differ
            # at depth two.
            #
            # THE ANCHOR GREW ON 2026-09-12 AND THE MUTATION DID NOT. It was
            # `"                if !datatype_expansion_is_exact(arena, dt) {"`,
            # which ADR-1946 made AMBIGUOUS by adding a second exactness check —
            # on the RESULT datatype — with the same indentation. The harness
            # would have reported `AMBIGUOUS ANCHOR`, which is not a result, so
            # the preceding `let Sort::Datatype(dt) = arena.sort_of(arg)` lines
            # are included to pin the ARGUMENT-side check. The result-side one is
            # mutated by the `dt-valued-result-1946` suite below.
            "congruence needs an EXACT expansion, on the constructor path too",
            '                let Sort::Datatype(dt) = arena.sort_of(arg) else {\n'
            '                    unreachable!("datatype-sorted");\n'
            "                };\n"
            "                if !datatype_expansion_is_exact(arena, dt) {",
            '                let Sort::Datatype(dt) = arena.sort_of(arg) else {\n'
            '                    unreachable!("datatype-sorted");\n'
            "                };\n"
            "                if false {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `dt-valued-result-1946` — the datatype-VALUED uninterpreted-function result,
# and the `Op::Apply` datatype argument it makes admissible (ADR-1946).
#
# Each mutation removes exactly one decision of `collect_ackermann_groups` (or
# the replay ordering that the nesting it introduces depends on) and must kill a
# test.  What each one is expected to kill is in its own comment, and ADR-1946
# records what they ACTUALLY killed, which is not the same list.
# --------------------------------------------------------------------------

SUITES["dt-valued-result-1946"] = (
    "crates/axeyum-solver/src/datatype_native.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "dt_valued_result_1946",
        ),
        "dt-valued-result-1946",
    ),
    [
        (
            # THE CAPABILITY ITSELF. Without the result half of the collection
            # rule, `g(a)` is never a site, so it survives as an `Op::Apply` that
            # the shape check refuses and the scan would refuse after it. Every
            # positive control goes back to being refused.
            "a datatype-VALUED result makes an application a site",
            "                || matches!(result, Sort::Datatype(_))",
            "                || (false && matches!(result, Sort::Datatype(_)))",
        ),
        (
            # The RESULT-side exactness precondition. ADR-1946 records that this
            # kills only its refusal-message test and NOT the soundness test it
            # is named for — the third time an exactness precondition in this
            # family has measured as not-today's-soundness-boundary. The reason
            # is structural (an `unsat` only ever comes from the relaxation arm)
            # and is written down in the ADR rather than left as a surprise.
            "the RESULT datatype's expansion must be exact",
            "            Sort::Datatype(dt) => {\n"
            "                if !datatype_expansion_is_exact(arena, dt) {",
            "            Sort::Datatype(dt) => {\n"
            "                if false && !datatype_expansion_is_exact(arena, dt) {",
        ),
        (
            # An array over a datatype as the RESULT sort. The witness would be
            # array-sorted and the tag/field expansion cannot reach into its
            # elements. Reachable and therefore mutated; 0 of the 600 measured
            # files have the shape, which is a separate fact the ADR states
            # separately rather than quoting this kill as corpus coverage.
            "an array-over-a-datatype result is refused rather than fallen through",
            "            s if crate::datatype_elim::sort_mentions_datatype(arena, s) => {",
            "            s if false && crate::datatype_elim::sort_mentions_datatype(arena, s) => {",
        ),
        (
            # An `Op::Apply` datatype argument is admitted because it IS
            # replaced, not because of its operator. Drop the membership test and
            # every shape is admitted -- a datatype-sorted `select`, an `ite` --
            # and the census-readable refusal that names the three admitted
            # shapes stops firing.
            "a datatype argument is admitted only when this pass will replace it",
            "                    && !collected.contains(&arg)",
            "                    && false",
        ),
        (
            # The replay ordering. Sorting by `FuncId` reproduces the push order
            # exactly (the sort is stable and `groups` is keyed by `FuncId`), so
            # this is the pre-ADR-1946 behaviour rather than an arbitrary
            # scramble: a nested site is rebuilt AFTER the site that reads it,
            # `p` is defined at the key `g`'s constant default gives, and the
            # `sat` candidate fails its replay. Costs a `sat`, never soundness.
            "the nested site is rebuilt before the site that reads it",
            "    ack_sites.sort_by_key(|s| s.site);",
            "    ack_sites.sort_by_key(|s| s.func);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `int-blast-additive-no-overflow` — the ADDITIVE no-overflow side-constraint
# (ADR-1937).  It ships OFF, so nothing in the shipped binary exercises it; the
# only thing standing between "this encoding is right" and "nobody checked" is
# the width-4 enumeration test.  Each mutation below removes exactly one part
# of the encoding and must kill exactly one test.
# --------------------------------------------------------------------------

SUITES["int-blast-additive-no-overflow"] = (
    "crates/axeyum-rewrite/src/int_blast.rs",
    Cargo(
        ("-p", "axeyum-rewrite", "--lib", "int_blast"),
        "int-blast-additive-no-overflow",
    ),
    [
        (
            # The constraint compares the widened result against ITSELF, so it
            # is a tautology that excludes nothing while still being COUNTED.
            # This is the mutation the count tests structurally cannot catch,
            # and it is why the width-4 enumeration exists.
            "the additive constraint compares against the recomputed value",
            "Ok(arena.eq(result_wide, true_value)?)",
            "Ok(arena.eq(result_wide, result_wide)?)",
        ),
        (
            # Zero-extension instead of sign-extension: agrees on non-negative
            # operands and disagrees on negative ones, which the width-4 table
            # covers exhaustively.
            "the additive constraint extends by SIGN, not by zero",
            "            .map(|&t| arena.sign_ext(1, t))",
            "            .map(|&t| arena.zero_ext(1, t))",
        ),
        (
            # `int_neg` leaves the arm: `-MIN` wraps to itself and no add/sub
            # constraint catches it, so exactly the neg test dies.
            "`int_neg` is in the constrained arm",
            "op: op @ (Op::IntAdd | Op::IntSub | Op::IntNeg),",
            "op: op @ (Op::IntAdd | Op::IntSub),",
        ),
        (
            # The lever ships off instead of armed, which is the pre-ADR-1937
            # encoding. Kills the test that pins the shipped default, and
            # nothing else.
            "the additive constraint ships ON",
            "const ADDITIVE_NO_OVERFLOW: usize = 1;",
            "const ADDITIVE_NO_OVERFLOW: usize = 0;",
        ),
    ],
)


# --------------------------------------------------------------------------
# `qinst-round-exit` -- three loop exits that shared ONE give-up string.
#
# ADR-1950 ranked `e-matching instantiation did not refute within the round
# budget` as the largest blocker on the six-division board -- 177 of 390
# winnable files, 45 % -- and classified it `ROUND` from the string, because a
# census can read nothing else.  All three of the instantiation loop's stopping
# conditions emitted that string, and ADR-1956 measured that **zero** of the 177
# are bound by the round ceiling: 167 reach a FIXPOINT and 5 a clock.
#
# So the guards here are the ones that keep a reason from claiming a bound it
# was not stopped by, plus the soundness guard that keeps the loop from
# reporting a refutation it does not have.  Each of the first six removes one
# guard and must kill exactly one test; the last is the soundness mutation and
# kills the whole "never refutes a satisfiable query" family, which is the
# point of it.
# --------------------------------------------------------------------------

SUITES["qinst-round-exit"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "qinst_egraph::tests::"),
        "qinst-round-exit",
    ),
    [
        (
            # The merged bucket, restored: a fixpoint blames the round budget.
            "a FIXPOINT exit does not claim a round budget",
            '            Self::Fixpoint => format!(\n'
            '                "e-matching instantiation reached fixpoint without refuting after {rounds} \\\n'
            '                 rounds (no further instance to admit; more rounds cannot help)"\n'
            "            ),",
            '            Self::Fixpoint => format!(\n'
            '                "e-matching instantiation did not refute within the round budget{}",\n'
            '                if rounds == usize::MAX { "!" } else { "" }\n'
            "            ),",
        ),
        (
            # The loop stops RECORDING the exit, so it falls back to the
            # `RoundCeiling` initial value -- exactly the pre-ADR-1956 read.
            #
            # Re-anchored for ADR-2015, which split this break's SHAPE exit in
            # two: at the admission ceiling it is a SATURATION, and `Fixpoint`'s
            # detail ("more rounds cannot help") is a conclusion a capped break
            # cannot support. The assignment is now an `if`/`else` over both
            # variants, so the anchor covers the assignment rather than either
            # arm -- which is what the mutation was always testing.
            "the fixpoint break records which exit fired",
            "                loop_exit = if ground.len() >= ground_budget().join_ceiling {",
            "                let _ = if ground.len() >= ground_budget().join_ceiling {",
        ),
        (
            # The lever is wired to the loop, not merely declared. Without this
            # every arm of an A/B runs the compiled 512 and agrees, which is
            # indistinguishable from "the ceiling does not matter".
            "the loop reads the ceiling ACCESSOR, not the constant",
            "    for round in 0..instantiation_round_ceiling() {",
            "    for round in 0..MAX_EXTENDED_INSTANTIATION_ROUNDS {",
        ),
        (
            # A guard that does not restore re-arms every later query in the
            # process, which is how an A/B measures arm B twice.
            "the round-ceiling guard restores on drop",
            "        ROUND_CEILING_OVERRIDE.with(|cell| cell.set(self.0));",
            "        let _ = &self.0;",
        ),
        (
            # Unset must be the shipped value byte for byte; this is the whole
            # promise a lever makes.
            "the ceiling lever defaults to the SHIPPED constant",
            '        "AXEYUM_QINST_ROUNDS" or MAX_EXTENDED_INSTANTIATION_ROUNDS;',
            '        "AXEYUM_QINST_ROUNDS" or 64;',
        ),
        (
            # ADR-1950's vocabulary: a fixpoint is SHAPE. Calling it ROUND is
            # precisely the misclassification ADR-1956 refuted.
            "a fixpoint's census kind is SHAPE, not ROUND",
            '            Self::Fixpoint => "SHAPE",',
            '            Self::Fixpoint => "ROUND",',
        ),
        (
            # SOUNDNESS. The loop must give up rather than claim a refutation
            # the ground check did not produce. This kills the whole
            # "never refutes a satisfiable query" family,
            # `no_round_ceiling_arm_refutes_a_satisfiable_query` included, and
            # that is what makes that test a soundness-negative rather than a
            # shape assertion.
            "an unrefuted ground set gives UP, it does not report unsat",
            "        _ => Ok(CheckResult::Unknown(UnknownReason {\n"
            "            kind: UnknownKind::Incomplete,\n"
            "            detail: loop_exit.detail(rounds_entered),\n"
            "        })),",
            "        _ => {\n"
            "            let _ = loop_exit.detail(rounds_entered);\n"
            "            Ok(CheckResult::Unsat)\n"
            "        }",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nested-array-sort` - ADR-1965, admitting `(Array I (Array J E))`.
#
# 27,150 of 29,564 files in four divisions were behind the parse refusal this
# lifts, so it is the widest population this repository has admitted at once.
# The guards below are the three that carry its soundness, and they are NOT the
# same kind of guard:
#
#   * the conservative `None` propagates through `Sort::array_sorts` and
#     `Sort::array_widths` to their 19 call sites in 8 modules, so every array
#     route refuses a nested component WITHOUT anyone auditing it.  Mutating
#     it does not break a route; it makes every route silently accept a sort
#     it cannot reason about.
#   * interning BY VALUE is what lets `ArraySortKey` keep `Eq + Hash` over
#     structural identity, which `TermNode` hash-consing requires.
#   * `Features::note_sort`'s recursion is ADR-1955's named hazard: it
#     UNDER-reports rather than declining, which mis-ROUTES a query.
# --------------------------------------------------------------------------

SUITES["nested-array-sort"] = (
    "crates/axeyum-ir/src/sort.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "nested_array_row"),
        "nested-array-sort",
    ),
    [
        (
            # THE load-bearing one. `Sort::array_sorts` is `index.to_sort()?`,
            # so this single `None` is what makes every pre-nesting array route
            # decline a nested sort by construction.
            "the arena-free expansion REFUSES a nested component",
            "            ArraySortKey::Array(_) => None,",
            "            ArraySortKey::Array(_) => Some(Sort::Bool),",
        ),
        (
            # Without the lookup every occurrence of one nested sort mints a
            # fresh id, so two declarations of the same sort are different
            # sorts and hash-consing splits structurally identical terms.
            "array sorts are interned BY VALUE, not per occurrence",
            "        if let Some(id) = self.array_sort_lookup.get(&(index, element)) {\n"
            "            return *id;\n"
            "        }",
            "        if let Some(id) = self.array_sort_lookup.get(&(index, element)) {\n"
            "            let _ = id;\n"
            "        }",
            "crates/axeyum-ir/src/arena.rs",
        ),
        (
            # The arena-aware expansion is the ONLY way back from an interned
            # id. Putting the index in the element slot keeps the types and
            # loses the sort -- which `matches!(.., Sort::Array { .. })` cannot
            # see, so the assertion that kills this one has to compare the PAIR.
            "the arena-aware expansion follows the interned id",
            "                let (index, element) = self.array_sort_components(id);\n"
            "                Sort::Array { index, element }",
            "                let (index, _) = self.array_sort_components(id);\n"
            "                Sort::Array {\n"
            "                    index,\n"
            "                    element: index,\n"
            "                }",
            "crates/axeyum-ir/src/arena.rs",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nested-array-feature-scan` - ADR-1955's NAMED hazard.
#
# Everywhere else in ADR-1965 the arena-free `None` is the conservative answer
# and makes a route decline.  `Features::scan_within` is the one site where it is
# the WRONG answer: a feature scan that under-reports does not decline, it
# routes the query as something it is not.
#
# This is its own suite because the guard is invisible from the front door.
# Measured 2026-09-13: with the runner `--test nested_array_row` this mutation
# SURVIVED 12 tests, because every Real leaf a query READS also appears as the
# sort of the `select` term that reads it, so the flag gets set the other way.
# The unit test below is the fixture that isolates it -- an equality between two
# nested arrays, where no term in the arena is Real-sorted at all.
# --------------------------------------------------------------------------

SUITES["nested-array-feature-scan"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "auto::tests::note_sort_sees_a_leaf_that_only_exists_under_a_nesting_level",
        ),
        "nested-array-feature-scan",
    ),
    [
        (
            "the feature scan resolves interned components on the worklist",
            "                features.note_sort(arena.array_key_sort(key), &mut components);",
            "                if let Some(sort) = key.to_sort() {\n"
            "                    features.note_sort(sort, &mut components);\n"
            "                }",
        ),
        (
            # The flag routes gate on by name. Without it `has_nested_array` is
            # never set and the decline is an accident of a helper returning
            # `None` rather than a named refusal.
            "a nested component sets the nested-array feature flag",
            "                if index.is_nested_array() || element.is_nested_array() {\n"
            "                    self.has_nested_array = true;\n"
            "                }",
            "                if false {\n"
            "                    self.has_nested_array = true;\n"
            "                }",
        ),
    ],
)


# --------------------------------------------------------------------------
# `array-real-gate` — the gates ADR-1960 lifted so that a `(Array _ Real)`
# read-over-write reaches the lazy ROW CEGAR at all.
#
# Each mutation below puts ONE of the two that were CHANGED back. The third,
# `uf-arithmetic`'s `Unknown` early return for `has_real`, is the same defect
# shape and is deliberately NOT changed: its mutation SURVIVED, because no query
# could be built that reaches that rung with an array still undecided
# (`probes/r1`, `r6`, `r7` are three attempts, and another route decides all
# three). It is documented in place instead, which is the honest outcome —
# a change nobody can demonstrate is decoration. They are here because the
# thing that hid this frontier for two and a half months was not a bug: it was
# three guards, none of which any test could distinguish from a route that was
# simply unable to decide the query. `nested_array_gate_map.rs` pinned the
# `unknown` and called it a capability boundary.
#
# What mutation CANNOT tell you here, and this is the important half: the guards
# below are capability gates, not soundness guards. Killing a test by restoring
# one proves the test notices the gate, NOT that the route behind it is sound.
# The soundness claim rests on the five adversarial fixtures in the same suite —
# satisfiable queries whose plausible wrong answer is `unsat`, chief among them
# `0 < m[i] < 1`, which is sat over Real and unsat over Int — and those are
# exactly the tests no mutation of a gate can kill. See CLAUDE.md: mutation
# measures the guards you HAVE, never the ones you are missing.
# --------------------------------------------------------------------------

SUITES["array-real-gate"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "real_element_array_row"),
        "array-real-gate",
    ),
    [
        (
            # GATE 3, the one ADR-1955 named: the scalar-array route refuses
            # any query mentioning a Real, over a CEGAR engine that never
            # branches on the element sort and a backend documented as LIRA.
            "the scalar-array route admits a Real element sort",
            "    !features.has_bv_or_float && !features.has_uninterpreted_sort "
            "&& !features.has_datatype",
            "    !features.has_real\n        && !features.has_bv_or_float\n"
            "        && !features.has_uninterpreted_sort\n"
            "        && !features.has_datatype",
        ),
        (
            # GATE 1, the one that actually bound: the pure-real branch returns
            # `check_with_nra`'s fragment refusal AS THE QUERY'S VERDICT, so the
            # array ladder below it is unreachable for a query with no UF.
            "an `nra` fragment refusal is a DECLINE when an array is present",
            "                if !features.has_non_bv_array {",
            "                if true {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `nested-array-gate-map` - the map of what ADR-1965 did and did not reach.
#
# This suite's whole job is to fail when the frontier moves, so its guards are
# the two predicates the map's claims are read off: that a nested sort is
# REPORTED as nested, and that an interned component expands back to the pair
# it was interned from.
# --------------------------------------------------------------------------

SUITES["nested-array-gate-map"] = (
    "crates/axeyum-ir/src/arena.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "nested_array_gate_map",
        ),
        "nested-array-gate-map",
    ),
    [
        (
            "a nested sort reports itself as nested",
            "    pub fn key_has_nested_array(&self, key: ArraySortKey) -> bool {\n"
            "        key.is_nested_array()\n"
            "    }",
            "    pub fn key_has_nested_array(&self, key: ArraySortKey) -> bool {\n"
            "        let _ = key;\n"
            "        false\n"
            "    }",
        ),
    ],
)

# --------------------------------------------------------------------------
# `outer-row-surrogate` - ADR-1971's sizing instrument.
#
# The instrument concluded "outer read-over-write is worth zero", and a
# measurement that concludes zero is exactly the one whose instrument nobody
# re-checks.  Two guard families carry that number: the read-over-write
# EXPANSION must keep its index guard (without it a satisfiable file becomes a
# surrogate `unsat` and the reach counts refutations of true statements), and
# the REFUSALS must be exhaustive (the currying silently drops outer
# extensionality, so a file needing it must never be rewritten).
# --------------------------------------------------------------------------

SUITES["outer-row-surrogate"] = (
    "scripts/nested_array_outer_row_surrogate.py",
    "scripts.tests.test_outer_row_surrogate",
    [
        (
            "the read-over-write expansion keeps its index guard",
            '        return ["ite", ["=", self.term(i), idx], self.term(r), self.read(a, idx)]',
            "        return self.term(r)",
        ),
        (
            "the expansion's else branch reads the curried row",
            "            return [self.row_name[base], idx]",
            '            return ["__opaque__", idx]',
        ),
        (
            "an outer array in a non-read position is refused",
            "            if self.is_outer_term(arg):",
            "            if False:",
        ),
        (
            "an outer array as a function argument is refused",
            "                if mentions_outer_array(a):",
            "                if False:",
        ),
        (
            "a quantifier binding an outer array is refused",
            "                if isinstance(b, list) and len(b) == 2 and is_array_sort(b[1]) \\\n"
            "                        and array_depth(b[1]) >= 2:",
            "                if False:",
        ),
        (
            "nesting deeper than one level is refused",
            "                if array_depth(res) != 2:",
            "                if False:",
        ),
        (
            "a file with no outer array is refused",
            '        raise Refused("no outer array declaration -- nothing to measure here")',
            "        pass",
        ),
        (
            "a quantifier binder shadows an inlined let alias",
            "                if isinstance(b, list) and b and b[0] in self.alias:",
            "                if False:",
        ),
        (
            "the let-inlining growth cap fires",
            "    if len(result) > Surrogate.MAX_BYTES or \\\n"
            "            len(result) > Surrogate.MAX_GROWTH * max(len(text), 1):",
            "    if False:",
        ),
        (
            "`--distribute` is not applied by default",
            "            if distribute:",
            "            if True:",
        ),
    ],
)



# --------------------------------------------------------------------------
# `quant-egraph-reserve` -- ADR-1970.  The quantified ladder's `q:egraph` rung
# received the WHOLE remaining wall clock and, measured over the entire winnable
# set of `UFNIA` and `UFLIA`, spent a median 88-94 % of a 24 s budget on 44 of
# the 46 rows in the census's largest family and then declined, leaving the
# rungs below it nothing.  `QuantEgraphReservePolicy` is the lever that can hold
# a share back.
#
# It ships OFF, and the load-bearing claim is that "off" is byte-identical to
# the code before the lever existed.  That claim is a guard like any other, so
# it gets a mutation: the first one below makes the default arm reserve, which
# is the silent behaviour change a lever must never make.  The other two move
# the parse's fall-back and swap the slice SHAPE (a reserve for a fraction --
# same divisor, opposite division), which is the arithmetic error this file's
# `ladder_slice_arithmetic_matches_the_policy_each_route_declares` was written
# for on the other routes.
# --------------------------------------------------------------------------

SUITES["quant-egraph-reserve"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "quant_egraph"),
        "quant-egraph-reserve",
    ),
    [
        (
            # The lever's OFF position must be the historical behaviour.
            "the default arm hands `q:egraph` the whole remaining budget",
            "        QuantEgraphReservePolicy::WholeBudget => config.clone(),",
            "        QuantEgraphReservePolicy::WholeBudget => "
            'LadderSlice::all_but_reserve("q:egraph", 4).apply(config, config.timeout),',
        ),
        (
            # A typo must degrade to the shipped default, never to an arm
            # nobody chose -- the failure mode that turns an A/B into a
            # measurement of the wrong arm reported as the right one.
            "an unparseable env value falls back to the shipped default",
            "            Ok(0) | Err(_) => QuantEgraphReservePolicy::WholeBudget,",
            "            Ok(0) | Err(_) => QuantEgraphReservePolicy::LadderReserve { share: 2 },",
        ),
        (
            # `all_but_reserve(n)` keeps 1 - 1/n; `fraction(n)` keeps 1/n.
            # Same divisor, opposite division: at share 4 the rung would get
            # 6 s instead of 18 s of a 24 s budget.
            "the slice SHAPE is a reserve, not a fraction",
            'LadderSlice::all_but_reserve("q:egraph", share).apply(config, config.timeout)',
            'LadderSlice::fraction("q:egraph", share).apply(config, config.timeout)',
        ),
    ],
)


# --------------------------------------------------------------------------
# `quant-valid-universal-reserve` -- ADR-1975.  Valid-universal elimination runs
# one quantifier-free SUB-SOLVE per top-level assertion, each handed the
# quantified ladder's whole remaining wall clock.  Measured over `UFDTNIRA`'s
# pinned 200: 69 files spend the ENTIRE 24 s budget inside it and give up PAST
# the deadline (median 46 ms over), and the rungs below never run.
# `QuantValidUniversalReservePolicy` is the lever that holds a share back.
#
# It SHIPS ON at share 4, so the three mutations are the ones that matter for a
# shipped default whose numbers are quoted in an ADR: a silent revert of the
# default to the pre-ADR `WholeBudget` (the change that would put `UFDTNIRA`
# back to spending its whole clock in one rung while every arm-naming test
# stayed green), an unparseable value resolving to something other than the
# SHIPPED arm, and the slice SHAPE being a fraction rather than a reserve (same
# divisor, opposite division -- at share 4 the pass would get 6 s instead of
# 18 s of a 24 s budget, which silently turns the shipped arm into something
# close to the CEILING arm the `UF` control measured a 2-file loss on).
# --------------------------------------------------------------------------

SUITES["quant-valid-universal-reserve"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "quant_valid_universal"),
        "quant-valid-universal-reserve",
    ),
    [
        (
            # The silent revert. `parse_…(None)` is the process default.
            "the process default with no env is the ladder reserve",
            "        None | Some(\"\" | \"on\") => shipped,",
            "        None | Some(\"\" | \"on\") => "
            "QuantValidUniversalReservePolicy::WholeBudget,",
        ),
        (
            # A typo must degrade to the SHIPPED arm, never to one nobody
            # chose -- the failure mode that turns an A/B into a measurement of
            # the wrong arm reported as the right one.
            "an unparseable env value falls back to the shipped default",
            "            Err(_) => shipped,",
            "            Err(_) => QuantValidUniversalReservePolicy::WholeBudget,",
        ),
        (
            # `all_but_reserve(n)` keeps 1 - 1/n; `fraction(n)` keeps 1/n.
            "the slice SHAPE is a reserve, not a fraction",
            "            LadderSlice::all_but_reserve(route_trace::quant_rung::"
            "VALID_UNIVERSAL_QF, share)",
            "            LadderSlice::fraction(route_trace::quant_rung::"
            "VALID_UNIVERSAL_QF, share)",
        ),
    ],
)


# --------------------------------------------------------------------------
# `dt-native-refusal-decline` -- ADR-1980's conversion of the datatype rung's
# refusal into a DECLINE, and the message relabel ADR-1966 named as its
# prerequisite.
#
# **What this table is NOT claiming.** Three of the four mutations kill more
# than one test, and that is reported rather than engineered away. The rule this
# repository pays for is that no guard is removable with everything green; a
# guard whose removal kills three tests is fine, a guard whose removal kills
# ZERO is the finding. What the four entries buy is ATTRIBUTION: each names a
# different guard and each kills a different SET, so no two of them are
# rejecting through one shared check -- which is the shape that made six of
# seven guards removable in the audit CLAUDE.md cites.
#
# The fourth is the one worth reading. It deletes the PROPAGATE arm rather than
# the decline, which should kill the two-arm CONTROL assertions. If it survives,
# the controls are not reaching the historical arm and every fixture in that
# suite is being compared against itself -- the vacuity this very suite has
# already shipped once.
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# `mbqi-loop-entry-note` -- ADR-2114's correction to the `mbqi declined an
# unsupported fragment: …` sentence.
#
# The sentence names the engine that refused, and measured over 134 AUFDTLIRA
# files it names the wrong one on 16 of the 17 rows that print it:
# `prove_unsat_by_mbqi_inner` diverts to e-matching at five shape guards before
# its loop, and e-matching's ground `check_auto` refusal comes back wearing
# MBQI's name.  Population-wide the loop runs on 2 of 134.
#
# THREE GUARDS, DELIBERATELY SEPARATE, because they fail in different ways and
# the third is the one that matters most:
#
#   * the flag is SET where the loop is entered -- without it the note fires
#     on every refusal, including the two rows where MBQI genuinely ran;
#   * the note is NON-EMPTY -- an empty constant makes the correction
#     invisible while every wiring assertion still passes;
#   * the selection reads the flag the RIGHT WAY ROUND.  A swapped correction
#     is worse than no correction: it would clear exactly the rows that need
#     the note and add it to the two that do not.  Pinning only the constant
#     leaves those two arms swappable with everything green, which is why
#     `mbqi_loop_note` is a named function and not an `if` at the call site.
#
# What this table does NOT claim: these mutations do not reach the dispatcher's
# end-to-end wiring, because reliably driving the ladder into MBQI's
# `Err(Unsupported)` arm from a unit test means pinning a route the ladder is
# free to change.  The wiring is one `format!` over `mbqi_loop_note(...)`; the
# SELECTION it calls is what is pinned here, and that gap is stated rather than
# left for someone to discover.
# --------------------------------------------------------------------------

SUITES["mbqi-loop-entry-note"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "mbqi_loop"),
        "mbqi-loop-entry-note",
    ),
    [
        (
            # THE FLAG. Never set means "the loop never ran" on every query,
            # so the note is appended unconditionally.
            "the loop-entry flag is set where the loop is entered",
            "    *entered_loop = true;",
            "    *entered_loop = false;",
        ),
        (
            # THE CONSTANT. An empty note is a correction nobody can read.
            "the correction sentence is non-empty",
            "pub(crate) const MBQI_LOOP_NOT_ENTERED_NOTE: &str = \" [ADR-2114:",
            "pub(crate) const MBQI_LOOP_NOT_ENTERED_NOTE: &str = \"\"; const _UNUSED_2114: &str = \" [ADR-2114:",
        ),
        (
            # THE OTHER DIRECTION OF THE FLAG, and the reason the false-side
            # test is not decoration. The three mutations around it all make
            # the flag falser or the note louder; this one makes it TRUE
            # unconditionally, which is the failure mode that would clear the
            # note off all 132 rows that need it while every other assertion
            # here still passed.
            "the flag is not set before the shape guards run",
            "    prove_unsat_by_mbqi_inner(arena, assertions, config, true, entered_loop)",
            "    *entered_loop = true;\n"
            "    prove_unsat_by_mbqi_inner(arena, assertions, config, true, entered_loop)",
        ),
        (
            # THE SELECTION, and the reason `mbqi_loop_note` exists at all.
            "the note fires on the queries where the loop did NOT run",
            "pub(crate) fn mbqi_loop_note(entered_loop: bool) -> &'static str {\n"
            "    if entered_loop {\n"
            "        \"\"\n"
            "    } else {\n"
            "        MBQI_LOOP_NOT_ENTERED_NOTE\n"
            "    }\n}",
            "pub(crate) fn mbqi_loop_note(entered_loop: bool) -> &'static str {\n"
            "    if entered_loop {\n"
            "        MBQI_LOOP_NOT_ENTERED_NOTE\n"
            "    } else {\n"
            "        \"\"\n"
            "    }\n}",
        ),
    ],
)

SUITES["dt-native-refusal-decline"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test",
         "dispatch_rung_refusal_declines"),
        "dt-native-refusal-decline",
    ),
    [
        (
            # THE CONVERSION ITSELF. With the shipped default flipped back, the
            # datatype rung's refusal is the query's verdict again.
            "the decline conversion is the shipped default",
            "        _ => DatatypeNativeRefusalPolicy::Decline,",
            "        _ => DatatypeNativeRefusalPolicy::Propagate,",
        ),
        (
            # ADR-1966's NAMED PREREQUISITE, error half. Without it the terminal
            # refusal names the bit-blast tail and the DT blocker census stops
            # being able to see this capability.
            "the datatype sentence survives into a terminal Err",
            "        Err(SolverError::Unsupported(tail)) => Err(SolverError::Unsupported(format!(\n"
            "            \"{datatype_message}; and no rung below the datatype route decided it "
            "either: {tail}\"\n        ))),",
            "        Err(SolverError::Unsupported(tail)) => Err(SolverError::Unsupported(tail)),",
        ),
        (
            # The same prerequisite, `unknown` half. ADR-1966 wrote it as
            # "carry the sentence into the final `unknown`", and the two halves
            # are separate code with separate tests.
            "the datatype sentence survives into a terminal unknown",
            "            detail: format!(\n"
            "                \"{datatype_message}; and no rung below the datatype route decided "
            "it either: {}\",\n                reason.detail\n            ),",
            "            detail: reason.detail,",
        ),
        (
            # THE CONTROL'S CONTROL. Deleting the PROPAGATE arm must kill the
            # two-arm fixtures' control assertions. A survivor here means they
            # are comparing the shipped arm against itself.
            #
            # RE-ANCHORED TWICE for ADR-2100, and rewritten neither time.
            # First the `datatype-native` rung moved out of the
            # `datatype-elim` `Err(Unsupported)` arm -- it now runs for BOTH
            # of that match's non-deciding arms -- so the block lost one
            # nesting level. Then the ladder gained its own error type and
            # the arm spells the refusal as `DispatchError::at(..)`. The
            # guard and its kill are unchanged both times; `--check-anchors`
            # caught both, which is what it is for.
            "the historical `propagate` arm is really reached",
            "                    DatatypeNativeRefusalPolicy::Propagate => {\n"
            "                        return Err(DispatchError::at(\n"
            "                            DispatchRoute::DatatypeNative,\n"
            "                            SolverError::Unsupported(native_message),\n"
            "                        ));\n"
            "                    }",
            "                    DatatypeNativeRefusalPolicy::Propagate => {\n"
            "                        *datatype_refusal = Some(native_message);\n"
            "                    }",
        ),
    ],
)


# --------------------------------------------------------------------------
# `decline-wiring-levers` (ADR-2030) -- the two off-by-default levers this lane
# measured, and the message one of them has to carry out.
#
# Both levers FAIL CLOSED, and that is the guard that matters: a lever which
# failed OPEN would make the "on" arm a second copy of the shipped arm, and the
# A/B would report a confident zero it never measured. The parse is split from
# the `OnceLock` env read precisely so these deletions are reachable -- a
# `OnceLock` resolves once per process, so a test that sets the variable after
# any other test has read it measures the wrong arm AND STILL PASSES.
#
# The third and fourth entries are the pair ADR-1980 named: the batch cap must
# spend its budget on the VIOLATED pairs first, and the hoisted refusal must
# carry the refusing rung's own sentence to what the ladder ends on.
# --------------------------------------------------------------------------

SUITES["decline-wiring-lemma-batch-cap"] = (
    "crates/axeyum-solver/src/euf.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "the_lemma_batch_cap"),
        "decline-wiring-lemma-batch-cap",
    ),
    [
        (
            # Fail-closed half 1: a zero must not become a cap of zero, which
            # would emit NO lemmas at all and stall the CEGAR loop.
            "the cap rejects zero",
            "    raw?.trim().parse::<usize>().ok().filter(|cap| *cap > 0)",
            "    raw?.trim().parse::<usize>().ok()",
        ),
        (
            # The prioritisation. Without it a cap truncates the equal-argument
            # order and can drop every pair the candidate model actually
            # violates -- the batch would then be bounded and useless.
            "violated pairs are queued BEFORE the merely equal-argument ones",
            "    if cap.is_some() {\n        for &pair in violated_lemmas {",
            "    if false {\n        for &pair in violated_lemmas {",
        ),
    ],
)

SUITES["decline-wiring-ladder-admission-hoist"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--lib",
            # ONE filter, not two. `cargo test --lib 'a b'` runs ZERO tests and
            # exits 0, so a space-separated pair here would register a suite
            # that measures nothing and reports every mutation as unmeasured.
            # The three tests share this prefix for exactly that reason.
            "auto::tests::the_ladder_hoist",
        ),
        "decline-wiring-ladder-admission-hoist",
    ),
    [
        (
            # Fail-closed: any spelling but an exact `1` must leave the shipped
            # per-rung loop in force.
            "the hoist is off for every spelling but an exact `1`",
            '    raw.is_some_and(|value| value.trim() == "1")',
            "    raw.is_some()",
        ),
        (
            # ADR-1980's named prerequisite. Deleting the carry leaves a rung
            # that gives up with a sentence naming a DIFFERENT rung -- exactly
            # the failure that made ADR-2020 rank this site as a cause.
            "the refusing rung's own sentence is carried out",
            "            widths.len(),\n            reason.detail\n        ),",
            "            widths.len(),\n            String::new()\n        ),",
        ),
    ],
)


# --------------------------------------------------------------------------
# `solver-bool-skeleton-rung` — the pre-instantiation Boolean-abstraction
# refutation rung (ADR-2025).
#
# Three guards, and they fail in three different directions.  The polarity
# guard failing OPEN would make an A/B measure the armed arm against itself and
# report the zero as a null.  The liveness floor failing would let a query with
# no quantifiers at all be refuted under this rung's name, which is the
# ordinary quantifier-free route wearing a costume.  And the maximality rule is
# the SOUNDNESS guard: abstracting a quantifier nested under a binder replaces a
# formula that varies with the bound variable by a constant that cannot, which
# is not a weakening and can forge a wrong `unsat`.
# --------------------------------------------------------------------------

SUITES["solver-bool-skeleton-rung"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "bool_skeleton"),
        "solver-bool-skeleton-rung",
    ),
    [
        (
            # The lever fails OPEN: every spelling arms the rung.
            "the lever's kill-switch polarity guard",
            '    raw != Some("0")',
            "    raw == Some(\"\\0never\")",
        ),
        (
            # A query that abstracted nothing is no longer declined.
            "the abstraction-liveness floor",
            "    if abstracted == 0 {\n        return Ok(false);\n    }",
            "    if false {\n        return Ok(false);\n    }",
        ),
        (
            # Maximality removed: a quantifier is now visited on the way
            # DOWN, so its body is rewritten first and a nested quantifier is
            # abstracted to a constant that cannot track the enclosing binder.
            "the maximality rule that keeps the abstraction a weakening",
            "            let stop_at_this_quantifier = matches!(op, Op::Forall(_) | Op::Exists(_));",
            "            let stop_at_this_quantifier =\n                matches!(op, Op::Forall(_) | Op::Exists(_)) && children_done;",
        ),
    ],
)


# --------------------------------------------------------------------------
# `smtlib-declared-name-wins` — a user `declare-fun` outranks the theory
# operator arm of the same name (ADR-2040).
#
# Three guards, failing in three different directions.  The polarity guard
# failing OPEN would ship an unmeasured front-door change and make an A/B
# measure the armed arm against itself.  The ARITY and SORT guards are what
# keep the redirect a no-op wherever the theory reading was the applicable
# one: drop either and a name match alone captures the application, so
# `(fp #b0 #b00000000 #b0…)` in a genuine `QF_FP` script that also happens to
# declare an `fp` would be read as an uninterpreted application instead of an
# IEEE literal — a wrong term, not a refused one.
# --------------------------------------------------------------------------

SUITES["smtlib-declared-name-wins"] = (
    "crates/axeyum-smtlib/src/parse.rs",
    Cargo(
        ("-p", "axeyum-smtlib", "--lib", "declared_name_wins"),
        "smtlib-declared-name-wins",
    ),
    [
        (
            # The lever fails CLOSED: every spelling DISARMS the redirect, so
            # the shipped-on behaviour silently reverts to the pre-ADR-2040
            # parser. Re-anchored when the polarity was flipped to ship ON --
            # the guard is now a negated match, and the mutation inverts the
            # sense of the default rather than the set of arming spellings.
            "the lever's opt-out polarity guard",
            '        !matches!(\n            std::env::var("AXEYUM_DECLARED_NAME_WINS").as_deref(),',
            '        matches!(\n            std::env::var("AXEYUM_DECLARED_NAME_WINS").as_deref(),',
        ),
        (
            # Arity no longer has to match.
            "the arity half of the signature test",
            "    if params.len() == args.len()",
            "    if params.len() <= args.len()",
        ),
        (
            # Sorts no longer have to match: the NAME alone captures.
            "the sort half of the signature test",
            "            .all(|(&p, &a)| arena.sort_of(a) == p)",
            "            .all(|(&p, &a)| arena.sort_of(a) == p || true)",
        ),
    ],
)


# --------------------------------------------------------------------------
# `replay-pairing-packing` — ADR-2070, the `Seq` -> packed-bit-vector lift.
#
# Every guard here DECLINES rather than truncating or masking, and each decline
# is the difference between replaying the witness the solver found and replaying
# a DIFFERENT string that happens to fit.  A shorter string is a different
# string; a masked code point is a different character.  Both would replay as a
# model of a query that demanded the original.
# --------------------------------------------------------------------------

SUITES["replay-pairing-packing"] = (
    "crates/axeyum-solver/src/smtlib.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "pack_source_string_tests"),
        "replay-pairing-packing",
    ),
    [
        (
            # A witness longer than the packed cap is packed anyway. At 13 bytes
            # the round-trip guard still catches it (the decoder rejects a
            # length field above `max_len`), which is exactly why the suite also
            # carries a 40-byte case: far past the cap this check is the only
            # thing between here and a shift of 8*39 bits on a `u128`.
            "the packed-length cap",
            "    if elements.len() > max_len as usize {",
            "    if false {",
        ),
        (
            # A code point above `0xff` is MASKED into a byte instead of
            # declining. The witness then replays as a different character.
            "the byte-width decline on a code point",
            "        bytes.push(u8::try_from(*value).ok()?);",
            "        bytes.push((*value & 0xff) as u8);",
        ),
        (
            # The packing is returned without being checked against the PUBLIC
            # decoder. An encoder that disagreed with the decoder would replay
            # the wrong string.
            "the round-trip through the public decoder",
            "    (decode_packed_string(width, bits).as_deref() == Some(bytes.as_slice()))"
            ".then_some(bits)",
            "    Some(bits)",
        ),
        (
            # The length field's width drifts from the layout the parser uses.
            # Nothing in this function recomputes the layout, so only the
            # round-trip guard stands in front of this.
            "the length-field width mirrors the parser's layout",
            "    32 - max_len.leading_zeros()",
            "    max_len.leading_zeros()",
        ),
        (
            # The width is no longer required to BE a packed-string layout, so
            # an ordinary `(_ BitVec 8)` gets a length field invented for it.
            "the width must be a packed-string layout",
            "    let max_len = packed_string_max_len(width)?;",
            "    let max_len = packed_string_max_len(width).unwrap_or(1);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `replay-pairing-state` — ADR-2070, the pairing itself.
#
# `pair_replay_state` either ships `assertions` and `model` as a genuine pair or
# withholds BOTH. The guards below are what decide which, and the suite's tests
# straddle the packed cap by one numeral so that a build which withheld
# everything and a build which paired everything each fail exactly one half.
# --------------------------------------------------------------------------

SUITES["replay-pairing-state"] = (
    "crates/axeyum-solver/src/smtlib.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "replay_pairing_soundness"),
        "replay-pairing-state",
    ),
    [
        (
            # The completeness guard is gone: a model that leaves a free symbol
            # of the assertions unbound is shipped anyway. This is the shipped
            # defect, restored.
            "the completeness guard on the assertions' free symbols",
            "    if free.iter().any(|&symbol| model.get(symbol).is_none()) {",
            "    if false {",
        ),
        (
            # The lift never runs in the RENDERING path, so every consumer that
            # reaches a user through `bind_readable_string_values` -- the front
            # door, `answer_get_model` and `answer_get_value` -- falls back to
            # `well_founded_default` and prints the EMPTY STRING for a variable
            # the route bound to a real witness. This is the shape the
            # coordinator caught with `axeyum_cli` after the first landing.
            "the source-string lift (one site, in the rendering path)",
            "    lift_source_strings_onto_packed(script, &mut model);\n"
            "    let Some(problem) = &script.source_string_sat_problem else {",
            "    let Some(problem) = &script.source_string_sat_problem else {",
        ),
        (
            # The witness is looked up under the DECLARED name instead of the
            # parser's `!weq!` mirror. Nothing binds a `Seq` there, so the lift
            # silently finds nothing.
            "the `!weq!` naming the witness actually lives under",
            '        let Some(word) = script.arena.find_internal_symbol(&format!("!weq!{name}"))',
            "        let Some(word) = script.arena.find_internal_symbol(name)",
        ),
        (
            # An existing binding is OVERWRITTEN by the source witness. The flat
            # path's own assignment for a symbol is not a source route's to
            # replace.
            "an already-bound symbol is left alone",
            "        if model.get(symbol).is_some() {",
            "        if false {",
        ),
    ],
)


# --------------------------------------------------------------------------
# `route-ownership-ladder` and `route-ownership-marker` -- typed route
# ownership (ADR-2100).
#
# The rule has two halves and they fail in opposite directions, so they are two
# suites with two runners rather than one suite with two mutations that share a
# rejection path.  Six of seven guards in one suite here were once removable
# with everything still green, because they all rejected through one shared
# check; separating the runners is what makes each kill attributable.
#
# `route-ownership-ladder` deletes the check that decides whether a rung's
# `Unknown` stops the ladder, and runs the suite that owns ADR-2065's
# obligation.  The kill is ONE named fixture,
# `the_ladder_reaches_the_route_that_owns_the_construct`, which is the ADR-2065
# regression restored: `lira-dpll`'s opaque-real abstraction admits a
# real-sorted `(select ..)`, fails to refute, and consumes a query
# `array-fast-path` decided in 2 ms.
#
# The mutation deliberately does NOT edit `DispatchRoute::owns`.  Widening
# `Self::LiraDpll => constructs![Int, Real],` is the more obvious way to say
# "delete the ownership check on one route", and it kills three tests in two
# suites -- including the source-text pin in
# `the_sat_exit_enumeration_still_describes_the_source`, which fires on the
# CHANGED LINE rather than on the changed behaviour.  A mutation whose kill set
# includes a test that would die from any edit to that line does not measure the
# guard; it measures the edit.
#
# `route-ownership-marker` deletes the OTHER half: the report that fires when a
# decider refuses a fragment it declared as its own.  That half changes no
# verdict by design -- it records -- so no corpus row and no ladder fixture can
# see it, and only a test that reads the trail can.  Running it under a
# separate runner is what keeps "the rule stopped applying" and "the report
# stopped firing" from being one kill.
# --------------------------------------------------------------------------

SUITES["route-ownership-ladder"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "lra_opaque_real_apps"),
        "route-ownership-ladder",
    ),
    [
        (
            # A decider's `Unknown` becomes terminal again even on a query
            # carrying constructs it does not own -- ADR-2065's regression, and
            # the defect ADR-1927/1966/1980/2030 each found one instance of.
            "the ownership check on a decider's non-decision",
            "        (RouteKind::Decider, Ownership::NotOwned(missing)) => {\n"
            '            format!("does not own {missing}, which this query carries")\n'
            "        }",
            "        (RouteKind::Decider, Ownership::NotOwned(_)) => return Some(result),",
        ),
    ],
)

SUITES["route-ownership-marker"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "auto::tests::"),
        "route-ownership-marker",
    ),
    [
        (
            # An owning decider's refusal stops being reported and becomes an
            # ordinary decline -- the silent fall-through this ADR exists to
            # make impossible.
            #
            # ADR-2104 gave this arm's payload a typed
            # `UnsupportedDetail::OwnershipInconsistency` (was a raw
            # `format!` `String`) and wrapped the arm's body in a block,
            # which is why the anchor now matches two lines rather than one;
            # the mutation itself -- shadow the real arm with an unreachable
            # duplicate that instead calls `unsupported_decline` -- is
            # unchanged.
            "the inconsistency report on an owning decider's refusal",
            "        (RouteKind::Decider, Ownership::Complete) => {\n"
            "            DeclineReason::UnsupportedDetail(UnsupportedDetail::OwnershipInconsistency(format!(\n",
            "        (RouteKind::Decider, Ownership::Complete) => unsupported_decline(message),\n"
            "        #[allow(unreachable_patterns)]\n"
            "        (RouteKind::Decider, Ownership::Complete) => {\n"
            "            DeclineReason::UnsupportedDetail(UnsupportedDetail::OwnershipInconsistency(format!(\n",
        ),
        (
            # `FastPath` collapses into `Decider`, so `datatype-elim`'s designed
            # hand-off to `datatype-native` reads as an inconsistency and its
            # `Unknown` becomes terminal.  This is the distinction ownership
            # ALONE gets wrong, and nothing else in the tree pins it.
            "the FastPath/Decider distinction",
            "                Self::DatatypeElim => RouteKind::FastPath,",
            "                Self::DatatypeElim => RouteKind::Decider,",
        ),
    ],
)


# --------------------------------------------------------------------------
# `quant-route-ownership-rule`, `quant-route-ownership-marker` and
# `quant-continuation-bound` -- the QUANTIFIED ladder's ownership rule and the
# budget its continuation needs (ADR-2103).
#
# Three runners, not one, for the reason `route-ownership-ladder` and
# `route-ownership-marker` are two: the halves fail in opposite directions and
# a shared rejection path is how six of seven guards in one suite here were once
# removable with everything still green.  Separating the runners is what makes
# each kill attributable.
#
# `quant-route-ownership-rule` makes a ONE-DIRECTIONAL rung's `Unknown`
# terminal again.  That is the live defect this ADR closed at `q:egraph`, whose
# retained-finite-expansion return ended the ladder before MBQI, the
# finite-model finder and N-induction had run.
#
# `quant-route-ownership-marker` deletes the OTHER half: the report that fires
# when a `q:` decider refuses a fragment it declared.  That half changes no
# verdict by design -- it records -- so only a test that reads the trail can
# see it.
#
# `quant-continuation-bound` sets the budget share to UNBOUNDED, which is the
# pre-ADR-2103 behaviour and the arm that cost ADR-2100 two files.  The mutation
# is on the SHARE GUARD rather than on the constant: editing
# `const OWNERSHIP_CONTINUATION_SHARE: u32 = 4;` also kills
# `the_ownership_continuation_share_lever_fails_closed`, which pins that literal
# and would die from ANY edit to the line -- a kill set that includes a test
# fired by the changed line measures the edit, not the guard.  This mutation
# leaves the constant alone and makes the policy never apply.
# --------------------------------------------------------------------------

SUITES["quant-route-ownership-rule"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "auto::tests::"),
        "quant-route-ownership-rule",
    ),
    [
        (
            # A refuter's failure to refute becomes "the query is undecidable
            # here" again, so `q:egraph` can end the ladder before MBQI, the
            # full finite-model finder and N-induction have run -- the exact
            # shape ADR-1927 found, with `mbqi_source_shape_supported` restored
            # in spirit.
            "the ownership check on a one-directional quantified rung",
            "        (RouteKind::FastPath, _) => {\n"
            "            \"is one-directional \u2014 it can decide but never conclude that the query is \\\n",
            "        (RouteKind::FastPath, _) => return QuantSettled::Terminal(result),\n"
            "        #[allow(unreachable_patterns)]\n"
            "        (RouteKind::FastPath, _) => {\n"
            "            \"is one-directional \u2014 it can decide but never conclude that the query is \\\n",
        ),
    ],
)

SUITES["quant-route-ownership-marker"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "auto::tests::"),
        "quant-route-ownership-marker",
    ),
    [
        (
            # An owning `q:` decider's refusal stops being reported and becomes
            # an ordinary decline -- the silent fall-through the marker exists
            # to make impossible, on the ladder where 75 % of Tier 1's
            # undecided mass ends.
            "the inconsistency report on an owning quantified decider's refusal",
            "        (RouteKind::Decider, Ownership::Complete) => DeclineReason::UnsupportedDetail(\n"
            "            crate::route_trace::UnsupportedDetail::QuantOwnershipInconsistency(format!(\n",
            "        (RouteKind::Decider, Ownership::Complete) => unsupported_decline(message),\n"
            "        #[allow(unreachable_patterns)]\n"
            "        (RouteKind::Decider, Ownership::Complete) => DeclineReason::UnsupportedDetail(\n"
            "            crate::route_trace::UnsupportedDetail::QuantOwnershipInconsistency(format!(\n",
        ),
    ],
)

SUITES["quant-continuation-bound"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        ("-p", "axeyum-solver", "--lib", "--features", "full", "auto::tests::"),
        "quant-continuation-bound",
    ),
    [
        (
            # The continuation past a converted non-decision takes whatever is
            # left again -- the pre-ADR-2103 behaviour, and the arm in which
            # `q:egraph` bought 25 instantiation rounds where it used to buy 35
            # and 45.
            "the bound on the ownership rule's continuation",
            "    let share = ownership_continuation_share();\n"
            "    if share < 2 || !inside_quantified_ladder() {\n"
            "        return None;\n"
            "    }",
            "    let share = ownership_continuation_share();\n"
            "    if true {\n"
            "        return None;\n"
            "    }",
        ),
    ],
)


# --------------------------------------------------------------------------
# `derived-ladder-order` (ADR-2106) -- the nonlinear-integer tail's rung ORDER.
#
# The order is a TABLE (`int_tail_order::HAND` / `::DERIVED`) rather than the
# sequence of `if let` blocks, so an interleaved A/B gets both arms out of one
# binary.  Two things that table has to keep true, and neither is checked by
# the compiler:
#
#   1. `DERIVED` is the order `bench-results/derived-order-20260915/derive.py`
#      computed from ADR-2102's ledger.  Its guard reads the committed
#      `derived-order.tsv` through `include_str!` rather than carrying a
#      literal, so it measures the derivation and not the maintainer's memory.
#   2. `HAND` reproduces the pre-ADR-2106 control flow byte for byte, INCLUDING
#      the three deadline strings and where they fire.  A control arm that is
#      not the old behaviour makes every A/B number meaningless.
#
# The other three ADR-2106 tests are deliberately blind to both -- the
# permutation check sorts, the lever check tests spelling, the label check
# tests the trail vocabulary -- so each mutation below kills exactly one.  Six
# of seven guards in one suite here were once removable because they all
# rejected through one shared check.
# --------------------------------------------------------------------------

SUITES["derived-ladder-order"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "--",
            "int_tail",
            "derived_order",
            "ladder_order",
            "hand_order",
            "every_order",
        ),
        "derived-ladder-order",
    ),
    [
        (
            # Swap the derived order's first two rungs.  Still a permutation,
            # still different from `HAND`, still the same labels -- so the
            # three order-blind guards cannot see it, and only the guard that
            # reads the committed derivation can.
            "the derived order IS the order the ledger derived",
            "    pub(crate) const DERIVED: [IntTailRoute; 6] = [\n"
            "        IntTailRoute::IntBlastLadder,\n"
            "        IntTailRoute::NiaLinearize,",
            "    pub(crate) const DERIVED: [IntTailRoute; 6] = [\n"
            "        IntTailRoute::NiaLinearize,\n"
            "        IntTailRoute::IntBlastLadder,",
        ),
        (
            # Move one of the control arm's three deadline strings off the rung
            # it followed.  The A/B's `hand` arm stops being the pre-ADR-2106
            # behaviour, and the reason a user reads on an `unknown` changes.
            "the control arm's deadline checks are where they were",
            'Self::CasIdeal => Some("auto-dispatch timeout after exact bounded integer blast"),',
            'Self::CasIdeal => Some("auto-dispatch timeout after the CAS ideal refuter"),',
        ),
    ],
)


# --------------------------------------------------------------------------
# `nra-cad-attribution` -- the instrument that says WHY the exact real-polynomial
# decider declined, and the lever that lets its cell cap be A/B-ed (ADR-2110).
#
# Nothing here can change a verdict, which is exactly why it needs controls: an
# instrument that cannot be wrong is also one nobody notices going wrong. The
# `nra-real-root` rung reported ONE decline reason for every shape it refuses
# and that reason was in the trail of 78 of 83 QF_NRA files -- a field that
# distinguishes nothing reads the same as a field that is right.
#
# Each guard below has its own killer test, and the `note` pair is split across
# two tests for that reason: one test asserting both "a `Some` records nothing"
# and "first cause wins" would pass on either deletion whenever the other
# assertion fires first, leaving one of the two guards unmeasured.
# --------------------------------------------------------------------------

SUITES["nra-cad-attribution"] = (
    "crates/axeyum-solver/src/nra_real_root.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nra_real_root::tests"),
        "nra-cad-attribution",
    ),
    [
        (
            # Without the `is_none()` test `note` records on EVERY call, so the
            # first successful projection stamps a decline cause onto a decision
            # that went on to succeed -- and every attributed file reports
            # whatever the first `note` site happened to be.
            "a successful step records no decline cause",
            "    if value.is_none() {",
            "    if true {",
        ),
        (
            # Without first-wins the OUTERMOST `?` on the unwind path overwrites
            # the innermost cause, so `projection` degrades to whatever the
            # shallowest site names and the taxonomy collapses to one bucket.
            # ADR-2131 LENGTHENED this anchor. It was the bare
            # `if slot.get() == CadDecline::NotAttempted {`, which matched one
            # place until ADR-2131 added `record_clause_decline` -- a second
            # first-writer-wins slot with a byte-identical body -- and then
            # matched two, so the harness could not say which copy it mutated
            # and reported AMBIGUOUS ANCHOR rather than a result. The function
            # name above the body is what distinguishes them.
            "the innermost decline cause survives the unwind",
            "pub(crate) fn record_cad_decline(reason: CadDecline) {\n"
            "    CAD_DECLINE.with(|slot| {\n"
            "        if slot.get() == CadDecline::NotAttempted {",
            "pub(crate) fn record_cad_decline(reason: CadDecline) {\n"
            "    CAD_DECLINE.with(|slot| {\n"
            "        if true {",
        ),
        (
            # An A/B whose two arms carry the same value measures nothing and
            # reports 0 movement, which is indistinguishable from a real null.
            "the `wide` arm actually raises the cap",
            "        cell_cap: MAX_CAD_CELLS * 16,",
            "        cell_cap: MAX_CAD_CELLS,",
        ),
        (
            # ADR-2121's arm, same hazard one level along: an A/B whose two arms
            # carry the SAME `single_cell` value measures nothing and reports 0
            # movement, which reads exactly like a real null.
            "the `single-cell` arm actually turns the route on",
            '        arm: "single-cell",\n        cell_cap: MAX_CAD_CELLS,\n'
            "        single_cell: true,",
            '        arm: "single-cell",\n        cell_cap: MAX_CAD_CELLS,\n'
            "        single_cell: false,",
        ),
        (
            # Drop the arm from the PARSER's authority. Until ADR-2134 this
            # mutation removed an `else if` from a hand-written chain; the chain
            # is gone and `parse_cad_arm` now scans `CadPolicy::ALL`, so the
            # equivalent deletion is an entry of that list.
            #
            # It is retargeted from `single-cell` to `algebraic-witness` because
            # under the scanning parser the two are not equivalent: dropping
            # `single-cell` still resolves to a policy whose `arm` is
            # "single-cell" (the shipped default IS that policy), while dropping
            # `algebraic-witness` makes the TREATMENT silently become the
            # CONTROL -- `AXEYUM_NRA_CAD=algebraic-witness` falls through to
            # `CAD_DEFAULT`, which carries `algebraic_witness: false`. The A/B is
            # then one arm measured against itself, reporting 0 movement, with no
            # error anywhere. That is the hazard this guard exists for.
            "`AXEYUM_NRA_CAD=algebraic-witness` actually selects the new arm",
            "        Self::CLAUSE_LOOP,\n        Self::ALGEBRAIC_WITNESS,\n    ];",
            "        Self::CLAUSE_LOOP,\n    ];",
        ),
        (
            # ADR-2134's arm, the same hazard one level along: an arm whose
            # `algebraic_witness` field matches the control's measures nothing
            # and reports a null that reads exactly like a real one.
            "the `algebraic-witness` arm actually turns the acceptance on",
            '        arm: "algebraic-witness",\n        cell_cap: MAX_CAD_CELLS,\n'
            "        single_cell: true,\n        emit_unsat: true,\n"
            "        algebraic_witness: true,",
            '        arm: "algebraic-witness",\n        cell_cap: MAX_CAD_CELLS,\n'
            "        single_cell: true,\n        emit_unsat: true,\n"
            "        algebraic_witness: false,",
        ),
        (
            # The `single-cell-sat` arm exists to take the EXACT half of the
            # route and leave the sampled half behind. An arm that ran the route
            # and quietly kept its `unsat` would make the sat-only A/B a second
            # measurement of the full arm -- and would put a verdict justified by
            # a finite sample onto the default path, which is the one thing this
            # arm was created to avoid.
            "the `single-cell-sat` arm actually withholds `unsat`",
            '        arm: "single-cell-sat",\n        cell_cap: MAX_CAD_CELLS,\n'
            "        single_cell: true,\n        emit_unsat: false,",
            '        arm: "single-cell-sat",\n        cell_cap: MAX_CAD_CELLS,\n'
            "        single_cell: true,\n        emit_unsat: true,",
        ),
    ],
)


# `qinst-trigger-alternatives` -- ADR-2113's auto trigger-alternative selection.
#
# This lane's own first implementation had the containment filter INVERTED --
# it kept the CONTAINER and dropped the contained candidate, the opposite of
# z3's `filter_bigger_patterns` and of what its own comment claimed.  Nothing
# that looks at a VERDICT could have caught it: a worse trigger loses decisions,
# not soundness, and on a small fixture both patterns reach the refutation.  The
# test that fired asserts the surviving `TermId`.  These mutations are that
# episode turned into a standing control.
# --------------------------------------------------------------------------

SUITES["qinst-trigger-alternatives"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            # ONE filter: `cargo test` takes a single TESTNAME, and a second one
            # is `error: unexpected argument`, which the harness reports as
            # BASELINE DID NOT BUILD -- a whole suite unmeasurable for a reason
            # that has nothing to do with any mutation. The five tests share the
            # `trigger_alt_` prefix so one filter names exactly them.
            "qinst_egraph::tests::trigger_alt_",
        ),
        "qinst-trigger-alternatives",
    ),
    [
        (
            # The exact inversion this lane shipped and its own test caught.
            "the containment filter drops the CONTAINER, not the contained",
            ".any(|&other| other != candidate && is_proper_subterm(arena, candidate, other))",
            ".any(|&other| other != candidate && is_proper_subterm(arena, other, candidate))",
        ),
        (
            # Without the cap check the OFF arm stops being byte-for-byte the
            # shipped expression, which is the whole promise of the lever.
            "the shipped cap short-circuits to the single-group path",
            "    if cap <= 1 {",
            "    if cap <= 0 {",
        ),
        (
            # Order by arena insertion instead of by size: still deterministic,
            # still total, and no longer the references' smallest-first
            # preference -- so a test asserting only determinism survives it.
            "alternatives are ordered SMALLEST first, not by arena order",
            "    ranked.sort_by_key(|&term| (witness_size(arena, term), term));",
            "    ranked.sort_by_key(|&term| (0_usize, term));",
        ),
        (
            # `is_proper_subterm` must be PROPER: reflexive containment makes
            # every candidate contain itself and the filter deletes all of them.
            "`is_proper_subterm` is proper",
            "    if haystack == needle {\n        return false;\n    }",
            "    if haystack == needle {\n        return true;\n    }",
        ),
    ],
)



# --------------------------------------------------------------------------
# `qinst-positive-path` -- ADR-2120's positive-position registration rule and
# the replacement certificate that carries the activation literal.
#
# The inference under test is the one `rej_nocontext` exists to prevent:
# `A or (forall y. B(y))` does NOT entail `B(t)`, so a matched tuple may become
# only the CLAUSE `A or B(t)` -- the same clause z3 adds as `not q or
# body[x:=t]` (`qi_queue.cpp:274-289`) and cvc5 as `(=> q body)`
# (`instantiate.cpp:293`), with the residual context playing the part of the
# quantifier's SAT literal.
#
# Every mutation below removes ONE obligation of that inference, and each is a
# WRONG-`unsat` or an unchecked certificate rather than a lost decision. The
# suite is split one test per guard for exactly this reason: a mutation that
# kills a three-assertion test proves only that something in it fired.
# --------------------------------------------------------------------------

SUITES["qinst-positive-path"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "quantifier_positive_path",
        ),
        "qinst-positive-path",
    ),
    [
        (
            # THE activation-literal guard. Without the spine rebuild the
            # conclusion is the BARE INSTANCE `B(t)` and not `A or B(t)`, which
            # is unsound on exactly the shape this lane exists for.
            "the instance is rebuilt INTO its owner, so the clause carries the "
            "activation literal",
            "        rebuilt = axeyum_rewrite::build_app(arena, op, &args).ok()?;",
            "        let _ = axeyum_rewrite::build_app(arena, op, &args).ok()?;",
        ),
        (
            # `not` is ANTITONE. Without the flip a universal under a negation
            # -- an existential -- is replaced by an instance, which strengthens
            # the owner instead of weakening it.
            "`not` flips the polarity",
            "        Op::BoolNot => (arity == 1).then_some(!polarity),",
            "        Op::BoolNot => (arity == 1).then_some(polarity),",
        ),
        (
            # The checker's own arrival test. The producer never offers a
            # negative arrival, so this guard is reachable only from a
            # hand-built certificate -- which is why one exists.
            "the checker refuses ARRIVAL at a negative position",
            "    if !polarity {\n        return None;\n    }",
            "    if false {\n        return None;\n    }",
        ),
        (
            # A `None` `owner_derivation` is a CLAIM that the owner is asserted.
            # Without this the claim is taken at face value and any term can be
            # an owner.
            "a replacement's owner must be an assertion or carry its own "
            "derivation",
            "                if !self.assertions.contains(&certificate.owner) {",
            "                if false {",
        ),
        (
            # The recomputed conclusion must EQUAL the recorded one. Comparing
            # only that a conclusion exists accepts any certificate whose fields
            # happen to form a legal replacement of something else.
            "the recomputed conclusion must equal the recorded one",
            "        ) == Some(certificate.conclusion)",
            "        ) .is_some()",
        ),
    ],
)

# --------------------------------------------------------------------------
# `qinst-nested-activation` -- ADR-2149's nested-binder activation: the split
# of `inactive_dropped` by the first refusal on the registration's path, and
# the lever `AXEYUM_QINST_NESTED_ACTIVATION` that scans staged replacements
# before plain instances and stops a re-derived conclusion spending the
# positive-instance cap again (level 1), and stops the matcher walking
# quantifier bodies inside ground formulas (level 2).
#
# The soundness of every level is inherited from ADR-2120's producer/checker
# pair (`qinst-positive-path` above): a level only decides which duplicate
# registrations are NOT compiled and which non-ground terms are NOT matched.
# So the guards below are ATTRIBUTION and REACH guards, and each mutation
# either mislabels a drop (the census then names the wrong obstacle) or makes
# a raised level behave like the shipped one (the conversion then vanishes).
# --------------------------------------------------------------------------

SUITES["qinst-nested-activation"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "quant_nested_activation_2149",
        ),
        "qinst-nested-activation",
    ),
    [
        (
            # Entering a `forall` body is what loses tracking here; charging it
            # to the connective class would make the crossed-binder column of
            # the census read zero on every core.
            "crossing a binder is attributed to the binder",
            "            PathTracking::Polarity(_) => PathTracking::Lost(InertReason::CrossedBinder),",
            "            PathTracking::Polarity(_) => PathTracking::Lost(InertReason::Untracked),",
        ),
        (
            # First cause wins. Re-attributing a loss below a crossed binder
            # would name the binder on a path whose real obstacle is the
            # connective above it.
            "the first refusal on the path is the one attributed",
            "            lost @ PathTracking::Lost(_) => lost,",
            "            PathTracking::Lost(_) => PathTracking::Lost(InertReason::CrossedBinder),",
        ),
        (
            # The drop counter's split. Charging a crossed-binder drop to the
            # untracked class keeps `rej_nocontext` right and the split wrong.
            "a crossed-binder drop is charged to the crossed-binder class",
            "                        Some(InertReason::CrossedBinder) => {\n"
            "                            &mut batch.rejects.inactive_dropped_crossed\n"
            "                        }",
            "                        Some(InertReason::CrossedBinder) => {\n"
            "                            &mut batch.rejects.inactive_dropped_untracked\n"
            "                        }",
        ),
        (
            # Level 1's scan order. Scanning the instances first spends the
            # registration cap before the crossed-binder rescue is reached.
            "level 1 scans the staged replacements before the instances",
            "        let found = discovery.scan(arena, &staged, retained);\n"
            "        found + discovery.scan(arena, admitted, retained)\n"
            "    } else {",
            "        let found = discovery.scan(arena, admitted, retained);\n"
            "        found + discovery.scan(arena, &staged, retained)\n"
            "    } else {",
        ),
        (
            # Level 1's budget rule. Counting a re-derived conclusion again
            # spends MAX_POSITIVE_INSTANCES on duplicates.
            "a re-derived conclusion does not spend the positive-instance cap again",
            "            if fresh || nested_activation_level() == 0 {",
            "            if true {",
        ),
        (
            # Level 2's ingestion rule. Walking the body of a quantifier inside
            # a ground formula hands the matcher non-ground terms.
            "level 2 adds a quantifier as an opaque leaf",
            "            } if self.opaque_binders => {",
            "            } if false => {",
        ),
    ],
)

# --------------------------------------------------------------------------
# `int-blast-width-floor` (ADR-2112) -- the ladder's admissible-width floor.
#
# The floor skips int-blast rungs whose width cannot hold the query's own
# largest integer literal.  It is a COMPLETENESS lever sitting directly on top
# of a soundness property it does not own: a bounded-width bit-vector `unsat`
# is degraded to `Unknown` in `lia.rs`, and a `sat` model is replayed against
# the exact integers.  So the guards have to separate three things the compiler
# cannot:
#
#   1. the floor is the width the literals actually need -- not one narrower
#      (which would let a rung WRAP a literal) and not one wider (which would
#      skip an admissible rung);
#   2. the filter removes only inadmissible rungs, and only from the ladder;
#   3. when NO rung is admissible the last one is still handed back, so the
#      `Unknown` a caller reads is produced by the code that produces it today
#      rather than reconstructed -- ADR-1980's rule.
#
# Each mutation below kills exactly one of those, which is the point: a
# soundness guard that dies alongside every other guard is not isolating
# anything.  The third mutation is deliberately subtle -- it keeps every
# EXPECTED floor value in the suite correct and breaks only the TIGHTNESS half
# of the soundness test, on a literal whose minimal signed width is odd.
# --------------------------------------------------------------------------

SUITES["int-blast-width-floor"] = (
    "crates/axeyum-solver/src/auto.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "--",
            "the_floor_is_the_width",
            "the_floor_removes_only",
            "a_narrow_width_cannot",
            "a_literal_no_width_can_hold",
        ),
        "int-blast-width-floor",
    ),
    [
        (
            # Drop the retained last rung.  The ladder then gets an EMPTY width
            # sequence and returns its manufactured placeholder instead of the
            # refusal that actually applies, so a blocker census reading
            # `int-blast-ladder`'s detail starts reading a different string.
            # Only the no-admissible-width test reaches this branch: every other
            # fixture has a floor the ladder can satisfy.
            "a query no width can hold still leaves the ladder a rung",
            "    let Some(floor) = ladder_admissible_width_floor(arena, assertions) else {\n"
            "        return vec![widths[widths.len() - 1]];\n"
            "    };",
            "    let Some(floor) = ladder_admissible_width_floor(arena, assertions) else {\n"
            "        return Vec::new();\n"
            "    };",
            ),
        (
            # Invert the filter.  The floor now keeps exactly the rungs that
            # CANNOT hold the query's literals and drops the ones that can --
            # the lever becomes a guarantee of failure rather than a skip.  The
            # no-admissible-width test never reaches the filter (its floor is
            # `None`) and the two floor-VALUE tests do not call it at all.
            "the filter keeps the admissible rungs, not the inadmissible ones",
            "    let kept: Vec<u32> = widths.iter().copied().filter(|&w| w >= floor).collect();",
            "    let kept: Vec<u32> = widths.iter().copied().filter(|&w| w <= floor).collect();",
        ),
        (
            # Step the width search by two.  Every floor this suite asserts by
            # VALUE is even (32 for `2^30 + 1`, 4 for the small control), so
            # both floor-value guards still pass and so does the retained-rung
            # guard.  What breaks is the soundness test's TIGHTNESS half on
            # `-1073741823`, whose minimal signed width is 31: the search steps
            # over 31 and reports 32, which is one bit wider than the literal
            # needs -- so an admissible rung would be skipped.  A floor that is
            # too wide loses completeness silently, which is exactly the failure
            # the tightness assertion exists to catch.
            "the floor is the width the literal needs, not the next one up",
            "                    width += 1;\n"
            "                    if width > axeyum_rewrite::MAX_INT_BLAST_WIDTH {",
            "                    width += 2;\n"
            "                    if width > axeyum_rewrite::MAX_INT_BLAST_WIDTH {",
        ),
    ],
)


# `nra-single-cell-delineability` -- the one guard ADR-2121's soundness rests on.
#
# `nra_single_cell::project_level` applies McCallum's projection operator, which
# is valid over a cell only when no eliminated polynomial is NULLIFIED on it.
# The route checks that at the sample and declines; the projection is also
# widened to carry EVERY coefficient in the eliminated variable, so
# non-nullification at one point plus sign-invariance of the coefficients gives
# it on the whole cell.
#
# The mutation deletes the check. Note what it does NOT do: the fixture's system
# is unsatisfiable either way, and the route still reaches `unsat` through a
# refined arrangement, so a test asserting the VERDICT passes on the mutant. The
# named fixture asserts the recorded CAUSE, which is the only observable that
# distinguishes "the guard stopped this" from "something else did". That is why
# the test is written the way it is, and why exactly one test dies.
# --------------------------------------------------------------------------

SUITES["nra-single-cell-delineability"] = (
    "crates/axeyum-solver/src/nra_single_cell.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nra_single_cell::tests"),
        "nra-single-cell-delineability",
    ),
    [
        (
            # Without the nullification check the route projects through a point
            # where the polynomial has no roots to delineate, so the learned cell
            # is derived from a projection whose theorem does not apply there.
            "a nullified polynomial stops the projection",
            "        if is_nullified_at(p, elim, sample) {",
            "        if false {",
        ),
        (
            # Ignore the arm's instruction and emit the refutation anyway. On the
            # `single-cell-sat` default that is a verdict justified by a sampling
            # delineability check reaching the shipped path -- silently, because
            # the verdict is CORRECT on every fixture and only its JUSTIFICATION
            # changed. Nothing that looks at a verdict alone could catch it.
            "the withholding arm does not emit the refutation it reached",
            "            if !emit_unsat {",
            "            if false {",
        ),
    ],
)


# `nra-single-cell-certificate` -- the checker that gates every `unsat`.
#
# `nra_cell_cert::check_delineability` is the sampling half of the certificate
# check: at further interior points of a `Deeper` cell, every boundary
# polynomial of the sub-covering must keep the same distinct-real-root count. A
# projection that OMITS a polynomial, or is skipped entirely, makes the learned
# cell too wide, and a too-wide cell crosses a root-count change -- which is the
# only thing this check can see and the only thing it needs to.
#
# Two mutations, one test each, and they are separated on purpose: a single test
# asserting both "the probe compares" and "an unrunnable probe is a rejection"
# would pass on either deletion whenever the other assertion fired first.
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# `nra-cell-exact-delineability` -- the EXACT check that replaced the sample.
#
# ADR-2121 shipped the single-cell route's `unsat` half OFF for one reason: the
# checker's delineability test was SAMPLING, and sampling can falsify
# delineability but never establish it. ADR-2126 replaced it with
# `nra_cell_cert::check_delineability_exact`, whose first and strongest
# condition is that each boundary polynomial's LEADING coefficient in the next
# variable has no root strictly inside the cell. That one condition does two
# jobs: the degree cannot drop across the cell (no root escapes to infinity) and
# no polynomial can be nullified on it.
#
# The mutation makes that condition accept everything. Note what makes the
# fixture non-vacuous: the cell it uses is one the SAMPLING check ACCEPTS --
# `t*y - 1` loses its root only at the single point `t = 0`, and no probe lands
# there -- so the surviving sampling cross-check does NOT rescue it, and the
# named test is the only thing standing between the checker and a non-delineable
# cell. A verdict-only test would pass on the mutant.
#
# The anchor is the `if`, not the `vanishes_inside` call, and the call is bound
# to a local for exactly that reason. Mutating the CALL away would also stop
# `delineability_exact_tests` counting, killing the separate fixture that asserts
# the exact check RAN -- two tests for one guard, which says the suite is coarse
# rather than that the guard is covered. Acting on the answer and performing the
# test are different lines so they have different killers.
# --------------------------------------------------------------------------

SUITES["nra-cell-exact-delineability"] = (
    "crates/axeyum-solver/src/nra_cell_cert.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nra_cell_cert::tests"),
        "nra-cell-exact-delineability",
    ),
    [
        (
            # Accept a cell across which the degree in the next variable drops.
            # The arrangement above the cell is then not the one the
            # sub-covering was built from, and the refutation generalises from
            # its witness to points it does not cover.
            "the exact check refuses a leading coefficient that vanishes inside the cell",
            "        if degree_drops {",
            "        if false {",
        ),
    ],
)

# --------------------------------------------------------------------------
# `nra-cell-exact-clause-loop` -- the loop must SAY it reached a refutation.
#
# `nra_clause_loop` withholds every `unsat`, so the only observable that
# distinguishes "the Boolean abstraction was refuted and this arm does not emit
# it" from "the loop ran out of budget" is the recorded CAUSE. That distinction
# is load-bearing twice over: it is what a later lane reads to size the
# certified-`unsat` work, and it is the difference between `clause-loop`'s
# decline being a capability statement and being a shrug. ADR-2110 exists
# because a bundled cause is an upper bound on each of its members and a
# measurement of none.
#
# The mutation reports the refutation as a budget exhaustion. Every verdict is
# unchanged -- the arm answers nothing either way -- so nothing that reads a
# verdict could notice.
# --------------------------------------------------------------------------

# ADR-2131 REPLACED the entry that used to be here. It mutated
# `record_cad_decline(CadDecline::ClauseLoopUnsatUncertified)` -- the cause that
# meant "the loop refuted the abstraction and no checker exists for that". The
# checker now exists, the cause is gone, and the anchor with it. An anchor that
# matches nothing reports NOT APPLIED, which is not a result; leaving it would
# have quietly subtracted one mutation from the coverage count.
#
# What replaces it is two mutations against the thing that took the cause's
# place: the certificate. Each removes ONE guard, and the fixtures that die are
# named in the label so a reader can check the harness against the suite.

SUITES["nra-clause-loop-certified-unsat"] = (
    "crates/axeyum-solver/src/nra_clause_loop.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "nra_clause_cert_2131",
        ),
        "nra-clause-loop-certified-unsat",
    ),
    [
        (
            # The whole gate: emit `unsat` without running the checker. Every
            # rejection fixture in the suite dies, which is the point -- this is
            # the one mutation that must not be survivable by anything, because
            # surviving it would mean the route's `unsat` does not depend on its
            # certificate at all.
            "`unsat` is emitted only when the certificate CHECKER accepts",
            "    match check_clause_refutation(arena, assertions, &cert) {\n"
            "        Ok(stats) => {",
            "    match Ok::<_, crate::nra_clause_cert::ClauseCheckFailure>(\n"
            "        crate::nra_clause_cert::ClauseCheckStats::default(),\n"
            "    ) {\n"
            "        Ok(stats) => {",
        ),
    ],
)

SUITES["nra-clause-loop-certificate"] = (
    "crates/axeyum-solver/src/nra_clause_cert.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "nra_clause_cert_2131",
        ),
        "nra-clause-loop-certificate",
    ),
    [
        (
            # THE RESOLUTION STEP. Accept any DRAT proof. The theory lemmas are
            # still each checked against their covering and the abstraction is
            # still walked, so the only thing lost is the proof that the clause
            # set is unsatisfiable -- which is exactly the obligation ADR-2126
            # named third. Kills `a_truncated_drat_proof_is_refused`.
            "the DRAT refutation of the derived clause set is CHECKED",
            "    match check_drat(&formula, cert.drat()) {\n"
            "        Ok(true) => Ok(stats),",
            "    match Ok::<bool, axeyum_cnf::DratError>(true) {\n"
            "        Ok(true) => Ok(stats),",
        ),
        (
            # THE CITED-ATOM GUARD. A blocking clause is over the atoms the
            # covering CITED, which is sound only if every cell really is closed
            # by one of them. Without this walk the clause can claim more than
            # the covering proves and nothing notices, because the clause set is
            # well formed and the DRAT proof still checks. Kills
            # `a_mutated_cell_is_refused`.
            "a covering may not close a cell with an atom its clause omits",
            "    walk_cited(lemma.refutation().root(), &cited, &mut outside);",
            "    let _ = walk_cited;",
        ),
    ],
)

SUITES["nra-single-cell-certificate"] = (
    "crates/axeyum-solver/src/nra_cell_cert.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "nra_cell_cert::tests"),
        "nra-single-cell-certificate",
    ),
    [
        (
            # Stop comparing the probe against the witness. The checker then
            # ACCEPTS a covering whose cells span a delineability boundary --
            # which is precisely the wrong-`unsat` this whole module exists to
            # refuse -- while still counting the probes it made, so a test that
            # only read `delineability_probes` would not notice.
            "the delineability probe compares the root counts it collected",
            "            if at_probe != at_witness {",
            "            if false {",
        ),
        (
            # Turn a cell the certificate itself marks undecided into an accepted
            # one. A producer that gave up mid-covering could then have its
            # partial refutation accepted as a complete one.
            "a cell the certificate admits it did not decide is rejected",
            "            CellReason::Undecided => {\n"
            "                return Err(CellCheckFailure::UndecidedCell { level, cell: idx });\n"
            "            }",
            "            CellReason::Undecided => {}",
        ),
    ],
)


# ADR-2124. The retained CDCL(T) ground session, and the four guards that make
# hosting an arithmetic ground set in it sound rather than merely faster.
#
# The filter is `ground_session`, so the measured suite is this lane's own four
# fixtures and the kill counts below are against that denominator. A mutation
# that a wider sweep would also catch is not less killed for it; the point of
# the narrow filter is that "exactly one died" names WHICH one.
SUITES["qinst-ground-session"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "ground_session"),
        "qinst-ground-session",
    ),
    [
        (
            # Route an abstracted comparison to the THEORY. `EufTheory::
            # add_atom_at_root` rejects it, `ensure_atom` returns `None`, and
            # the session disables itself -- the exact refusal this lane
            # removes, reintroduced one level down where no verdict changes and
            # only the accelerator is lost.
            "an abstracted atom never reaches the EUF theory",
            "        if online_opaque_clause_atom(arena, atom_term) {\n            return self.ensure_opaque_variable(atom_term);\n        }",
            "        if false {\n            return self.ensure_opaque_variable(atom_term);\n        }",
        ),
        (
            # Allocate a FRESH variable per occurrence. Still sound -- two free
            # variables are weaker than one -- but the abstraction becomes
            # vacuous, and a session that cannot relate two occurrences of one
            # comparison cannot refute anything that needs them to agree.
            "one variable per abstracted term, reused across occurrences",
            "        if let Some(&variable) = self.opaque_variables.get(&atom_term) {\n            return Some(variable);\n        }\n        if self.solver.variable_count() >= self.limits.variables {",
            "        if self.solver.variable_count() >= self.limits.variables {",
        ),
        (
            # Keep the atom-free session. It is a pure Boolean skeleton that
            # refutes nothing the cold route's own skeleton would not -- and
            # because an existing session SUPPRESSES the interleaved cold check,
            # keeping it trades a real check for a vacuous one.
            "a session with no theory atom is declined, not kept",
            "        if abstracts && atom_terms.is_empty() {\n            return None;\n        }",
            "        if false {\n            return None;\n        }",
        ),
        (
            # Stop abstracting. Level 1 collapses onto level 0 and the session
            # refuses every arithmetic ground set again.
            "level 1 actually turns the abstraction on",
            "            .with_opaque_bool_atoms(abstracts);",
            "            .with_opaque_bool_atoms(false);",
        ),
    ],
)


# ADR-2130 -- the quantifier session HOSTS the arithmetic theory.
#
# Every guard below is aimed at a WRONG ANSWER or at an inert lever, not at a
# stylistic preference. The arithmetic sub-theory is the first thing in this
# session that can REFUTE, so it is the first thing that can refute something
# true.
SUITES["qinst-session-arith"] = (
    "crates/axeyum-solver/src/qinst_session_theory.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--lib",
            "qinst_session_theory",
        ),
        "qinst-session-arith",
    ),
    [
        (
            # THE SOUNDNESS GUARD. An arithmetic bound asserted under a decision
            # must be gone once that decision is backjumped over. There is no
            # bound trail to unwind -- `IntSimplexEngine::sync` re-derives the
            # imposed bounds from the live assignment set on every check -- so
            # the retraction IS this forwarded `pop` unassigning the atom.
            # Without it a branch the search abandoned keeps constraining the
            # theory and the next check refutes a set nobody asserted.
            "pop forwards to the arithmetic sub-theory, retracting its bounds",
            "    fn pop(&mut self) {\n        self.euf.pop();\n        if let Some(lia) = self.lia.as_mut() {\n            lia.pop();\n        }\n    }",
            "    fn pop(&mut self) {\n        self.euf.pop();\n    }",
        ),
        (
            # Drop the arithmetic half of `assert`. The theory stops refuting
            # through arithmetic entirely -- level 1's behaviour wearing level
            # 2's name. Not a wrong answer, but an INERT lever, which is the
            # failure mode the engagement probe exists to catch and which a
            # verdict-only A/B would have reported as "hosting does not help".
            "assert reaches the arithmetic sub-theory at all",
            "            lia.assert(atom, value)?;",
            "            let _ = (lia, atom, value);",
        ),
        (
            # Skip the root-assignment replay on a rebuild. The rebuilt theory
            # forgets every root-level bound, so a refutation available before
            # an instance landed is silently unavailable after it.
            "a rebuild replays the root assignments into the replacement",
            "        for &(atom, value) in &root_assignments {",
            "        for &(atom, value) in &root_assignments[..0] {",
        ),
        (
            # Host the equality atoms too. An integer equality already reaches
            # the theory as an EUF atom, so pulling it out of the abstraction
            # here is a SECOND route to the same atom.
            "only order atoms are pulled back from the abstraction",
            "            op: Op::IntLt | Op::IntLe | Op::IntGt | Op::IntGe,",
            "            op: Op::IntLt | Op::IntLe | Op::IntGt | Op::IntGe | Op::Eq,",
        ),
        (
            # Report the driver-registered atoms through `take_new_atoms`. The
            # core then appends a SECOND SAT variable for an atom that already
            # has one and every later atom index is off by one -- a silent
            # misattribution of asserted literals, not a crash.
            "take_new_atoms stays zero on the driver-registered route",
            "    fn take_new_atoms(&mut self) -> usize {\n        0\n    }",
            "    fn take_new_atoms(&mut self) -> usize {\n        self.lia_pending\n    }",
        ),
    ],
)


# ADR-2130 -- the certificate ADR-2124 repaired and left covered by NOTHING.
#
# ADR-2124 section 8 measured its own gap: it removed this exact collection and
# ran the whole `quant_instance_set_cert::` surface against the mutant, and 9
# tests ran and SURVIVED. So the repair's presence in a diff was the only thing
# keeping it there.
#
# `quant_session_arith_certificate` is what notices now. It is a SOURCE
# invariant, not a behavioural fixture, and ADR-2130 section 8 says so plainly:
# reaching `CandidateFixpointStep::Refuted` needs the candidate-equality
# fixpoint to produce a session `Unsat` on a query small enough to be a fixture,
# and neither lane found one.
SUITES["qinst-refuted-certificate"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "quant_session_arith_certificate",
        ),
        "qinst-refuted-certificate",
    ),
    [
        (
            "the fixpoint refutation exit collects an instance-set certificate",
            "                    // which is why the gap had to close with it.\n                    *certificate =\n                        collect_ground_derivations(arena, anchor, &ground, &ground_derivations);",
            "                    // which is why the gap had to close with it.",
        ),
    ],
)


# ADR-2124, the mutation that SURVIVED and what its survival measured.
#
# `add_checked_batch`'s `unwind_to_root()` was expected to be the stale-clause
# guard -- insert a permanent clause while the previous solve's decisions are
# still on the trail and a fact holding only under those decisions is recorded
# at level 0, surviving the next backjump. Removing it killed NOTHING in the
# `ground_session` fixtures, and the reason is that the hazard has no mechanism
# at this layer: `NativeIncrementalCdcl::add_clause`
# (`crates/axeyum-cnf/src/proof_sat/incremental.rs:486`) calls `between_solves()`
# ITSELF, unconditionally, before touching the database. A clause is always
# registered into an unassigned solver whether or not the caller asked.
#
# What the session's own call is for is stated in that method's doc comment
# (`incremental.rs:515-520`) and it is LIVENESS, not soundness: it closes the
# previous solve's theory epoch, so `EufTheory::add_atom_at_root` -- reached from
# `ensure_atom` BEFORE the batch's first `add_clause` -- will accept a
# registration instead of refusing it. This suite measures that, on a fixture
# whose batch registers a real EUF atom. The `ground_session` fixtures cannot:
# their instances abstract to opaque variables, which need no theory epoch.
SUITES["qinst-online-session-epoch"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "instance_provenance"),
        "qinst-online-session-epoch",
    ),
    [
        (
            "the batch closes the previous solve's theory epoch before registering an atom",
            "        self.solver.unwind_to_root();\n        for &term in terms {",
            "        for &term in terms {",
        ),
    ],
)


# ADR-2124, the certificate the session route did not collect.
#
# `CandidateFixpointStep::Refuted` returned `Ok(CheckResult::Unsat)` with NO
# `*certificate`, while the two cold-check exits beside it both collect one from
# the same `(anchor, ground, ground_derivations)` triple. This suite asks the
# only question that matters about the repair: is there ANY test in the
# instance-set certificate surface that notices when it is taken away again?
#
# If the answer is SURVIVED, that is the finding and it is recorded rather than
# papered over: the repair is correct by construction (that exit is reached only
# through `replay_online_refutation`, so the derivations describe exactly the
# refutation the cold route just re-established) but it is NOT covered, and
# nobody should read its presence in the diff as evidence that a later change
# could not silently undo it.
SUITES["qinst-session-refutation-certificate"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "quant_instance_set_cert::"),
        "qinst-session-refutation-certificate",
    ),
    [
        (
            "a refutation reached through the retained session still carries its instance set",
            "                    // which is why the gap had to close with it.\n                    *certificate =\n                        collect_ground_derivations(arena, anchor, &ground, &ground_derivations);\n                    return Ok(CheckResult::Unsat);",
            "                    // which is why the gap had to close with it.\n                    return Ok(CheckResult::Unsat);",
        ),
    ],
)


# --------------------------------------------------------------------------
# `quant-generation-ladder` -- ADR-2133's generation ladder on the quantifier
# loop's final refutation check.
#
# The lever is strictly additive: every layer is a SUBSET of the conjunction
# the unchanged full check already takes, so a layer's `unsat` refutes the
# whole set and a layer's non-`unsat` is discarded rather than believed. There
# is therefore no `sat` path to claim a wrong verdict on, and the brief's
# suggested soundness-negative -- "a `sat` claimed before the lazy queue
# drains" -- has no analogue. The failure mode this lever really has is the
# first mutation below: a ladder that refuses to fall through swallows the full
# check and turns an `unsat` into an `unknown`.
#
# The second mutation is on the generation bookkeeping the ladder rests on:
# a layer that admits terms ABOVE its own generation is still sound (it is all
# still a subset of `ground`) but destroys the ladder's reason to exist, and
# nothing else in the suite would notice.
# --------------------------------------------------------------------------

SUITES["quant-generation-ladder"] = (
    "crates/axeyum-solver/src/qinst_egraph.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "generation_ladder"),
        "quant-generation-ladder",
    ),
    [
        (
            "a ladder that refutes nothing must FALL THROUGH to the full check",
            "    Ok(None)\n}",
            "    Ok(Some(CheckResult::Unknown(UnknownReason {\n"
            "        kind: UnknownKind::Incomplete,\n"
            "        detail: String::new(),\n"
            "    })))\n}",
        ),
        (
            "a layer admits only terms at or below its OWN generation",
            "            .filter(|&term| generations.generation(term) <= layer)",
            "            .filter(|&term| generations.generation(term) <= layer + 1)",
        ),
    ],
)



# --------------------------------------------------------------------------
# ADR-2134 — the algebraic witness, and the sign that was read from two samples.
#
# `RealAlgebraic::sign_at` decided a polynomial's sign at an algebraic point by
# comparing that polynomial's values at the two ENDPOINTS of the isolating
# bracket. Two point samples are not an enclosure of a range: `q` may have an
# EVEN number of roots strictly inside and dip through the opposite sign between
# them, exactly where the algebraic point may lie. For `α = √2` bracketed by
# `(1, 2)` and `q = 25x² − 70x + 48 = (5x − 6)(5x − 8)`, `q(1) = 3 > 0` and
# `q(2) = 8 > 0` while `q(√2) ≈ −0.995 < 0` — a wrong sign in the trusted
# evaluation path.
#
# A NOTE ON WHAT IS *NOT* REGISTERED HERE, because the absence is a finding.
# The obvious mutant is "stop refining at a fixed width instead of counting
# roots". It does not work, and the reason it does not work is the reason the
# fix is a root count: a width threshold is ANDed with the endpoint-agreement
# test, so it is strictly STRONGER than the defect and the fixtures still pass.
# It would be registered as SURVIVED and read as "the guard is not load-bearing",
# which is the opposite of true. The defect is not an interval that is too wide;
# it is two samples read as an enclosure at ANY width, so the mutation that
# isolates it is the removal of the root count itself.
# --------------------------------------------------------------------------

SUITES["nra-algebraic-witness-sign"] = (
    "crates/axeyum-ir/src/real_algebraic.rs",
    Cargo(
        ("-p", "axeyum-ir", "--lib", "real_algebraic"),
        "nra-algebraic-witness-sign",
    ),
    [
        (
            # THE DEFECT ITSELF: accept the endpoint read with no exact side
            # condition, which is what the code did before ADR-2134.
            "agreeing endpoint signs are not an enclosure of the range",
            "            if slo == shi\n                && slo != Sign::Zero\n                && counter\n                    .as_ref()\n                    .and_then(|c| c.no_root_in_open(&probe.inner.lo, &probe.inner.hi))\n                    == Some(true)\n            {",
            "            if slo == shi && slo != Sign::Zero {",
        ),
    ],
)


# --------------------------------------------------------------------------
# ADR-2134 — the root object, which is the only exact way to NAME an irrational
# model value.
#
# `(root-obj p k)` denotes a value only if `p` and `k` agree on what "the k-th
# root" means, and only if two stored forms of the same number produce the same
# pair. Both halves are guards, and both are deleted separately below.
# --------------------------------------------------------------------------

SUITES["nra-algebraic-witness-root-object"] = (
    "crates/axeyum-ir/src/poly_big.rs",
    Cargo(
        ("-p", "axeyum-ir", "--lib", "real_algebraic"),
        "nra-algebraic-witness-root-object",
    ),
    [
        (
            # Sturm counts roots in the HALF-OPEN `(lo, hi]`, so the index is
            # one-based only after the count of roots strictly BELOW is taken.
            # Dropping the `+ 1` makes `+√2` the first root of `x² − 2` rather
            # than the second, i.e. it names `−√2`.
            "the root index is one-based over the roots strictly below",
            "    Some((sf_int, below.checked_add(1)?))",
            "    Some((sf_int, below.max(1)))",
        ),
        (
            # `x² − 2` and `2x² − 4` are both legitimate stored forms of `√2`.
            # Without content normalisation they print differently, and
            # determinism is a public API promise on a line of model output.
            "content must be divided out so equal values name themselves alike",
            "        let q = c / &content;\n        out.push(if negate { -q } else { q });",
            "        let q = c.clone();\n        out.push(if negate { -q } else { q });",
        ),
        (
            # `−x² + 2` has the same roots as `x² − 2`, but a negative leading
            # coefficient reverses nothing about the roots and must not survive
            # into the printed name.
            "a negative leading coefficient must be normalised away",
            "    let negate = p[n - 1] < BigInt::from(0);",
            "    let negate = false;",
        ),
    ],
)


# --------------------------------------------------------------------------
# ADR-2134 — the printed spelling of a root object.
#
# The text follows z3's `display_smt2`
# (`references/z3/src/math/polynomial/upolynomial.cpp:1195-1236`) term for term,
# because it has to be the text an SMT-LIB reader already accepts. Each mutation
# below breaks one rule of that printer.
# --------------------------------------------------------------------------

SUITES["nra-algebraic-witness-printer"] = (
    "crates/axeyum-solver/src/smtlib.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--lib",
            "root_object_printing",
        ),
        "nra-algebraic-witness-printer",
    ),
    [
        (
            # SMT-LIB has no negative numeral; `-2` is a lexing error where
            # `(- 2)` is the term. A printer that emits the first produces a
            # model line no reader accepts.
            "a negative coefficient is `(- n)`, never a bare minus",
            '            format!("(- {})", -n.clone())',
            '            format!("{}", n.clone())',
        ),
        (
            # Descending degree is the reference printer's order. Ascending
            # reads as a different polynomial to anything comparing text.
            "monomials are printed in DESCENDING degree",
            "            for &i in nonzero.iter().rev() {",
            "            for &i in nonzero.iter() {",
        ),
        (
            # `x^1` is bare `x`. `(^ x 1)` is not what the reference emits and
            # not what a comparison against it will accept.
            "degree one is bare `x`, not `(^ x 1)`",
            '        if k == 1 {\n            "x".to_owned()\n        } else {',
            '        if false {\n            "x".to_owned()\n        } else {',
        ),
    ],
)


# --------------------------------------------------------------------------
# Property-test box audit (2026-09-16, lane ax-proptest, improvement-list item
# 5). The ADR-2134 incident generalized: a generator whose box cannot reach the
# class of counterexample the property's negation needs is green over the
# defect it exists to catch. Each suite below pairs a generator that was made
# able to reach such a class with a mutant the OLD generator could not see.
#
# The recurring mechanism, found in six crates: a raw MMIX LCG state read at
# its low bits. Bit `k` of `state = state * a + c mod 2^64` (a, c odd) has
# period `2^(k+1)`, so `state & 1` alternates on every draw and two
# consecutive `below(2)` draws are anti-correlated with certainty. Any binary
# decision made at a fixed draw stride is therefore CONSTANT, not random.
#
# `check_qf_bv_faithfulness` is production code (its seed is part of the
# certificate). Its sampler took two draws per bit-vector symbol, so the first
# draw of every symbol landed on an even state and bit 0 of every symbol was
# 0 on every sample at every seed. A defect confined to bit 0 of the lowering
# was invisible to it. The first mutation reverts the fix (the SplitMix64
# finalizer) and must kill exactly the probe that consumes the shipped
# stream; the second plants a bit-0-only defect in the adder and must be
# caught by the checker's own integration test, which the old sampler could
# not do (the class needs two odd operands).
# --------------------------------------------------------------------------

SUITES["proptest-box-faithfulness-sampler"] = (
    "crates/axeyum-solver/src/faithfulness.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--lib", "faithfulness"),
        "proptest-box-faithfulness-sampler",
    ),
    [
        (
            # THE DEFECT ITSELF: hand out the raw LCG state, whose low bits
            # are locked to the draw parity.
            "the sample stream must mix the LCG state before handing it out",
            "        let z = (state ^ (state >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        state",
        ),
    ],
)

# The ratchet that stops the 72nd copy of the idiom: every raw-state return
# site is pinned with its count, and the count can only go down. Each guard
# below is deleted on its own and must kill exactly its own control.

SUITES["lcg-raw-state"] = (
    "scripts/check-lcg-raw-state.py",
    "scripts.tests.test_check_lcg_raw_state",
    [
        (
            "a raw-state site in an unpinned file is a finding",
            "        if rel not in baseline:",
            "        if False:",
        ),
        (
            "a pinned file whose site count grew is a finding",
            "        elif n > baseline[rel]:",
            "        elif False:",
        ),
        (
            "a baseline entry the tree no longer needs is a finding",
            "        if n < baseline[rel]:",
            "        if False:",
        ),
        (
            "scanning zero Rust files is a wrong path, not a clean tree",
            "    if scanned == 0:",
            "    if False:",
        ),
        (
            "the free-function shape `*state` is a site too",
            r"|\*?state|\*?s|\*?st|\*?x|\*?seed|\*?rng)\s*$",
            r"|state|\*?s|\*?st|\*?x|\*?seed|\*?rng)\s*$",
        ),
    ],
)

# `axeyum-ir/src/wide.rs`'s test generator advanced the LCG twice per 128-bit
# draw and masked the LOW bits: at width 1 all 200 pairs were `(0, 0)`, at
# width 2 all 200 were `(2, 0)`. The fix mixes the output and adds a seed
# class of degenerate pairs (both zero, both ones, `INT_MIN / -1`, `x / 0`)
# ahead of the random draws in every width. The first mutation reverts the
# mixer and must kill exactly the population probe; the second deletes the
# negative-dividend branch of division by zero, which the seed class reaches
# at every width (the old random draw produced a zero divisor 0 times in 300
# at every width >= 13, and only with a locked dividend below that).

SUITES["proptest-box-wide-generator"] = (
    "crates/axeyum-ir/src/wide.rs",
    Cargo(("-p", "axeyum-ir", "--lib", "wide::tests"), "proptest-box-wide-generator"),
    [
        (
            "the test generator must mix the LCG state before masking it",
            "            let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n            let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n            z ^ (z >> 31)",
            "            self.0",
        ),
        (
            "bvsdiv by zero of a negative dividend is 1, not all-ones",
            "            return if self.is_negative() {\n                Self::from_u128(1, self.width)\n            } else {\n                Self::ones(self.width)\n            };",
            "            return Self::ones(self.width);",
        ),
    ],
)

# `inprocess_proof_path.rs`'s corpus doc named "an empty clause" among its
# degenerate shapes for the corpus's whole life; the corpus had none (a unit
# contradiction is two units). The member now exists and the probe derives
# the shapes from the corpus rather than from a name list. The mutation keeps
# the member UNSAT and level-zero-refutable (so the pinned refutation counts
# and the self-refuting exclusion still hold) but removes the empty clause
# itself, which only the probe can see.

SUITES["proptest-box-inprocess-empty-clause"] = (
    "crates/axeyum-cnf/tests/inprocess_proof_path.rs",
    Cargo(
        ("-p", "axeyum-cnf", "--test", "inprocess_proof_path"),
        "proptest-box-cnf",
    ),
    [
        (
            "the corpus must carry an empty input clause, as its doc claims",
            "            formula(2, vec![vec![pos(0), pos(1)], vec![], vec![neg(1)]]),",
            "            formula(2, vec![vec![pos(0), pos(1)], vec![neg(0)], vec![neg(1)]]),",
        ),
    ],
)

SUITES["proptest-box-faithfulness-lsb-defect"] = (
    "crates/axeyum-bv/src/lib.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "faithfulness"),
        "proptest-box-faithfulness-lsb-defect",
    ),
    [
        (
            # A lowering defect confined to bit 0: the carry out of the least
            # significant full adder is dropped. Visible only when BOTH
            # operands are odd, which the pre-fix sampler never produced.
            "the carry out of bit 0 must be generated like every other carry",
            "            let carry_from_pair = self.aig.and(lhs, rhs);",
            "            let carry_from_pair = if index == 0 {\n                AigLit::FALSE\n            } else {\n                self.aig.and(lhs, rhs)\n            };",
        ),
    ],
)


# ---- helper g1: generator-mix reverts, one probe each ----

# crates/axeyum-cnf/src/vivify.rs -- reverting the finalizer makes every random
# clause single-polarity (no mixed-polarity / implication clause reachable).
SUITES["proptest-box-cnf-vivify-lib"] = (
    "crates/axeyum-cnf/src/vivify.rs",
    Cargo(
        ("-p", "axeyum-cnf", "--lib", "vivify::tests::the_generator_reaches"),
        "proptest-box-cnf",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (*state ^ (*state >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        *state",
        ),
    ],
)

# crates/axeyum-cnf/tests/vivify.rs -- reverting the finalizer makes every random
# clause single-polarity (no mixed-polarity / implication clause reachable).
SUITES["proptest-box-cnf-vivify-suite"] = (
    "crates/axeyum-cnf/tests/vivify.rs",
    Cargo(
        ("-p", "axeyum-cnf", "--test", "vivify", "the_generator_reaches"),
        "proptest-box-cnf",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "    let z = (*state ^ (*state >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n    z ^ (z >> 31)",
            "    *state",
        ),
    ],
)

# crates/axeyum-cnf/src/gf2.rs -- reverting the finalizer makes every row of a
# random XOR system identical (no two-distinct-row system, no contradiction that
# needs two rows combined).
SUITES["proptest-box-cnf-gf2"] = (
    "crates/axeyum-cnf/src/gf2.rs",
    Cargo(
        ("-p", "axeyum-cnf", "--lib", "gf2::tests::the_generator_reaches"),
        "proptest-box-cnf",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (*state ^ (*state >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        *state",
        ),
    ],
)

# crates/axeyum-solver/src/cdclt.rs (termination_tests::Lcg) -- reverting the
# finalizer makes every literal of a clause / cube share one coin (no
# mixed-polarity clause, no mixed-value forbidden cube reachable).
SUITES["proptest-box-cdclt-generator"] = (
    "crates/axeyum-solver/src/cdclt.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "z3",
            "--lib",
            "cdclt::termination_tests::the_generator_reaches",
        ),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "            let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n            let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n            z ^ (z >> 31)",
            "            self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/cdclt_lia_online.rs -- reverting the finalizer gives
# both literals of a width-2 clause the same polarity (no Horn implication
# `(a v not b)` reachable).
SUITES["proptest-box-cdclt-lia-online"] = (
    "crates/axeyum-solver/tests/cdclt_lia_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "cdclt_lia_online", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/cdclt_lra_online.rs -- reverting the finalizer gives
# both literals of a width-2 clause the same polarity (no Horn implication
# `(a v not b)` reachable).
SUITES["proptest-box-cdclt-lra-online"] = (
    "crates/axeyum-solver/tests/cdclt_lra_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "cdclt_lra_online", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/lia_online.rs -- reverting the finalizer locks
# `below(4)` to a +3 mod 4 walk, so the push/pop/assert schedule never draws an
# explicit pop at depth > 0 (no explicit pop, no pop to level 0, no re-solve after
# a pop reachable).
SUITES["proptest-box-lia-online-schedule"] = (
    "crates/axeyum-solver/tests/lia_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "lia_online", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# ---- helper g2: generator-mix reverts, one probe each ----

# crates/axeyum-solver/tests/qf_lia_differential_fuzz.rs — reverting the mix makes every
# corner's inner flip()/below(4) arm parity-dead again: DivByConstZero neg=false (the
# satisfiable `(div p 0) = c` shape), DivZeroCongruence a==b, ExtremeConstant's non-i64::MAX
# variants, StrictTightening Gt / neg=false, DivByVar/ModByVar's other pin polarity.
SUITES["proptest-box-qf-lia-differential-fuzz"] = (
    "crates/axeyum-solver/tests/qf_lia_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_lia_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/nia_differential_fuzz.rs — reverting the mix locks the div/mod
# op draw to `Div` and the divisor sign to positive: no `mod` op and no negative divisor.
SUITES["proptest-box-nia-differential-fuzz"] = (
    "crates/axeyum-solver/tests/nia_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "nia_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/qf_lra_differential_fuzz.rs — reverting the mix makes `neg`
# a function of the comparator index: `=`, `<`, `>` are never asserted positively and
# `<=`, `>=`, `!=` are never negated (no equality, no strict inequality in the sweep).
SUITES["proptest-box-qf-lra-differential-fuzz"] = (
    "crates/axeyum-solver/tests/qf_lra_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_lra_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/qf_nia_divmod_const_differential_fuzz.rs — reverting the mix
# makes Flat terms always `mod` (k in {0,1,2,3}) and Nested always `(div (mod p k2) k)`:
# no `div` by a positive constant, no `mod` by a negative one, no other nesting order,
# no `(op (op2 p 0) 0)` double-zero chain, no Flat `div` by +-1.
SUITES["proptest-box-qf-nia-divmod-const-differential-fuzz"] = (
    "crates/axeyum-solver/tests/qf_nia_divmod_const_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_nia_divmod_const_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/qf_nia_divmod_var_differential_fuzz.rs — reverting the mix
# locks Lin atoms to {!=, <=, >=} (no linear equality, so no GCD-infeasible `2x+2y=1`)
# and Quad/Bound atoms to {=, <, >}.
SUITES["proptest-box-qf-nia-divmod-var-differential-fuzz"] = (
    "crates/axeyum-solver/tests/qf_nia_divmod_var_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_nia_divmod_var_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# ---- helper g3: generator-mix reverts, one probe each ----

# crates/axeyum-solver/tests/quantified_bv_differential_fuzz.rs -- reverting the
# SplitMix64 finalizer makes a universal body that mentions a bound variable
# (0/600) and the `Shape::NotForall` wrapper (0/400) unreachable again.
SUITES["proptest-box-quantified-bv"] = (
    "crates/axeyum-solver/tests/quantified_bv_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "quantified_bv_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/qf_uf_differential_fuzz.rs -- reverting the
# finalizer collapses the EUF term language back to four atom shapes: no bare
# `x = y` (0/1500), no `f(f(t))` (0/1500), no `x = y ∧ f(s) != f(t)` (0/1500).
SUITES["proptest-box-qf-uf"] = (
    "crates/axeyum-solver/tests/qf_uf_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_uf_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/qf_uflra_differential_fuzz.rs -- reverting the
# finalizer pins every `Eq` atom to `x_i != x_j` between bare variables:
# `f(x) (!)= f(y)` (0/1500) and any positive `Eq` (0/1500) become unreachable.
SUITES["proptest-box-qf-uflra"] = (
    "crates/axeyum-solver/tests/qf_uflra_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_uflra_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/qf_ufnra_differential_fuzz.rs -- reverting the
# finalizer pins every `Eq` atom to `g(x_i,x_j) = x_k` (never `!=`) and makes a
# `Var` factor never follow a `Var`: `x*y` (0/700) and `x*y*z` (0/700) vanish.
SUITES["proptest-box-qf-ufnra"] = (
    "crates/axeyum-solver/tests/qf_ufnra_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_ufnra_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/quantified_uf_fmf_differential_fuzz.rs -- reverting
# the finalizer makes every generated quantifier body a single atom again: no
# compound body (0/150) and no nested quantifier (0/150).
SUITES["proptest-box-quantified-uf-fmf"] = (
    "crates/axeyum-solver/tests/quantified_uf_fmf_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "quantified_uf_fmf_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/interpolant_fuzz.rs -- reverting the finalizer
# makes the EUF `t != t` literal (0/800), a disjoint A/B vocabulary (0/800),
# any odd QF_BV constant (0/300) and LRA `na = nb = 2` (0/400) unreachable.
SUITES["proptest-box-interpolant"] = (
    "crates/axeyum-solver/tests/interpolant_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "interpolant_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# ---- helper g4: generator-mix reverts, one probe each ----

# crates/axeyum-solver/tests/qf_dt_differential_fuzz.rs -- reverting the
# SplitMix64 finalizer makes positive `v_i = v_j` equalities and negated testers
# `(not ((_ is c) v))` unreachable (kind flip and neg flip always disagree).
SUITES["proptest-box-qf-dt"] = (
    "crates/axeyum-solver/tests/qf_dt_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_dt_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/abv_differential_fuzz.rs -- reverting the
# SplitMix64 finalizer makes a nested store `store(store(a, i, v), j, w)`
# unreachable (the Store draw is always followed by the Var draw).
SUITES["proptest-box-abv"] = (
    "crates/axeyum-solver/tests/abv_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "abv_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/word_equation_differential_fuzz.rs -- reverting the
# SplitMix64 finalizer makes a literal with a repeated adjacent letter
# ("aa" / "bb") unreachable (every literal strictly alternates abab...).
SUITES["proptest-box-word-equation"] = (
    "crates/axeyum-solver/tests/word_equation_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "word_equation_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/qf_s_online_differential_fuzz.rs -- reverting the
# SplitMix64 finalizer makes a literal with a repeated adjacent letter
# ("aa" / "bb") unreachable (every literal strictly alternates abab...).
SUITES["proptest-box-qf-s-online"] = (
    "crates/axeyum-solver/tests/qf_s_online_differential_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "qf_s_online_differential_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/online_string_front_door_fuzz.rs -- reverting the
# SplitMix64 finalizer makes a literal with a repeated adjacent letter
# ("aa" / "bb") unreachable (every literal strictly alternates abab...).
SUITES["proptest-box-online-string-front-door"] = (
    "crates/axeyum-solver/tests/online_string_front_door_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "online_string_front_door_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)

# crates/axeyum-solver/tests/bounded_completeness_fuzz.rs -- reverting the
# SplitMix64 finalizer makes the str.len bound exactly one past the cap
# (`(<= (str.len s) 13)`) unreachable and collapses the above-cap arm to the
# five bounds {15, 19, 23, 27, 31}.
SUITES["proptest-box-bounded-completeness"] = (
    "crates/axeyum-solver/tests/bounded_completeness_fuzz.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "z3", "--test", "bounded_completeness_fuzz", "the_generator_reaches"),
        "proptest-box-z3",
    ),
    [
        (
            "the generator must mix the LCG state before handing it out",
            "        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n        z ^ (z >> 31)",
            "        self.0",
        ),
    ],
)


# --------------------------------------------------------------------------
# ADR-2143 -- an opposite-polarity re-assert is a conflict, never an overwrite
# (`LiaTheory` / `LraTheory`, `crates/axeyum-solver/src/{lia,lra}_online.rs`).
#
# Two mutants per theory, each the pre-repair code brought back:
#
#   conflict-check  the `Some(current)` arm reverts to the silent overwrite
#                   (`Some(_) => {}`), so `a ∧ ¬a` records `¬a` in place and
#                   logs the index a second time;
#   pop-restore     `pop` stops writing `None` back, so nothing a level
#                   asserted is ever undone.
#
# Each suite runs its whole integration file, so the kill count is a count over
# every guard in that file, not a filter that can only see one. Expected: the
# conflict mutant dies at the direct three-step unit test and the schedule fuzz
# (in LRA the fuzz dies on the core-polarity check, since `live` still yields a
# conflict there); the pop mutant dies at the three-step unit test, the existing
# push/assert/pop round trip, and every fuzz that pops.

SUITES["lia-pop-conflict-check-lia"] = (
    "crates/axeyum-solver/src/lia_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "lia_online"),
        "lia-pop",
    ),
    [
        (
            "an atom live at the opposite polarity must be reported as a conflict, not overwritten",
            "            Some(current) => {\n                return Err(vec![\n                    TheoryLit {\n                        atom: index,\n                        value: current,\n                    },\n                    TheoryLit { atom: index, value },\n                ]);\n            }\n            None => {}\n        }\n        self.assigned[index] = Some(value);\n        self.assigned_log.push(index);\n        // The theory group's entry counter",
            "            Some(_) | None => {}\n        }\n        self.assigned[index] = Some(value);\n        self.assigned_log.push(index);\n        // The theory group's entry counter",
        ),
    ],
)

SUITES["lia-pop-pop-restore-lia"] = (
    "crates/axeyum-solver/src/lia_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "lia_online"),
        "lia-pop",
    ),
    [
        (
            "pop must restore every atom the popped level assigned",
            "            let atom = self.assigned_log.pop().expect(\"log non-empty above marker\");\n            debug_assert!(\n                self.assigned[atom].is_some(),\n                \"assigned_log entry for atom {atom} without a live assignment\"\n            );\n            self.assigned[atom] = None;\n        }\n    }\n\n    fn propagate(&self) -> Vec<TheoryProp> {\n        LiaTheory::propagate(self)",
            "            let _atom = self.assigned_log.pop().expect(\"log non-empty above marker\");\n        }\n    }\n\n    fn propagate(&self) -> Vec<TheoryProp> {\n        LiaTheory::propagate(self)",
        ),
    ],
)

SUITES["lia-pop-conflict-check-lra"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "lra_online"),
        "lia-pop",
    ),
    [
        (
            "an atom live at the opposite polarity must be reported as a conflict, not overwritten",
            "            Some(current) => {\n                return Err(vec![\n                    TheoryLit {\n                        atom: index,\n                        value: current,\n                    },\n                    TheoryLit { atom: index, value },\n                ]);\n            }\n            None => {}\n        }\n        self.assigned[index] = Some(value);\n        self.assigned_log.push(index);\n\n        let added: Vec<Constraint>",
            "            Some(_) | None => {}\n        }\n        self.assigned[index] = Some(value);\n        self.assigned_log.push(index);\n\n        let added: Vec<Constraint>",
        ),
    ],
)

SUITES["lia-pop-pop-restore-lra"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        ("-p", "axeyum-solver", "--features", "full", "--test", "lra_online"),
        "lia-pop",
    ),
    [
        (
            "pop must restore every atom the popped level assigned",
            "            let atom = self.assigned_log.pop().expect(\"log non-empty above marker\");\n            debug_assert!(\n                self.assigned[atom].is_some(),\n                \"assigned_log entry for atom {atom} without a live assignment\"\n            );\n            self.assigned[atom] = None;\n        }\n        if self.deferred_final_check {\n            self.undo_bounds(live_len);",
            "            let _atom = self.assigned_log.pop().expect(\"log non-empty above marker\");\n        }\n        if self.deferred_final_check {\n            self.undo_bounds(live_len);",
        ),
    ],
)

# --------------------------------------------------------------------------
# ADR-2145: the retained-trail warm schedule (`AXEYUM_WARM_KEEP_TRAIL`).  The
# core keeps the surviving scopes' trail across solves; each guard below is
# one half of "the assignment after pop equals a fresh propagation of the
# surviving clauses".  The suite is the `keep_trail_*` tests of the warm
# adapter, whose random-session differential compares every verdict against a
# fresh solver and replays every model, so a guard that lets a popped scope's
# assignment or a pending propagation leak has to show up as a wrong verdict
# or an invalid model rather than as a counter.
#
# On the brief's named control -- "learned clauses derived under assumptions
# are dropped": this core's 1-UIP analysis never resolves an assumption away
# (assumptions are decisions and appear in the learned clause as literals),
# so every learned clause is entailed by the clause database alone and there
# is no such drop rule to delete.  The equivalent guard here is the FIRST
# mutation: the surviving-scope count is the longest common prefix of the two
# assumption sequences by IDENTITY; keeping levels by count alone lets a
# popped scope's implications survive into a solve that no longer assumes it.
# --------------------------------------------------------------------------

SUITES["warm-keep-trail-2145"] = (
    "crates/axeyum-cnf/src/proof_sat/incremental.rs",
    Cargo(("-p", "axeyum-cnf", "--lib", "keep_trail"), "warm-keep-trail-2145"),
    [
        (
            "the surviving-scope count compares assumption literals, not just positions",
            "            .take_while(|(held, next)| held == next)",
            "            .take_while(|_| true)",
        ),
        (
            "a clause added against a live trail is registered live, not after a reset",
            "        if self.keep_trail && self.needs_reset {\n            // ADR-2145: the trail is kept",
            "        if false && self.keep_trail && self.needs_reset {\n            // ADR-2145: the trail is kept",
        ),
        (
            "an outright unsat pins the empty clause so a resumed search cannot miss the consumed conflict",
            "                self.cdcl.has_empty_clause = true;",
            "                let _ = &self.cdcl.has_empty_clause;",
        ),
        (
            "backtrack clamps the propagation queue instead of resetting it past a pending literal",
            "        self.qhead = self.qhead.min(self.trail.len());",
            "        self.qhead = self.trail.len();",
            "crates/axeyum-cnf/src/proof_sat.rs",
        ),
        (
            # Without the registration the implied literal is enqueued at the
            # current level and never re-propagated once that level unwinds:
            # BCP is incomplete at the retained level, which the directed test
            # measures as a reused-trail count of 2 where 3 is owed.
            "a clause unit against a live trail is registered for re-examination",
            "                            self.enqueue(lit, Reason::clause(cid));\n                            if self.decision_level() > 0 {\n                                self.reinit.push((cid, self.decision_level()));\n                            }",
            "                            self.enqueue(lit, Reason::clause(cid));",
            "crates/axeyum-cnf/src/proof_sat.rs",
        ),
        (
            "the re-init replay re-propagates a clause that is unit again at the new level",
            "            if self.value(l0).is_none() {\n                self.enqueue(l0, Reason::clause(cid));\n            }",
            "            if false && self.value(l0).is_none() {\n                self.enqueue(l0, Reason::clause(cid));\n            }",
            "crates/axeyum-cnf/src/proof_sat.rs",
        ),
        (
            # The replay can assign the asserting variable at the backjump
            # level before the learned clause's own enqueue; enqueueing over
            # it puts the variable on the trail twice. `enqueue`'s debug
            # assertion is the observer.
            "the backjump does not enqueue an asserting literal the re-init replay already assigned",
            "        if self.value(asserting).is_none() {\n            self.enqueue(asserting, Reason::clause(clause_id));\n        }",
            "        if true || self.value(asserting).is_none() {\n            self.enqueue(asserting, Reason::clause(clause_id));\n        }",
            "crates/axeyum-cnf/src/proof_sat.rs",
        ),
    ],
)

# The same first guard, measured from the OTHER end of the stack: the QF_BV
# session fuzz (`tests/incremental_bv_session_fuzz.rs`) drives the whole warm
# engine through push/assert/check/pop and compares against a fresh one-shot
# solve and a replay, so a popped scope leaking through the CNF core has to
# surface as a wrong verdict at the term level too.  ~60 s; run deliberately.
SUITES["warm-keep-trail-2145-session-fuzz"] = (
    "crates/axeyum-cnf/src/proof_sat/incremental.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--features",
            "full",
            "--test",
            "incremental_bv_session_fuzz",
        ),
        "warm-keep-trail-2145-session-fuzz",
    ),
    [
        (
            "a popped scope's assignment cannot survive into a check that no longer assumes it",
            "            .take_while(|(held, next)| held == next)",
            "            .take_while(|_| true)",
        ),
        (
            # The decision ADR-2145 took, pinned the way ADR-2140 pinned
            # `Any`: exactly the default-carrying test dies on a moved default.
            "the shipped default keeps the trail",
            "pub const DEFAULT_WARM_KEEP_TRAIL: bool = true;",
            "pub const DEFAULT_WARM_KEEP_TRAIL: bool = false;",
            "crates/axeyum-solver/src/backend.rs",
        ),
    ],
)

# --------------------------------------------------------------------------
# ADR-2147 -- the disequality split. Every suite below is filtered to ONE test,
# so a kill names exactly one test and a mutation that kills a second suite's
# test is a different suite's claim. All share one target-dir slug: the tree
# is the same modulo one mutation, and the cold solver build is paid once.
#
# The mutations are the ways the split can be present and wrong:
#   * it registers nothing (the arm is inert while looking armed -- ADR-2125's
#     own failure shape), at three sites: the theory's registration, the
#     adapter that forwards `take_new_atoms`, and the core's re-poll after a
#     `Sat` final check;
#   * the point evaluation never sees a violation;
#   * the trichotomy core drops the equality -- the clause the driver learns
#     becomes `lt ∨ gt`, i.e. `x ≠ y` asserted outright, a WRONG `unsat` on a
#     query whose only model has `x = y`;
#   * a strict half asserted true imposes no bound -- the split's `x < y`
#     branch does not move the point, so the "witness" still sits on the
#     hyperplane and the infeasible case cannot be refuted;
#   * the refutation artifact is not widened to the fresh atoms.
# --------------------------------------------------------------------------

_A13_SLUG = "a13-lra"

SUITES["lra-diseq-split-registers"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "lra_theory::tests::a_bare_disequality_is_unknown_shipped_and_sat_split",
        ),
        _A13_SLUG,
    ),
    [
        (
            "the violated disequality registers its two strict halves",
            "            fresh.push((eq, lt, gt));",
            "            let _ = (eq, lt, gt);",
        ),
        (
            "the point evaluation sees a violation",
            "            if !value.is_zero() {\n                continue; // the point already satisfies `e ≠ c`",
            "            if true {\n                continue; // the point already satisfies `e ≠ c`",
        ),
        (
            "the adapter forwards the registration to the driver",
            "        self.inner.take_new_atoms()\n    }",
            "        let _ = self.inner.take_new_atoms();\n        0\n    }",
            "crates/axeyum-solver/src/lra_theory.rs",
        ),
        (
            "the core re-polls for fresh atoms after a Sat final check",
            "                                if fresh != 0 {\n                                    self.register_theory_atoms(fresh);",
            "                                if fresh != 0 && false {\n                                    self.register_theory_atoms(fresh);",
            "crates/axeyum-cnf/src/proof_sat.rs",
        ),
    ],
)

SUITES["lra-diseq-split-keeps-eq"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "lra_theory::tests::a_split_lemma_must_keep_the_equality_or_it_refutes_a_satisfiable_query",
        ),
        _A13_SLUG,
    ),
    [
        (
            # SOUNDNESS: `eq ∨ lt ∨ gt` minus `eq` is `x ≠ y` learned as a fact.
            "the trichotomy core keeps the equality literal",
            "                    return Some(vec![\n                        TheoryLit {\n                            atom: eq,\n                            value: false,\n                        },\n                        TheoryLit {\n                            atom: lt,",
            "                    return Some(vec![\n                        TheoryLit {\n                            atom: lt,",
        ),
    ],
)

SUITES["lra-diseq-split-strict-half-binds"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "lra_theory::tests::a_split_never_manufactures_a_model_for_an_infeasible_disequality",
        ),
        _A13_SLUG,
    ),
    [
        (
            "a strict half asserted true imposes its bound",
            "            (AtomKind::Order { when_true, .. } | AtomKind::Split { when_true }, true) => {\n                vec![tag(when_true, index)]\n            }",
            "            (AtomKind::Order { when_true, .. }, true) => vec![tag(when_true, index)],\n            (AtomKind::Split { .. }, true) => Vec::new(),",
        ),
    ],
)

SUITES["lra-diseq-split-artifact"] = (
    "crates/axeyum-cnf/src/proof_sat/refutation.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "lra_theory::tests::an_unsat_after_a_split_lemma_still_carries_the_two_stream_artifact",
        ),
        _A13_SLUG,
    ),
    [
        (
            "the extended formula is widened to the lemmas' fresh variables",
            "        let mut extended = CnfFormula::new(cnf.variable_count().max(widest_lemma_var));",
            "        let _ = widest_lemma_var;\n        let mut extended = CnfFormula::new(cnf.variable_count());",
        ),
    ],
)

# --------------------------------------------------------------------------
# ADR-2146 -- the online nonzero admission and its two ceilings. One test per
# suite, as above. The lever that selects DenseCells whatever the arm is the
# inert-arm shape; the two construction ceilings and the run-time fill cap
# each have a fixture that straddles them by ONE unit; the live nonzero count
# the fill cap reads is checked against a full recount after every pivot.
# --------------------------------------------------------------------------

SUITES["lra-admit-nonzeros-lever"] = (
    "crates/axeyum-solver/src/lra_online.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "lra_online::tests::the_nonzero_admission_builds_the_tableau_the_dense_cap_refuses",
        ),
        _A13_SLUG,
    ),
    [
        (
            "the lever selects the nonzero admission",
            "        let admission = if levers.admit_nonzeros {",
            "        let admission = if levers.admit_nonzeros && false {",
        ),
    ],
)

SUITES["lra-admit-nonzeros-row-cap"] = (
    "crates/axeyum-solver/src/simplex.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "lra_online::tests::the_online_admission_refuses_on_rows_alone",
        ),
        _A13_SLUG,
    ),
    [
        (
            "the row ceiling refuses",
            "        if m > MAX_ONLINE_TABLEAU_ROWS {",
            "        if m > MAX_ONLINE_TABLEAU_ROWS && false {",
        ),
    ],
)

SUITES["lra-admit-nonzeros-nnz-cap"] = (
    "crates/axeyum-solver/src/simplex.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "lra_online::tests::the_online_admission_refuses_on_nonzeros_alone",
        ),
        _A13_SLUG,
    ),
    [
        (
            "the nonzero ceiling refuses",
            "        if nnz > MAX_ONLINE_TABLEAU_NONZEROS {",
            "        if nnz > MAX_ONLINE_TABLEAU_NONZEROS && false {",
        ),
    ],
)

SUITES["lra-admit-nonzeros-fill-cap"] = (
    "crates/axeyum-solver/src/simplex.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "simplex::tests::the_fill_cap_declines_before_the_pivot_that_would_cross_it",
        ),
        _A13_SLUG,
    ),
    [
        (
            "the run-time fill cap is consulted before the pivot",
            "            if let Some(cap) = self.fill_cap {",
            "            if let Some(cap) = self.fill_cap.filter(|_| false) {",
        ),
    ],
)

SUITES["lra-admit-nonzeros-live-count"] = (
    "crates/axeyum-solver/src/simplex.rs",
    Cargo(
        (
            "-p",
            "axeyum-solver",
            "--lib",
            "--features",
            "full",
            "simplex::tests::the_live_nonzero_count_matches_the_recount_after_every_pivot",
        ),
        _A13_SLUG,
    ),
    [
        (
            "the live nonzero count follows every inserted cell",
            "                self.col_nnz[v] += 1;\n                self.nnz_live += 1;",
            "                self.col_nnz[v] += 1;",
        ),
    ],
)

# `cindergraph-defects` -- the C-defect example as a gate (improvement-list
# item 16).  Unlike the suites above, these mutate the SUBJECT the gate
# measures rather than the gate's own guards: a sample, the lifter, the replay.
# Each must kill exactly ONE test of the control module -- the test that
# watches the failure class the gate files it under -- because a gate whose
# diagnosis lumps "the C changed", "the lifter's C is wrong" and "the replay
# stopped looking" together is a gate that says FAIL and nothing else.
# Measured 2026-09-17 on the pinned cindergraph (8bd20512): expectation only,
# replay only, control only.
#
# The control module's second half runs the real sweep (needs `.venv` with the
# native module and cindergraph, and clang); the scratch copy carries `.venv`
# (149 MB) and its `axeyum.pth` still points at the ORIGINAL tree's `python/`,
# which is what makes the unmutated native module reachable from the copy while
# `check.py`, `lift.py` and the samples come from the copy.
# --------------------------------------------------------------------------

SUITES["cindergraph-defects"] = (
    "python/examples/cindergraph_defects/check.py",
    "scripts.tests.test_check_cindergraph_defects",
    [
        (
            # The fixed twin of sample 02 loses its bounds check. Its witness is
            # REAL (it replays under ASan at line 25), so the only thing wrong
            # is that a function the sample calls clean has a finding: the
            # `expectation` class, and the `clean` count moves with it.
            "a sample's bounds check deleted",
            "    if (len < 0 || len > 256) return -1;\n",
            "",
            "python/examples/cindergraph_defects/samples/02_signed_length.c",
        ),
        (
            # C17 §6.3.1.8: `int` against `size_t` is an unsigned 64-bit
            # comparison. The mutant keeps same-width mixes unsigned but resolves
            # a wider unsigned type to the SIGNED one, so `((size_t)count - 1)`
            # in sample 11 gains a signed-overflow obligation C does not have.
            # The witness cannot reproduce (unsigned arithmetic does not trap):
            # `DID NOT REPLAY`, the `replay` class, and every expectation still
            # met because `pack_bug` keeps its real findings.
            "the usual-arithmetic rule for int against size_t",
            "    if unsigned.width >= signed.width:",
            "    if unsigned.width == signed.width:",
            "python/examples/cindergraph_defects/lift.py",
        ),
        (
            # `replay()` keeps reading the sanitizer's report but stops
            # believing its verdict. Every real witness still reads REPLAYED
            # at its own line, so the table is untouched; what catches it is
            # the driver's control -- the first harness judged at the line
            # AFTER its finding must be refused -- which is the `control` class.
            "replay() accepts every sanitizer report",
            "        ok, report = sanitizer_report(run.stderr, sample_name, kind, line)",
            "        ok, report = True, sanitizer_report(run.stderr, sample_name, kind, line)[1]",
        ),
    ],
)

# WASM CAS certification must not accept a producer result for another input.
SUITES["wasm-cas"] = (
    "crates/axeyum-wasm/src/cas.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::tests::"), "wasm-cas"),
    [("drop certificate revalidation", "if !cas::recheck_zero_test(left, right, verdict) {", "if false {")],
)

SUITES["cas-polygamma-order-boundary"] = (
    "crates/axeyum-cas/src/lib.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "polygamma_order_boundary_tests"), "cas-polygamma-order-boundary"),
    [("drop derivative representation guard",
      "    let Some(derivative) = expr.try_differentiate(var) else {\n        return ZeroTest::Unknown;\n    };",
      "    let derivative = expr.differentiate(var);")],
)

SUITES["cas-derivative-replay"] = (
    "crates/axeyum-cas/src/lib.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "derivative_replay_tests"), "cas-derivative-replay"),
    [("drop unknown-evidence guard",
      "    if matches!(certificate, ZeroTest::Unknown) {\n        return None;\n    }\n    let derivative = expr.try_differentiate(var)?;",
      "    let derivative = expr.try_differentiate(var)?;")],
)

SUITES["wasm-cnf-evidence"] = (
    "crates/axeyum-wasm/src/evidence.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "evidence::tests::"), "wasm-cas"),
    [("drop empty-clause distinction", "Ok(DratCheckOutcome::Verified(true))", "Ok(DratCheckOutcome::Verified(_))")],
)

SUITES["cas-integer-boundaries"] = (
    "crates/axeyum-cas/src/ntheory.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "ntheory::tests::"), "cas-polygamma-order-boundary"),
    [("drop minimum-input fallback", "if a == i128::MIN || b == i128::MIN {", "if false {"),
     ("drop thirteenth prime witness",
      "const MILLER_RABIN_WITNESSES: [u128; 13] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];",
      "const MILLER_RABIN_WITNESSES: [u128; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];")],
)
SUITES["wasm-integer-gcd"] = (
    "crates/axeyum-wasm/src/cas.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::tests::integer_gcd"), "wasm-cas"),
    [("drop integer witness recheck", "        || !certificate.verify()", ""),
     ("drop integer input binding",
      "    if certificate.input_a.to_string() != left\n        || certificate.input_b.to_string() != right\n        || !certificate.verify()",
      "    if !certificate.verify()")],
)

SUITES["wasm-geometry-evidence"] = (
    "crates/axeyum-wasm/src/geometry.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "geometry::tests::"), "wasm-cas"),
    [("ignore geometry verdict", 'if valid { "verified" } else { "rejected" }', 'if true { "verified" } else { "rejected" }'),
     ("round trip exact geometry through numbers",
      "geometry_json::from_json(input)",
      "geometry_json::from_json(&serde_json::from_str::<Value>(input).unwrap().to_string())")],
)

SUITES["wasm-boolean-replay"] = (
    "crates/axeyum-wasm/src/cas_boolean.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::boolean::tests::"), "wasm-cas"),
    [("drop Boolean equivalence replay",
      "    if input.equivalent(output) != Some(true) {",
      "    if false && input.equivalent(output) != Some(true) {")],
)

SUITES["wasm-finite-field-replay"] = (
    "crates/axeyum-wasm/src/cas_finite_field.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::finite_field::tests::"), "wasm-cas"),
    [("drop finite-field product binding",
      "    product == source",
      "    true || product == source"),
     ("drop finite-field irreducibility replay",
      "            || gfp::is_irreducible(factor, p) != Some(true)",
      "")],
)

SUITES["wasm-wide-rational-boundary"] = (
    "crates/axeyum-wasm/src/cas.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::"), "wasm-cas"),
    [("drop legacy wide-literal admission guard",
      "        if contains_wide(&expr) {\n            return Err(Failure::WideRoute);\n        }",
      "        if false && contains_wide(&expr) {\n            return Err(Failure::WideRoute);\n        }")],
)

SUITES["wasm-gf2-subject"] = (
    "crates/axeyum-wasm/src/cas_gf2.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::gf2::tests::"), "wasm-cas"),
    [("drop binary polynomial certificate subject binding",
      "                if c.polynomial != p {",
      "                if false && c.polynomial != p {")],
)

SUITES["ntheory-crt-extreme-replay"] = (
    "crates/axeyum-cas/src/ntheory_certify.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "ntheory_certify"), "wasm-cas"),
    [("drop CRT canonical solution guard",
      "            if modulus <= 0 || solution < 0 || solution >= modulus {",
      "            if false && (modulus <= 0 || solution < 0 || solution >= modulus) {"),
     ("restore overflowing solution difference",
      ".any(|&(residue, m)| solution.rem_euclid(m) != residue.rem_euclid(m))",
      ".any(|&(residue, m)| (solution - residue).rem_euclid(m) != 0)"),
     ("restore overflowing conflict difference",
      "            a_left.rem_euclid(common) != a_right.rem_euclid(common)",
      "            (a_left - a_right).rem_euclid(common) != 0")],
)

SUITES["wasm-ntheory-crt-replay"] = (
    "crates/axeyum-wasm/src/cas_number_theory.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::number_theory::tests::"), "wasm-cas"),
    [("drop stored CRT receipt replay",
      "            let valid = native::check_crt_certificate(&values, &c);",
      "            let valid = true || native::check_crt_certificate(&values, &c);")],
)

SUITES["wasm-gf2-artifact-subject"] = (
    "crates/axeyum-wasm/src/cas_gf2.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::gf2::tests::"), "wasm-cas"),
    [("drop canonical artifact question binding",
      "                if artifact.certificate.polynomial != question {",
      "                if false && artifact.certificate.polynomial != question {")],
)

SUITES["wasm-cas-growth-admission"] = (
    "crates/axeyum-wasm/src/cas_resources.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::resources::tests::"), "wasm-cas"),
    [("drop rational growth admission",
      "        if b.numerator.max(b.denominator) > u64::from(self.limits.max_estimated_bits) {",
      "        if false && b.numerator.max(b.denominator) > u64::from(self.limits.max_estimated_bits) {")],
)

SUITES["wasm-matrix-product-admission"] = (
    "crates/axeyum-wasm/src/cas_matrix.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "numeric_product_admits_intermediates_before_native_work"), "wasm-cas"),
    [("drop numeric product admission",
      "            evaluation.matrix_product(&a, &b)?;",
      "            // numeric product admission deleted by mutation control")],
)

SUITES["wasm-matrix-structural-admission"] = (
    "crates/axeyum-wasm/src/cas_matrix.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "work_has_configurable_admission"), "wasm-cas"),
    [("drop determinant recursion admission",
      "            if a.rows() == a.cols() { evaluation.cofactor_expansion(a.rows(), 1)?; }",
      "            // determinant recursion admission deleted"),
     ("drop cofactor recursion admission",
      "                evaluation.cofactor_expansion(a.rows() - 1, 1)?;",
      "                // cofactor recursion admission deleted"),
     ("drop adjugate recursion admission",
      "                evaluation.cofactor_expansion(a.rows().saturating_sub(1), a.rows().checked_mul(a.cols()).ok_or(Fault::Cells)?)?;",
      "                // adjugate recursion admission deleted"),
     ("drop linear power admission",
      "                    evaluation.symbolic_matrix_power(a.rows(), exponent)?;",
      "            // linear power admission deleted")],
)

SUITES["wasm-numeric-power-admission"] = (
    "crates/axeyum-wasm/src/cas_matrix.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "numeric_power_admission_checks_each_native_product"), "wasm-cas"),
    [("drop power product admission",
      "    evaluation.matrix_product(left, right)?;",
      "    // numeric power product admission deleted"),
     ("drop numeric power loop visit",
      "        evaluation.matrix_power_step()?;",
      "        // numeric power loop admission deleted")],
)

SUITES["wasm-matrix-entry-clone-admission"] = (
    "crates/axeyum-wasm/src/cas_resources.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "matrix_entry_clone_volume_has_configurable_admission"), "wasm-cas"),
    [("drop source-entry clone volume admission",
      "            .checked_sub(bytes)",
      "            .checked_sub(bytes.min(0))")],
)

SUITES["cas-bounded-polynomial-normalization"] = (
    "crates/axeyum-cas/src/bounded_poly.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "bounded_poly::tests::"), "wasm-cas"),
    [("drop term work admission",
      ".checked_sub(work)", ".checked_sub(work.min(0))"),
     ("drop monomial clone admission",
      ".checked_sub(bytes)", ".checked_sub(bytes.min(0))"),
     ("drop completed term admission",
      "        if count(poly.terms.len())? > u64::from(self.limits.max_terms) {",
      "        if false && count(poly.terms.len())? > u64::from(self.limits.max_terms) {"),
     ("drop variable constructor term admission",
      "        if self.limits.max_terms == 0 {",
      "        if false && self.limits.max_terms == 0 {"),
     ("drop constant constructor term admission",
      "        if terms > u64::from(self.limits.max_terms) {",
      "        if false && terms > u64::from(self.limits.max_terms) {"),
     ("drop input node admission",
      ".checked_sub(1).ok_or(PolynomialLimit::Nodes)?",
      ".checked_sub(0).ok_or(PolynomialLimit::Nodes)?"),
     ("drop input depth admission",
      "        if depth > self.limits.max_depth {",
      "        if false && depth > self.limits.max_depth {")],
)

SUITES["wasm-polynomial-normalization-routing"] = (
    "crates/axeyum-wasm/src/cas.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "polynomial_work_admission_and_effective_profile_replay"), "wasm-cas"),
    [("restore unbounded polynomial normalization",
      "                computed(resources::normalize(&expr, limits)?)",
      "                computed(cas::normalize(&expr).map(|p| p.to_expr()))")],
)

SUITES["wasm-cnf-search-proof-checker"] = (
    "crates/axeyum-wasm/src/cnf.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cnf::tests::"), "wasm-cas"),
    [("drop complete UNSAT revalidation",
      "    if outcome != DratCheckOutcome::Verified(true) {",
      "    if false && outcome != DratCheckOutcome::Verified(true) {"),
     ("drop late replay step admission",
      "    if proof.len() > max_steps as usize {",
      "    if false && proof.len() > max_steps as usize {"),
     ("drop one-shot input literal admission",
      "        } else if literal_count.is_none_or(|n| n > u64::from(limits.max_literals)) {",
      "        } else if false && literal_count.is_none_or(|n| n > u64::from(limits.max_literals)) {")],
)

SUITES["wasm-permutation-admission"] = (
    "crates/axeyum-wasm/src/cas_permutation.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "permutation::tests::"), "wasm-cas"),
    [("drop degree admission",
      "        if degree > self.limits.max_degree as usize {",
      "        if false && degree > self.limits.max_degree as usize {"),
     ("drop target vector address admission",
      "    if degree > isize::MAX as usize / slot {",
      "    if false && degree > isize::MAX as usize / slot {"),
     ("drop nominal point-work admission",
      "            .checked_sub(work as u64)",
      "            .checked_sub((work as u64).min(0))")],
)

SUITES["wasm-statistics-admission"] = (
    "crates/axeyum-wasm/src/cas_statistics.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "statistics::tests::"), "wasm-cas"),
    [("drop value count admission",
      "    if count > u64::from(limits.max_values) {",
      "    if false && count > u64::from(limits.max_values) {"),
     ("drop component bit admission",
      "            if bits > u64::from(limits.max_component_bits) {",
      "            if false && bits > u64::from(limits.max_component_bits) {"),
     ("drop nominal bit work admission",
      "    if work > work_limit {",
      "    if false && work > work_limit {")],
)

SUITES["wasm-fps-admission-and-replay"] = (
    "crates/axeyum-wasm/src/cas_fps.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "fps::tests::"), "wasm-cas"),
    [("drop order admission",
      "        if order > self.limits.max_order as usize {",
      "        if false && order > self.limits.max_order as usize {"),
     ("drop coefficient count admission",
      "            .checked_sub(values.len() as u64)",
      "            .checked_sub((values.len() as u64).min(0))"),
     ("drop component bit admission",
      "                if bits > u64::from(self.limits.max_component_bits) {",
      "                if false && bits > u64::from(self.limits.max_component_bits) {"),
     ("drop nominal work admission",
      "self.remaining.checked_sub(amount).ok_or_else(|| {",
      "self.remaining.checked_sub(amount.min(0)).ok_or_else(|| {"),
     ("drop vector address admission",
      "    if count > isize::MAX as usize / slot {",
      "    if false && count > isize::MAX as usize / slot {"),
     ("drop producer statement binding",
      "        if !bound {\n            return Err(Fault(",
      "        if false && !bound {\n            return Err(Fault("),
     ("drop inverse source comparison",
      "            ) => series == input && inverse == result && *order == input.order(),",
      "            ) => inverse == result && *order == input.order(),"),
     ("drop stored certificate acceptance guard",
      "        if !valid {",
      "        if false && !valid {"),
     ("erase noncanonical certificate tail",
      "        if strict && input.coefficients.len() as u64 != n {",
      "        if false && strict && input.coefficients.len() as u64 != n {")],
)

SUITES["wasm-sequence-context-and-replay"] = (
    "crates/axeyum-wasm/src/cas_fps_sequences.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "sequences::tests::"), "wasm-cas"),
    [("drop actual fitted term comparison",
      "    if actual != expected || declared != expected.len() {",
      "    if declared != expected.len() {"),
     ("drop generating recurrence source binding",
      "    if !denominator_bound || g.numerator.len() != c.order.max(1) {",
      "    if g.numerator.len() != c.order.max(1) {"),
     ("drop stored extra certificate acceptance",
      "    if !valid {",
      "    if false && !valid {"),
     ("drop matrix dimension overflow refusal",
      '        .ok_or_else(|| super::limited("fps_address_space_limit"))?;',
      '        .unwrap_or(0);')],
)

SUITES["cas-fps-radius-factor-support"] = (
    "crates/axeyum-cas/src/fps_analytic.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "fps_analytic::"), "wasm-cas"),
    [("zero-power factors cannot introduce singularities",
      "        if self.multiplicity == 0 {",
      "        if false && self.multiplicity == 0 {")],
)

SUITES["cas-fps-machine-conversions"] = (
    "crates/axeyum-cas/src/fps_analytic.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "fps_analytic::"), "wasm-cas"),
    [("restore shared-pool promotion in machine conversion",
      "    Rational::checked_new(value.numer().to_i128()?, value.denom().to_i128()?)",
      "    Rational::from_big_rational(value)")],
)

SUITES["wasm-analytic-admission-and-replay"] = (
    "crates/axeyum-wasm/src/cas_fps_analytic.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "analytic::tests::"), "wasm-cas"),
    [("drop actual producer request binding",
      "    if !bound(&c, p, q, base) {",
      "    if false && !bound(&c, p, q, base) {"),
     ("publish a native checker error as success",
      "    if let Err(error) = result {",
      "    if let Err(error) = result.or::<CheckError>(Ok(())) {"),
     ("erase expanded product degree from work shape",
      "        self.polynomial = self.polynomial.max(n);",
      "        self.polynomial = self.polynomial.max(0);"),
     ("drop actual carried multiplicity admission",
      "        if self.multiplicity > u64::from(l.max_total_multiplicity) {",
      "        if false && self.multiplicity > u64::from(l.max_total_multiplicity) {"),
     ("drop generated numerator width admission",
      "            if c.numer().bits() > u64::from(l.max_component_bits)",
      "            if c.numer().bits().min(0) > u64::from(l.max_component_bits)"),
     ("drop generated denominator width admission",
      "                || c.denom().bits() > u64::from(l.max_component_bits)",
      "                || c.denom().bits().min(0) > u64::from(l.max_component_bits)"),
     ("drop derived analysis degree admission",
      "        if n > u64::from(l.max_analysis_degree) {",
      "        if false && n > u64::from(l.max_analysis_degree) {"),
     ("drop standalone factor count admission",
      '            bounded(1, l.max_factors, "analytic_factor_budget")?;',
      '            bounded(0, l.max_factors, "analytic_factor_budget")?;')],
)

SUITES["wasm-cnf-session-admission"] = (
    "crates/axeyum-wasm/src/cnf_session.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cnf_session::"), "wasm-cas"),
    [("drop operation limit",
      "        if self.operations >= self.limits.max_operations as usize {",
      "        if false && self.operations >= self.limits.max_operations as usize {"),
     ("drop assumption admission",
      '        bounded(raw.len(), self.limits.max_assumptions, "assumption_limit")?;',
      '        bounded(0, self.limits.max_assumptions, "assumption_limit")?;'),
     ("drop native variable admission",
      "            self.limits.max_native_variables,",
      "            u32::MAX,"),
     ("drop persistent literal admission",
      '                bounded(total, self.limits.max_literals, "literal_limit")?;',
      '                bounded(0, self.limits.max_literals, "literal_limit")?;'),
     ("drop proof literal admission",
      "            || count.is_none_or(|n| n > self.max_literals)",
      "            || count.is_none_or(|n| n > self.max_literals.max(usize::MAX))",
      "crates/axeyum-wasm/src/cnf_budget.rs"),
     ("drop source byte admission",
      '        bounded(size, self.limits.max_formula_bytes, "formula_byte_limit")?;',
      '        bounded(0, self.limits.max_formula_bytes, "formula_byte_limit")?;'),
     ("drop scope admission",
      "                    self.limits.max_scopes,",
      "                    u32::MAX,"),
     ("drop batch envelope size",
      '        let mut bytes = json!({"status":"ok","schema":"axeyum.cnf-session-batch.v1","results":[]})\n            .to_string()\n            .len();',
      '        let mut bytes = 0usize;'),
     ("drop owned clause record addressing",
      "    if count > isize::MAX as usize / (2 * std::mem::size_of::<Clause>()) {",
      "    if false && count > isize::MAX as usize / (2 * std::mem::size_of::<Clause>()) {")],
)

SUITES["native-wide-statistics-admission"] = (
    "crates/axeyum-cas/src/stats/bounded.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "stats::bounded::tests::"), "wasm-cas"),
    [("drop native value admission",
      "        if count as u64 > u64::from(self.limits.max_values) {",
      "        if false && count as u64 > u64::from(self.limits.max_values) {"),
     ("drop native component admission",
      "        if n.max(d) > u64::from(self.limits.max_component_bits) {",
      "        if false && n.max(d) > u64::from(self.limits.max_component_bits) {"),
     ("drop native intermediate admission",
      "            .any(|n| *n > u64::from(self.limits.max_intermediate_bits))",
      "            .any(|n| false && *n > u64::from(self.limits.max_intermediate_bits))"),
     ("drop native work admission",
      "        if next > self.limits.max_work_bits {",
      "        if false && next > self.limits.max_work_bits {"),
     ("drop native address admission",
      "    if count > isize::MAX as usize / slot {",
      "    if false && count > isize::MAX as usize / slot {"),
     ("drop native copy charge",
      "        self.charge(add(n, d)?)?;\n        Ok(v.clone())",
      "        self.charge(add(n, d)?.min(0))?;\n        Ok(v.clone())"),
     ("drop native index allocation charge",
      "                .checked_mul(128)",
      "                .checked_mul(0)"),
     ("drop raw denominator validation",
      "            if v.denom() <= &BigInt::zero() {",
      "            if false && v.denom() <= &BigInt::zero() {")],
)

SUITES["native-cnf-derived-admission"] = (
    "crates/axeyum-cnf/src/proof_sat/incremental.rs",
    Cargo(("-p", "axeyum-cnf", "--lib", "derivation_tests::"), "wasm-cas"),
    [("drop derived clause admission",
      "            if clauses > self.usage.limits.max_clauses {",
      "            if false && clauses > self.usage.limits.max_clauses {"),
     ("drop derived literal admission",
      "            if literals > self.usage.limits.max_literals {",
      "            if false && literals > self.usage.limits.max_literals {"),
     ("drop native variable ID dimension",
      "    u32::try_from(count).is_ok() && count <= capacity",
      "    true && count <= capacity"),
     ("drop target variable capacity",
      "    u32::try_from(count).is_ok() && count <= capacity",
      "    u32::try_from(count).is_ok() && count <= capacity.max(u64::MAX)"),
     ("drop clause storage addressing",
      "    clauses <= clause_capacity && literals <= literal_capacity",
      "    clauses <= clause_capacity.max(u64::MAX) && literals <= literal_capacity"),
     ("drop literal storage addressing",
      "    clauses <= clause_capacity && literals <= literal_capacity",
      "    clauses <= clause_capacity && literals <= literal_capacity.max(u64::MAX)"),
     ("retain a refused search trail",
      "        if outcome.is_err() {",
      "        if false && outcome.is_err() {"),
     ("partially charge a rejected literal batch",
      "            if literals > self.usage.limits.max_literals {",
      "            if literals > self.usage.limits.max_literals { self.usage.clauses = clauses;"),
     ("accept a clause cap below admitted usage",
      "        if limits.max_clauses < budget.usage.clauses",
      "        if limits.max_clauses.min(0) < budget.usage.clauses.min(0)"),
     ("accept a literal cap below admitted usage",
      "|| limits.max_literals < budget.usage.literals",
      "|| limits.max_literals.min(0) < budget.usage.literals.min(0)"),
     ("erase the last refusal on limit update",
      "        budget.usage.limits = limits;",
      "        budget.usage.last_limit = None; budget.usage.limits = limits;")],
)
SUITES["wasm-cnf-proof-recording-admission"] = (
    "crates/axeyum-wasm/src/cnf_budget.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cnf_budget::tests::"), "wasm-cas"),
    [("drop producer proof step limit",
      "        if self.steps.len() >= self.max_steps\n",
      "        if false && self.steps.len() >= self.max_steps\n"),
     ("drop producer proof literal limit",
      "            || count.is_none_or(|n| n > self.max_literals)",
      "            || count.is_none_or(|n| n > self.max_literals.max(usize::MAX))"),
     ("drop producer proof byte limit",
      "            || bytes.is_none_or(|n| n > self.max_bytes)",
      "            || bytes.is_none_or(|n| n > self.max_bytes.max(u64::MAX))"),
     ("drop source plus proof address admission",
      "            || addressable != Some(true)",
      "            || false && addressable != Some(true)"),
     ("drop mandatory source variable admission",
      "        if !variable_storage_addressable(f.variable_count() as u64) {",
      "        if false && !variable_storage_addressable(f.variable_count() as u64) {")],
)

SUITES["native-cnf-literal-conversion"] = (
    "crates/axeyum-cnf/src/drat.rs",
    Cargo(("-p", "axeyum-cnf", "--lib", "literal_conversion_tests::"), "wasm-cas"),
    [("shift valid literal indices",
      "        .checked_sub(1)\n        .and_then(|n| usize::try_from(n).ok())",
      "        .checked_sub(0)\n        .and_then(|n| usize::try_from(n).ok())")],
)
SUITES["wasm-cnf-evidence-admission"] = (
    "crates/axeyum-wasm/src/evidence.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "evidence::admission_tests::"), "wasm-cas"),
    [
        ("drop fixed request admission", "    bytes <= FIXED_REQUEST_BYTES", "    bytes <= FIXED_REQUEST_BYTES.max(usize::MAX)"),
        ("drop scoped request admission", "if bytes > limits.max_request_bytes as usize {", "if false && bytes > limits.max_request_bytes as usize {"),
        ("drop source byte admission", "if text.len() > limits.max_formula_bytes as usize {", "if false && text.len() > limits.max_formula_bytes as usize {"),
        ("drop source clause admission", "if clauses > u64::from(limits.max_clauses) {", "if false && clauses > u64::from(limits.max_clauses) {"),
        ("drop source literal admission", "if literals.is_none_or(|n| n > u64::from(limits.max_literals)) {", "if false && literals.is_none_or(|n| n > u64::from(limits.max_literals)) {"),
        ("drop proof byte admission", "if bytes > limits.max_proof_bytes as usize {", "if false && bytes > limits.max_proof_bytes as usize {"),
        ("drop target parser headroom", "    bytes <= isize::MAX as usize / (2 * item)", "    bytes <= (isize::MAX as usize / (2 * item)).max(usize::MAX)"),
        ("drop proof step admission", "if self.steps >= u64::from(self.max_steps) {", "if false && self.steps >= u64::from(self.max_steps) {"),
        ("drop per-step literal admission", "if literals > u64::from(self.limits.max_step_literals) {", "if false && literals > u64::from(self.limits.max_step_literals) {"),
        ("drop per-step reference admission", "if references > u64::from(self.limits.max_step_references) {", "if false && references > u64::from(self.limits.max_step_references) {"),
        ("drop cumulative proof literal admission", "if next_literals.is_none_or(|n| n > u64::from(self.limits.max_proof_literals)) {", "if false && next_literals.is_none_or(|n| n > u64::from(self.limits.max_proof_literals)) {"),
        ("drop cumulative proof reference admission", "if next_references.is_none_or(|n| n > u64::from(self.limits.max_proof_references)) {", "if false && next_references.is_none_or(|n| n > u64::from(self.limits.max_proof_references)) {"),
        ("drop clause target headroom", "    clauses <= isize::MAX as u64 / (2 * std::mem::size_of::<Vec<CnfLit>>() as u64)", "    clauses <= (isize::MAX as u64 / (2 * std::mem::size_of::<Vec<CnfLit>>() as u64)).max(u64::MAX)"),
        ("drop literal target headroom", "        && literals <= isize::MAX as u64 / (2 * std::mem::size_of::<CnfLit>() as u64)", "        && literals <= (isize::MAX as u64 / (2 * std::mem::size_of::<CnfLit>() as u64)).max(u64::MAX)"),
        ("drop storage counter admission", "        if !next_clauses", "        if false && !next_clauses"),
        ("drop model value admission", "if assignment.len() > limits.max_assignment_values as usize {", "if false && assignment.len() > limits.max_assignment_values as usize {"),
        ("omit RAT candidate references", "n.saturating_add(1).saturating_add(len as u64)", "n.saturating_add(0).saturating_add(len as u64)"),
        ("omit RAT nested hint references", "n.saturating_add(1).saturating_add(len as u64)", "n.saturating_add(1).saturating_add(len as u64 * 0)"),
    ],
)

SUITES["native-group-admission"] = (
    "crates/axeyum-cas/src/permgroup_admitted.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::admitted::tests::"), "wasm-cas"),
    [
        ("drop group work admission", "            if next.work > l.max_work {", "            if false && next.work > l.max_work {"),
        ("drop group image admission", "            if next.images > l.max_images {", "            if false && next.images > l.max_images {"),
        ("drop group word admission", "            if next.word_codes > l.max_word_codes {", "            if false && next.word_codes > l.max_word_codes {"),
        ("drop group node admission", "            if next.nodes > l.max_nodes {", "            if false && next.nodes > l.max_nodes {"),
        ("drop group degree profile", "        if self.limits.is_some_and(|l| degree as u64 > l.max_degree) {", "        if false && self.limits.is_some_and(|l| degree as u64 > l.max_degree) {"),
        ("drop group degree target", "        if degree > isize::MAX as usize / (2 * size_of::<usize>()) {", "        if false && degree > isize::MAX as usize / (2 * size_of::<usize>()) {"),
        ("drop group storage target", "        if !storage_addressable(next.images, next.word_codes, next.nodes) {", "        if false && !storage_addressable(next.images, next.word_codes, next.nodes) {"),
        ("drop group point range", "        if point >= degree {", "        if false && point >= degree {"),
        ("drop group action dimensions", "            if g.len() != degree {", "            if false && g.len() != degree {"),
        ("drop group image capacity", "    images <= isize::MAX as u64 / (2 * size_of::<usize>() as u64)", "    images <= u64::MAX"),
        ("drop group word capacity", "        && words <= isize::MAX as u64 / (2 * size_of::<i64>().max(size_of::<usize>()) as u64)", "        && words <= u64::MAX"),
        ("drop group node capacity", "        && nodes\n            <= isize::MAX as u64\n                / (2 * size_of::<BTreeMap<usize, Word>>()\n                    .max(size_of::<Permutation>())\n                    .max(size_of::<Vec<usize>>()) as u64)", "        && nodes <= u64::MAX"),
        ("skip complete-chain phase", "        chain::complete(self, &canonical, budget)?;", "        let _ = &canonical;", "crates/axeyum-cas/src/permgroup.rs"),
        ("reset checking lifetime budget", "        let canonical = self.verify_local_admitted(budget)?;", "        *budget = GroupBudget::new(GroupLimits::default());\n        let canonical = self.verify_local_admitted(budget)?;", "crates/axeyum-cas/src/permgroup.rs"),
    ],
)
SUITES["native-group-chain-obligations"] = (
    "crates/axeyum-cas/src/permgroup_chain.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::chain::tests::"), "wasm-cas"),
    [
        ("drop terminal stabilizer", "        if budget.fixes(g, base)? && !budget.identity_test(g, n)? {", "        if false && budget.fixes(g, base)? && !budget.identity_test(g, n)? {"),
        ("drop original generator inclusion", "    if !reduces(copy, base, canonical, gens, 0, n, budget)? {", "    if false && !reduces(copy, base, canonical, gens, 0, n, budget)? {"),
        ("drop Schreier closure", "    if !reduces(g, base, canonical, gens, level + 1, n, budget)? {", "    if false && !reduces(g, base, canonical, gens, level + 1, n, budget)? {"),
        ("drop residual prefix", "    if !budget.fixes(p, prefix)? {", "    if false && !budget.fixes(p, prefix)? {"),
        ("drop common action", "    if a != b {", "    if false && a != b {"),
        ("drop ambient membership", "    if !member_of_verified(c, p, budget)? {", "    if false && !member_of_verified(c, p, budget)? {"),
    ],
)
SUITES["native-group-origin-word"] = (
    "crates/axeyum-cas/src/permgroup_admitted.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::admitted::tests::reduced_origin_words_preserve_native_group_products"), "wasm-cas"),
    [
        ("skip inverse word cancellation", "            if result.last().copied() == Some(invert_code(code)) {", "            if false && result.last().copied() == Some(invert_code(code)) {"),
        ("omit residual word correction", "        for code in correction.chain(prefix).chain(middle).chain(suffix) {", "        for code in prefix.chain(middle).chain(suffix) {"),
    ],
)
SUITES["native-group-generator-index"] = (
    "crates/axeyum-cas/src/permgroup_admitted.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::admitted::tests::generator_index_matches_permutation_equality"), "wasm-cas"),
    [
        ("treat new generators as duplicates", "    Ok(Err(lo))", "    Ok(Ok(0))"),
    ],
)
SUITES["native-group-signed-codes"] = (
    "crates/axeyum-cas/src/permgroup.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::admitted::tests::signed_codes_are_total_scalar_round_trips"), "wasm-cas"),
    [
        ("skip signed inversion", "fn invert_code(code: i64) -> i64 {\n    !code\n}", "fn invert_code(code: i64) -> i64 {\n    code\n}"),
        ("drop signed index complement", "usize::try_from(!code).ok().map(|i| (i, true))", "usize::try_from(code).ok().map(|i| (i, true))"),
    ],
)

SUITES["native-group-standalone-orbit"] = (
    "crates/axeyum-cas/src/permgroup_orbit.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::orbit::tests::"), "wasm-cas"),
    [
        ("drop point domain admission", "    budget.action_point(degree, point)?;", "    budget.degree(degree)?;"),
        ("drop orbit action dimensions", "        if generator.len() != degree {", "        if false && generator.len() != degree {"),
        ("omit generator traversal", "            for generator in generators {", "            for generator in generators.iter().take(0) {"),
        ("drop exact orbit comparison", "    if left != right {", "    if false && left != right {"),
        ("skip independent orbit recomputation", "        let computed =\n            orbit_closure_admitted(&self.original_generators, self.degree, self.point, budget)\n                .map_err(|e| match e {\n                    GroupBuildError::Limit(limit) => OrbitCheckError::Limit(limit),\n                    GroupBuildError::DegreeMismatch => {\n                        OrbitCheckError::Invalid(OrbitStabilizerFailure::DegreeMismatch)\n                    }\n                    GroupBuildError::PointOutOfRange => {\n                        OrbitCheckError::Invalid(OrbitStabilizerFailure::PointOutOfRange)\n                    }\n                    GroupBuildError::OrderOverflow => {\n                        OrbitCheckError::Invalid(OrbitStabilizerFailure::Overflow)\n                    }\n                })?;\n", "        let computed = self.orbit.clone();\n"),
    ],
)

SUITES["wasm-group-receipt-checking"] = (
    "crates/axeyum-wasm/src/cas_group.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::group::tests::each_check_route_spends_verification_budget"), "wasm-cas"),
    [
        ("skip order replay", "Claim::Order(o) => order_check(wire.native_order(o)?.verify_admitted(native)),", "Claim::Order(o) => { let _ = o; Ok(()) },"),
        ("skip membership replay", "            member_check(result.verify_admitted(&group, native))", "            let _ = result; Ok(())"),
        ("skip orbit replay", "Claim::Orbit(o) => orbit_check(wire.native_orbit(o)?.verify_admitted(native)),", "Claim::Orbit(o) => { let _ = o; Ok(()) },"),
        ("skip stabilizer replay", "            orbit_check(wire.native_stabilizer(s)?.verify_admitted(native))", "            let _ = s; Ok(())"),
    ],
)
SUITES["wasm-group-publication-replay"] = (
    "crates/axeyum-wasm/src/cas_group.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", "cas::group::tests::producer_order_replay_uses_the_shared_budget"), "wasm-cas"),
    [("skip encoded receipt replay", "    check_certificate(&certificate, wire, native)?;", "    let _ = &certificate;")],
)

SUITES['wasm-group-wire-admission'] = (
    'crates/axeyum-wasm/src/cas_group.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::native_and_wire_profiles_decline_without_claims'), 'wasm-cas'),
    [('drop wire item admission',
      'if next_items > u64::from(self.limits.max_wire_items) {',
      'if false && next_items > u64::from(self.limits.max_wire_items) {'),
     ('drop wire byte admission',
      'if next_bytes > u64::from(self.limits.max_wire_bytes) {',
      'if false && next_bytes > u64::from(self.limits.max_wire_bytes) {')],
)

SUITES['wasm-group-source-binding'] = (
    'crates/axeyum-wasm/src/cas_group.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::subject_binding_compares_actual_permutations_and_degrees'), 'wasm-cas'),
    [('drop source statement equality',
      "fn require_statement(actual: &Statement<'_>, expected: &Statement<'_>) -> Reply<()> {\n"
      '    if actual != expected {\n'
      '        return Err(rejected(\n'
      '            "encoded receipt names a different source statement",\n'
      '        ));\n'
      '    }\n'
      '    Ok(())\n'
      '}',
      "fn require_statement(actual: &Statement<'_>, expected: &Statement<'_>) -> Reply<()> {\n"
      '    if false && actual != expected {\n'
      '        return Err(rejected(\n'
      '            "encoded receipt names a different source statement",\n'
      '        ));\n'
      '    }\n'
      '    Ok(())\n'
      '}'),
     ('drop membership subject equality',
      'fn require_equal_subject(actual: &Permutation, expected: &Permutation) -> Reply<()> {\n'
      '    if actual != expected {\n'
      '        return Err(rejected("membership receipt names a different subject"));\n'
      '    }\n'
      '    Ok(())\n'
      '}',
      'fn require_equal_subject(actual: &Permutation, expected: &Permutation) -> Reply<()> {\n'
      '    if false && actual != expected {\n'
      '        return Err(rejected("membership receipt names a different subject"));\n'
      '    }\n'
      '    Ok(())\n'
      '}'),
     ('drop membership degree equality',
      'fn require_equal_degree(declared: usize, actual: usize) -> Reply<()> {\n'
      '    if declared != actual {\n'
      '        return Err(rejected(\n'
      '            "membership subject degree does not match its explicit source",\n'
      '        ));\n'
      '    }\n'
      '    Ok(())\n'
      '}',
      'fn require_equal_degree(declared: usize, actual: usize) -> Reply<()> {\n'
      '    if false && declared != actual {\n'
      '        return Err(rejected(\n'
      '            "membership subject degree does not match its explicit source",\n'
      '        ));\n'
      '    }\n'
      '    Ok(())\n'
      '}')],
)

SUITES['wasm-group-scalar-codec'] = (
    'crates/axeyum-wasm/src/cas_group.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::scalar_codec_boundaries_do_not_allocate_large_vectors'), 'wasm-cas'),
    [('drop signed code width', 'if value.len() > 20 {', 'if false && value.len() > 20 {'),
     ('drop order width', 'if value.len() > 39 {', 'if false && value.len() > 39 {'),
     ('drop schema check',
      'if schema != CERTIFICATE_SCHEMA {',
      'if false && schema != CERTIFICATE_SCHEMA {'),
     ('drop wire addressability',
      'fn wire_addressable(items: u64) -> bool {\n'
      '    items\n'
      '        <= isize::MAX as u64\n'
      '            / (2 * size_of::<Value>()\n'
      '                .max(size_of::<String>())\n'
      '                .max(size_of::<Transversal>()) as u64)\n'
      '}',
      'fn wire_addressable(items: u64) -> bool { let _ = items; true }')],
)

SUITES['wasm-group-subject-degree'] = (
    'crates/axeyum-wasm/src/cas_group.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::degree_profile_also_bounds_converted_subjects'), 'wasm-cas'),
    [('drop converted subject degree admission',
      'if n > self.limits.max_degree as usize {',
      'if false && n > self.limits.max_degree as usize {')],
)

SUITES['native-group-abelian-action'] = (
    "crates/axeyum-cas/src/permgroup_abelian.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::abelian::tests::action_dimensions_are_checked_before_pair_operations'), "wasm-group-abelian"),
    [('drop common action dimensions',
      'if generator.len() != degree {',
      'if false && generator.len() != degree {')],
)

SUITES['native-group-abelian-profiles'] = (
    "crates/axeyum-cas/src/permgroup_abelian.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::abelian::tests::degree_and_work_profiles_cover_empty_actions'), "wasm-group-abelian"),
    [('drop degree admission', '    budget.degree(degree)?;', '    let _ = degree;'),
     ('drop source admission work', '    budget.tick(generators.len())?;', '    let _ = generators;')],
)

SUITES['native-group-abelian-replay'] = (
    "crates/axeyum-cas/src/permgroup_abelian.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::abelian::tests::independent_replay_admits_even_the_empty_action'), "wasm-group-abelian"),
    [('skip replay source admission',
      '        action(generators, degree, budget).map_err(|error| match error {',
      '        Ok::<(), GroupBuildError>(()).map_err(|error| match error {')],
)

SUITES['native-group-abelian-predicate'] = (
    "crates/axeyum-cas/src/permgroup_abelian.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::abelian::tests::commuting_predicate_distinguishes_ordinary_group_elements'), "wasm-group-abelian"),
    [('ignore noncommuting images',
      '    Ok((0..degree).all(|point| {',
      '    Ok((0..degree).take(0).all(|point| {')],
)

SUITES['native-group-abelian-production'] = (
    "crates/axeyum-cas/src/permgroup_abelian.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::abelian::tests::valid_receipts_agree_with_exhaustive_small_action_products'), "wasm-group-abelian"),
    [('omit nonabelian witness',
      '                return Ok(AbelianCertificate::NonAbelian { i, j });',
      '                continue;')],
)

SUITES['wasm-group-abelian-wire-replay'] = (
    "crates/axeyum-wasm/src/cas_group.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", 'cas::group::tests::direct_abelianness_admits_publication_and_imported_replay'), "wasm-group-abelian"),
    [('skip direct commutativity receipt replay',
      '        Claim::Abelianness(a) => {\n'
      '            wire.degree(a.degree as usize)?;\n'
      '            wire.object()?;\n'
      '            let generators = wire.native_permutations(&a.original_generators)?;\n'
      '            a.result\n'
      '                .native()\n'
      '                .verify_admitted(&generators, a.degree as usize, native)\n'
      '                .map_err(|e| match e {\n'
      '                    AbelianCheckError::Limit(limit) => native_limit(limit),\n'
      '                    other => rejected(other),\n'
      '                })\n'
      '        }\n',
      '        Claim::Abelianness(a) => { let _ = a; Ok(()) },\n')],
)


SUITES['wasm-group-table-wire-replay'] = (
    'crates/axeyum-wasm/src/cas_group.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::table_and_coset_refusals_publish_no_claim'), 'wasm-group-table-wire'),
    [('skip CayleyTable native wire replay', '        Claim::CayleyTable(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            let receipt = wire.native_cayley(c)?;\n            receipt\n                .verify_admitted(ceiling, native)\n                .map_err(|e| match e {\n                    CayleyCheckError::Limit(l) => native_limit(l),\n                    CayleyCheckError::ElementLimit => limited("group_element_budget"),\n                    CayleyCheckError::Invalid(f) => rejected(f),\n                })\n        }\n', '        Claim::CayleyTable(c) => { let _ = c; Ok(()) },\n'), ('skip Cosets native wire replay', '        Claim::Cosets(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            let receipt = wire.native_cosets(c)?;\n            receipt\n                .verify_admitted(ceiling, native)\n                .map_err(|e| match e {\n                    CosetCheckError::Limit(l) => native_limit(l),\n                    CosetCheckError::ElementLimit => limited("group_element_budget"),\n                    CosetCheckError::Invalid(f) => rejected(f),\n                })\n        }\n', '        Claim::Cosets(c) => { let _ = c; Ok(()) },\n')],
)

SUITES['wasm-group-table-publication'] = (
    "crates/axeyum-wasm/src/cas_group.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", 'cas::group::tests::table_and_coset_publication_spends_native_replay_budget'), "wasm-group-table-wire"),
    [('skip admitted table/coset publication replay',
      '    check_certificate(&certificate, wire, native)?;',
      '    let _ = &certificate;')],
)

SUITES['wasm-group-table-shape'] = (
    "crates/axeyum-wasm/src/cas_group.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", 'cas::group::tests::matrix_shape_and_two_source_statements_are_explicit'), "wasm-group-table-wire"),
    [('drop table square-shape guard',
      '    if rows.len() != n || rows.iter().any(|row| row.len() != n) {',
      '    if false && (rows.len() != n || rows.iter().any(|row| row.len() != n)) {')],
)

SUITES['wasm-group-abelian-publication'] = (
    "crates/axeyum-wasm/src/cas_group.rs",
    Cargo(("-p", "axeyum-wasm", "--lib", 'cas::group::tests::direct_abelianness_admits_publication_and_imported_replay'), "wasm-group-abelian"),
    [('skip direct commutativity publication replay',
      '    check_certificate(&certificate, wire, native)?;',
      '    let _ = &certificate;')],
)

SUITES["native-group-cayley-source"] = (
    "crates/axeyum-cas/src/permgroup.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::tests::cayley_source_inclusion_compares_ordinary_element_sets"), "wasm-group-enumeration"),
    [("drop Cayley source-generator inclusion",
      "        if !index.contains_key(&image_key(permutation, degree)) {",
      "        if false && !index.contains_key(&image_key(permutation, degree)) {")],
)

SUITES['native-group-enumeration-action'] = (
    "crates/axeyum-cas/src/permgroup_enumerate.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::enumerate::tests::action_dimensions_cover_degenerate_sources'), "wasm-group-enumeration"),
    [('drop enumeration action dimensions',
      'if generator.len() != degree {',
      'if false && generator.len() != degree {')],
)

SUITES['native-group-enumeration-bound'] = (
    "crates/axeyum-cas/src/permgroup_enumerate.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::enumerate::tests::element_ceiling_declines_instead_of_publishing_a_prefix'), "wasm-group-enumeration"),
    [('drop empty element ceiling', 'if max_elements == 0 {', 'if false && max_elements == 0 {'),
     ('drop retained element ceiling',
      'if elements.len() >= max_elements {',
      'if false && elements.len() >= max_elements {')],
)

SUITES['native-group-enumeration-volumes'] = (
    "crates/axeyum-cas/src/permgroup_enumerate.rs",
    Cargo(("-p", "axeyum-cas", "--lib", 'permgroup::enumerate::tests::native_profiles_charge_keys_and_retained_nodes_before_growth'), "wasm-group-enumeration"),
    [('omit canonical key image admission',
      '    budget.charge(degree.max(1) as u64, degree as u64, 0, 1)?;',
      '    let _ = budget;')],
)

SUITES["native-group-cayley-action"] = (
    "crates/axeyum-cas/src/permgroup.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "permgroup::tests::cayley_action_degree_compares_ordinary_permutations"), "wasm-group-enumeration"),
    [("drop Cayley action degree admission",
      "        if permutation.len() != degree {",
      "        if false && permutation.len() != degree {")],
)

SUITES['native-group-table-orders'] = (
    "crates/axeyum-cas/src/permgroup_tables.rs",
    Cargo(('-p', 'axeyum-cas', '--lib', '--', 'permgroup::tables::tests::cayley_replay_spends_the_source_order_check', 'permgroup::tables::tests::coset_replay_spends_both_source_order_checks'), "wasm-group-tables"),
    [('skip Cayley source order',
      'fn cayley_order(c: &OrderCertificate, budget: &mut GroupBudget) -> Result<(), CayleyCheckError> '
      '{\n'
      '    c.verify_admitted(budget).map_err(|e| match e {\n'
      '        GroupCheckError::Limit(l) => CayleyCheckError::Limit(l),\n'
      '        GroupCheckError::Invalid(_) => {\n'
      '            CayleyCheckError::Invalid(CayleyTableFailure::GroupCertificateInvalid)\n'
      '        }\n'
      '    })\n'
      '}',
      'fn cayley_order(c: &OrderCertificate, budget: &mut GroupBudget) -> Result<(), CayleyCheckError> '
      '{\n'
      '    Ok::<(), GroupCheckError>(()).map_err(|e| match e {\n'
      '        GroupCheckError::Limit(l) => CayleyCheckError::Limit(l),\n'
      '        GroupCheckError::Invalid(_) => {\n'
      '            CayleyCheckError::Invalid(CayleyTableFailure::GroupCertificateInvalid)\n'
      '        }\n'
      '    })\n'
      '}'),
     ('skip both coset source orders',
      'fn coset_order(\n'
      '    c: &OrderCertificate,\n'
      '    failure: CosetFailure,\n'
      '    budget: &mut GroupBudget,\n'
      ') -> Result<(), CosetCheckError> {\n'
      '    c.verify_admitted(budget).map_err(|e| match e {\n'
      '        GroupCheckError::Limit(l) => CosetCheckError::Limit(l),\n'
      '        GroupCheckError::Invalid(_) => CosetCheckError::Invalid(failure),\n'
      '    })\n'
      '}',
      'fn coset_order(\n'
      '    c: &OrderCertificate,\n'
      '    failure: CosetFailure,\n'
      '    budget: &mut GroupBudget,\n'
      ') -> Result<(), CosetCheckError> {\n'
      '    Ok::<(), GroupCheckError>(()).map_err(|e| match e {\n'
      '        GroupCheckError::Limit(l) => CosetCheckError::Limit(l),\n'
      '        GroupCheckError::Invalid(_) => CosetCheckError::Invalid(failure),\n'
      '    })\n'
      '}')],
)

SUITES['native-group-table-predicates'] = (
    "crates/axeyum-cas/src/permgroup_tables.rs",
    Cargo(('-p', 'axeyum-cas', '--lib', '--', 'permgroup::tables::tests::exact_product_entry_predicate_compares_ordinary_indices', 'permgroup::tables::tests::exact_cover_and_disjointness_compare_ordinary_sets', 'permgroup::tables::tests::native_element_index_preserves_action_and_uniqueness'), "wasm-group-tables"),
    [('drop exact product entry', 'if actual != claimed {', 'if false && actual != claimed {'),
     ('drop complete coset cover',
      'if !group.keys().eq(covered.iter()) {',
      'if false && !group.keys().eq(covered.iter()) {'),
     ('drop disjoint coset cover', 'if !inserted {', 'if false && !inserted {'),
     ('drop unique element index', 'if previous.is_some() {', 'if false && previous.is_some() {')],
)

SUITES['native-group-table-volume'] = (
    "crates/axeyum-cas/src/permgroup_tables.rs",
    Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::tables::tests::native_table_storage_and_lifetime_profiles_are_admitted'), "wasm-group-tables"),
    [('omit native table index volume',
      '        budget.slots(cells)?;',
      '        budget.tick(cells)?;')],
)

SUITES['native-group-coset-source'] = (
    "crates/axeyum-cas/src/permgroup_tables.rs",
    Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::tables::tests::ordinary_non_nested_actions_are_declined_before_receipt_publication'), "wasm-group-tables"),
    [('drop source subgroup containment',
      'if !remaining.contains_key(&key) {',
      'if false && !remaining.contains_key(&key) {')],
)

SUITES['native-group-table-ceiling'] = (
    "crates/axeyum-cas/src/permgroup_tables.rs",
    Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::tables::tests::caller_element_ceiling_can_exceed_the_legacy_table_bound'), "wasm-group-tables"),
    [('drop imported table element ceiling', 'if n > max_elements {', 'if false && n > max_elements {')],
)

SUITES['cas-trust-registry-qualified-impl'] = ('scripts/check-cas-trust-registry.py', Unittest('scripts.tests.test_check_cas_trust_registry'), [('qualified inherent implementation carrier resolution', '    name = m.group(0).rsplit("::", 1)[-1] if m else None', '    name = m.group(0).split("::", 1)[0] if m else None')])

SUITES['native-group-center-ambient-order'] = ('crates/axeyum-cas/src/permgroup_center.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::center::tests::center_replay_spends_ambient_order_budget'), 'wasm-group-center'), [('skip ambient center source order check', '        order_check(\n            &self.group_order,\n            CenterFailure::GroupCertificateInvalid,\n            budget,\n        )?;', '        let _ = &self.group_order;')])

SUITES['native-group-center-center-order'] = ('crates/axeyum-cas/src/permgroup_center.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::center::tests::center_replay_spends_both_order_budgets'), 'wasm-group-center'), [('skip center center source order check', '        order_check(\n            &self.center_order,\n            CenterFailure::CenterCertificateInvalid,\n            budget,\n        )?;', '        let _ = &self.center_order;')])

SUITES['native-group-center-predicates'] = ('crates/axeyum-cas/src/permgroup_center.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::center::tests::ordinary_action_dimensions_and_cardinalities_are_explicit'), 'wasm-group-center'), [('drop center action dimensions', '    if ambient != center {', '    if false && ambient != center {'), ('drop center cardinality comparison', '    actual as u128 == certified', '    let _ = (actual, certified); true'), ('drop exact center set comparison', '    if expected != claimed {', '    if false && expected != claimed {')])

SUITES['native-group-center-selection'] = ('crates/axeyum-cas/src/permgroup_center.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::center::tests::pointwise_selection_allocates_no_product_images'), 'wasm-group-center'), [('drop generator commutation selection', '            if !abelian::commute(&element, generator, degree, budget)? {', '            if false && !abelian::commute(&element, generator, degree, budget)? {')])

SUITES['native-group-center-storage'] = ('crates/axeyum-cas/src/permgroup_center.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::center::tests::center_selection_admits_retained_vector_nodes'), 'wasm-group-center'), [('drop center vector node admission', '    budget.nodes(elements.len().checked_add(1).ok_or(GroupLimit::Nodes)?)?;', '    let _ = elements.len();')])

SUITES['native-group-conjugacy-dimensions'] = ('crates/axeyum-cas/src/permgroup_conjugacy.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::conjugacy::tests::ordinary_orbit_queries_bind_action_dimensions'), 'wasm-group-conjugacy'), [('native-group-conjugacy-dimensions', '    if seed.len() != degree || generators.iter().any(|g| g.len() != degree) {', '    if false && (seed.len() != degree || generators.iter().any(|g| g.len() != degree)) {')])

SUITES['native-group-conjugacy-orbit'] = ('crates/axeyum-cas/src/permgroup_conjugacy.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::conjugacy::tests::a_partition_block_is_not_necessarily_one_orbit'), 'wasm-group-conjugacy'), [('native-group-conjugacy-orbit', '    &visited == expected', '    let _ = (&visited, expected); true')])

SUITES['native-group-conjugacy-order'] = ('crates/axeyum-cas/src/permgroup_conjugacy_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::conjugacy_admitted::tests::genuine_receipt_replay_spends_native_order_budget_first'), 'wasm-group-conjugacy'), [('native-group-conjugacy-order', '        self.group_order\n            .verify_admitted(budget)\n            .map_err(|e| match e {\n                GroupCheckError::Limit(limit) => ConjugacyError::Limit(limit),\n                GroupCheckError::Invalid(_) => ConjugacyError::Invalid(F::GroupCertificateInvalid),\n            })?;', '        let _ = &self.group_order;')])

SUITES['native-group-conjugacy-storage'] = ('crates/axeyum-cas/src/permgroup_conjugacy_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::conjugacy_admitted::tests::orbit_and_partition_storage_are_admitted_before_growth'), 'wasm-group-conjugacy'), [('native-group-conjugacy-storage', '    budget.nodes(2)?;\n    let mut assigned', '    let _ = elements.len();\n    let mut assigned')])

SUITES['native-group-derived-action'] = ('crates/axeyum-cas/src/permgroup_derived.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::derived::tests::ordinary_action_cardinality_and_set_predicates_discriminate'), 'wasm-group-derived'), [('native-group-derived-action', '    if left != right {', '    if false && left != right {')])

SUITES['native-group-derived-cardinality'] = ('crates/axeyum-cas/src/permgroup_derived.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::derived::tests::ordinary_action_cardinality_and_set_predicates_discriminate'), 'wasm-group-derived'), [('native-group-derived-cardinality', '    if actual as u128 != order {', '    if false && actual as u128 != order {')])

SUITES['native-group-derived-set'] = ('crates/axeyum-cas/src/permgroup_derived.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::derived::tests::ordinary_action_cardinality_and_set_predicates_discriminate'), 'wasm-group-derived'), [('native-group-derived-set', '    if expected != claimed {', '    if false && expected != claimed {')])

SUITES['native-group-distinguish-difference'] = ('crates/axeyum-cas/src/permgroup_distinguish_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::distinguish_admitted::tests::difference_predicate_is_an_independent_scalar_check'), 'wasm-group-invariants'), [('checked first-difference claim', '    if expected != claimed {', '    if false && expected != claimed {')])

SUITES['native-group-element-order-storage'] = ('crates/axeyum-cas/src/permgroup_element_order_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::element_order::tests::visited_storage_is_admitted_before_allocation'), 'wasm-group-element-order'), [('visited storage admission', '    budget.nodes(degree + 1)?;', '    // storage admission removed in scratch control')])

SUITES['native-group-invariants-source-comparison'] = ('crates/axeyum-cas/src/permgroup_invariants_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::invariants_admitted::tests::ordinary_source_comparison_preserves_ordered_generator_identity'), 'wasm-group-invariants'), [('complete source-order equality', '    Ok(left == right)', '    Ok(true)')])

SUITES['native-group-normal-closure-action'] = ('crates/axeyum-cas/src/permgroup_normal_closure.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::normal_closure::tests::ordinary_action_cardinality_and_set_predicates_discriminate'), 'wasm-group-normal-closure'), [('native-group-normal-closure-action', '    if left != right {', '    if false && left != right {')])

SUITES['native-group-normal-closure-cardinality'] = ('crates/axeyum-cas/src/permgroup_normal_closure.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::normal_closure::tests::ordinary_action_cardinality_and_set_predicates_discriminate'), 'wasm-group-normal-closure'), [('native-group-normal-closure-cardinality', '    if actual as u128 != order {', '    if false && actual as u128 != order {')])

SUITES['native-group-normal-closure-set'] = ('crates/axeyum-cas/src/permgroup_normal_closure.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::normal_closure::tests::ordinary_action_cardinality_and_set_predicates_discriminate'), 'wasm-group-normal-closure'), [('native-group-normal-closure-set', '    if expected != claimed {', '    if false && expected != claimed {')])

SUITES['native-group-normality-action'] = ('crates/axeyum-cas/src/permgroup_normality.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::normality::tests::ordinary_domain_and_arithmetic_predicates'), 'wasm-group-normality'), [('native-group-normality-action', '    if left != right {', '    if false && left != right {')])

SUITES['native-group-normality-cardinality'] = ('crates/axeyum-cas/src/permgroup_normality.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::normality::tests::ordinary_domain_and_arithmetic_predicates'), 'wasm-group-normality'), [('native-group-normality-cardinality', '    if actual as u128 != expected {', '    if false && actual as u128 != expected {')])

SUITES['native-group-normality-quotient'] = ('crates/axeyum-cas/src/permgroup_normality.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::normality::tests::ordinary_domain_and_arithmetic_predicates'), 'wasm-group-normality'), [('native-group-normality-quotient', '    if subgroup == 0 || !group.is_multiple_of(subgroup) {', '    if false && (subgroup == 0 || !group.is_multiple_of(subgroup)) {')])

SUITES['native-group-sylow-count-cofactor'] = ('crates/axeyum-cas/src/permgroup_sylow_count_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::sylow_count_admitted::tests::count_arithmetic_and_equality_are_ordinary_scalar_predicates'), 'wasm-group-sylow'), [('native-group-sylow-count-cofactor', '    if !(order / power).is_multiple_of(count) {', '    if false && !(order / power).is_multiple_of(count) {')])

SUITES['native-group-sylow-count-congruence'] = ('crates/axeyum-cas/src/permgroup_sylow_count_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::sylow_count_admitted::tests::count_arithmetic_and_equality_are_ordinary_scalar_predicates'), 'wasm-group-sylow'), [('native-group-sylow-count-congruence', '    if count == 0 || count % prime != 1 {', '    if false && (count == 0 || count % prime != 1) {')])

SUITES['native-group-sylow-count-equality'] = ('crates/axeyum-cas/src/permgroup_sylow_count_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::sylow_count_admitted::tests::count_arithmetic_and_equality_are_ordinary_scalar_predicates'), 'wasm-group-sylow'), [('native-group-sylow-count-equality', '    if computed != claimed {', '    if false && computed != claimed {')])

SUITES['native-group-sylow-count-premise'] = ('crates/axeyum-cas/src/permgroup_sylow_count_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::sylow_count_admitted::tests::genuine_sylow_counts_and_ordinary_subgroup_questions'), 'wasm-group-sylow'), [('native-group-sylow-count-premise', '    receipt.verify_admitted(max_elements, budget)?;', '    let _ = &receipt;')])

SUITES['native-group-sylow-primality'] = ('crates/axeyum-cas/src/permgroup_sylow_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::sylow_admitted::tests::prime_domain_and_full_prime_part_are_independent_scalar_predicates'), 'wasm-group-sylow'), [('native-group-sylow-primality', '        if prime.is_multiple_of(divisor) {', '        if false && prime.is_multiple_of(divisor) {')])

SUITES['native-group-sylow-prime-domain'] = ('crates/axeyum-cas/src/permgroup_sylow_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', 'permgroup::sylow_admitted::tests::prime_domain_and_full_prime_part_are_independent_scalar_predicates'), 'wasm-group-sylow'), [('native-group-sylow-prime-domain', '    if prime < 2 {', '    if false && prime < 2 {')])

SUITES['native-iso-image-source'] = ('crates/axeyum-cas/src/permgroup_iso_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::permgroup_iso::admitted_replay::tests::ordered_image_lists_use_exact_source_equality'), 'wasm-group-iso'), [('exact ordered image source', '        if a != b {', '        if false {')])

SUITES['native-iso-relator-storage'] = ('crates/axeyum-cas/src/permgroup_iso_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::permgroup_iso::admitted_replay::tests::relation_word_growth_spends_admission'), 'wasm-group-iso'), [('relator storage before growth', '    budget.slots(length)?;', '    let _ = length;')])

SUITES['native-iso-search-candidate-storage'] = ('crates/axeyum-cas/src/permgroup_iso_search_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::permgroup_iso::admitted_search::tests::candidate_indices_are_admitted_before_growth'), 'wasm-group-iso-search'), [('candidate storage before growth', '    budget.slots(keys.len())?;', '    let _ = keys;')])

SUITES['native-iso-search-exhaustion-policy'] = ('crates/axeyum-cas/src/permgroup_iso_search_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::permgroup_iso::admitted_search::tests::genuine_found_search_cannot_satisfy_exhaustion_policy'), 'wasm-group-iso-search'), [('found map prevents exhaustion', '    if matches!(outcome, SearchOutcome::Found(_)) {', '    if false {')])

SUITES['native-presentation-decline-policy'] = ('crates/axeyum-cas/src/permgroup_presentation_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::permgroup_iso::admitted_presentation::tests::genuine_completed_enumeration_cannot_satisfy_decline_policy'), 'wasm-group-presentation'), [('native-presentation-decline-policy', '    if outcome.is_some() {', '    if false {')])

SUITES['native-presentation-row-storage'] = ('crates/axeyum-cas/src/permgroup_coset_enumeration_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::permgroup_iso::admitted_presentation::tests::retained_row_storage_has_an_independent_fixed_charge'), 'wasm-group-presentation'), [('native-presentation-row-storage', '        self.budget.slots(words)?;', '        let _ = words;')])

SUITES['native-presentation-table-replay'] = ('crates/axeyum-cas/src/permgroup_presentation_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'permgroup::permgroup_iso::admitted_presentation::tests::genuine_tables_require_exact_replay_equality'), 'wasm-group-presentation'), [('native-presentation-table-replay', '    if expected != claimed {', '    if false {')])

SUITES['native-root-dense-degree-admission'] = ('crates/axeyum-cas/src/sturm_admitted_budget.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'sturm_admitted::tests::expression_degree_is_refused_before_dense_growth'), 'wasm-root-analysis'), [('native-root-dense-degree-admission', '            if exponent > self.limits.max_degree as usize {', '            if false {')])

SUITES['native-root-refinement-admission'] = ('crates/axeyum-cas/src/sturm_admitted.rs', Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'sturm_admitted::tests::refinement_iteration_refusal_cannot_publish_an_estimate'), 'wasm-root-analysis'), [('native-root-refinement-admission', '            budget.step()?;\n            let middle = midpoint(lower, upper, budget)?;', '            // Guard deleted in isolated control.\n            let middle = midpoint(lower, upper, budget)?;')])

SUITES['wasm-group-center-publication'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::center_publication_spends_independently_measured_replay_budget'), 'wasm-group-center-wire'), [('skip center publication replay', '    check_certificate(&certificate, wire, native)?;', '    let _ = &certificate;')])

SUITES['wasm-group-center-wire-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::center_refusals_and_imports_spend_admission_without_claims'), 'wasm-group-center-wire'), [('skip center native wire replay', '        Claim::Center(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_center(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(|error| match error {\n                    CenterCheckError::Limit(limit) => native_limit(limit),\n                    CenterCheckError::ElementLimit => limited("group_element_budget"),\n                    CenterCheckError::DegreeMismatch => rejected("center action dimensions differ"),\n                    CenterCheckError::Invalid(failure) => rejected(failure),\n                })\n        }\n', '        Claim::Center(c) => { let _ = c; Ok(()) },\n')])

SUITES['wasm-group-conjugacy-publication'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::conjugacy_publication_replays_after_wire_conversion'), 'wasm-group-conjugacy'), [('wasm-group-conjugacy-publication', '    check_certificate(&certificate, wire, native)?;', '    let _ = &certificate;')])

SUITES['wasm-group-conjugacy-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::conjugacy_refusals_publish_no_claim_and_imports_share_limits'), 'wasm-group-conjugacy'), [('wasm-group-conjugacy-replay', '        Claim::ConjugacyClasses(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_conjugacy(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(conjugacy_error)\n        }', '        Claim::ConjugacyClasses(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-conjugacy-volume'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::conjugacy_volume_counts_all_members_across_classes'), 'wasm-group-conjugacy'), [('wasm-group-conjugacy-volume', '        self.elements(total)', '        let _ = total; Ok(())')])

SUITES['wasm-group-derived-publication'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::derived_subgroup_publication_spends_independently_measured_replay_budget'), 'wasm-group-derived'), [('wasm-group-derived-publication', '    check_certificate(&certificate, wire, native)?;', '    let _ = &certificate;')])

SUITES['wasm-group-derived-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::derived_subgroup_refusals_and_imports_spend_admission_without_claims'), 'wasm-group-derived'), [('wasm-group-derived-replay', '        Claim::DerivedSubgroup(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_derived_subgroup(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(derived_error)\n        }', '        Claim::DerivedSubgroup(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-distinguish-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::invariant_resource_refusals_and_imports_keep_claims_absent'), 'wasm-group-invariants'), [('wasm-group-distinguish-replay', '        Claim::Distinguish(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_distinguish(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(distinguish_error)\n        }', '        Claim::Distinguish(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-invariants-histogram'] = ('crates/axeyum-wasm/src/cas_group_invariants.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::invariant_wire::tests::histogram_insertion_requires_unique_numeric_orders'), 'wasm-group-invariants'), [('numeric histogram key uniqueness', '        Entry::Occupied(_) => Err(invalid("duplicate element-order count")),', '        Entry::Occupied(_) => Ok(()),')])

SUITES['wasm-group-invariants-publication'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::invariant_publication_requires_native_replay'), 'wasm-group-invariants'), [('independent publication replay', '    check_certificate(&certificate, wire, native)?;', '    let _ = &certificate;')])

SUITES['wasm-group-invariants-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::invariant_resource_refusals_and_imports_keep_claims_absent'), 'wasm-group-invariants'), [('wasm-group-invariants-replay', '        Claim::Invariants(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_invariants(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(invariants_error)\n        }', '        Claim::Invariants(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-normal-closure-publication'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::normal_closure_publication_spends_independently_measured_replay_budget'), 'wasm-group-normal-closure'), [('wasm-group-normal-closure-publication', '    check_certificate(&certificate, wire, native)?;', '    let _ = &certificate;')])

SUITES['wasm-group-normal-closure-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::normal_closure_refusals_and_imports_spend_admission_without_claims'), 'wasm-group-normal-closure'), [('wasm-group-normal-closure-replay', '        Claim::NormalClosure(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_normal_closure(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(normal_closure_error)\n        }', '        Claim::NormalClosure(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-normality-normality-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::normality_and_quotient_publication_spend_independent_replay_budget'), 'wasm-group-normality'), [('wasm-group-normality-normality-replay', '        Claim::Normality(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_normality(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(normality_error)\n        }', '        Claim::Normality(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-normality-quotient-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::normality_and_quotient_publication_spend_independent_replay_budget'), 'wasm-group-normality'), [('wasm-group-normality-quotient-replay', '        Claim::QuotientOrder(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_quotient(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(normality_error)\n        }', '        Claim::QuotientOrder(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-sylow-count-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::sylow_refusals_and_imports_spend_admission_without_claims'), 'wasm-group-sylow'), [('wasm-group-sylow-count-replay', '        Claim::SylowCount(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_sylow_count(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(sylow_count_error)\n        }', '        Claim::SylowCount(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-group-sylow-publication'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::sylow_publication_spends_independently_measured_replay_budget'), 'wasm-group-sylow'), [('wasm-group-sylow-publication', '    check_certificate(&certificate, wire, native)?;', '    let _ = &certificate;')])

SUITES['wasm-group-sylow-subgroup-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', 'cas::group::tests::sylow_refusals_and_imports_spend_admission_without_claims'), 'wasm-group-sylow'), [('wasm-group-sylow-subgroup-replay', '        Claim::SylowSubgroup(c) => {\n            let ceiling = wire.limits.max_elements as usize;\n            wire.native_sylow(c)?\n                .verify_admitted(ceiling, native)\n                .map_err(sylow_check_error)\n        }', '        Claim::SylowSubgroup(c) => { let _ = c; Ok(()) }')])

SUITES['wasm-iso-exhaustion-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::iso_genuine_exhaustion_receipt_replays_complete_negative'), 'wasm-group-iso-presentation'), [('wasm-iso-exhaustion-replay', '        Claim::NonIsomorphismSearch(c) => wire\n            .native_exhaustion(c)?\n            .verify_admitted(wire.limits.max_elements as usize, native)\n            .map_err(search_error),', '        Claim::NonIsomorphismSearch(c) => { let _ = wire.native_exhaustion(c)?; Ok(()) },')])

SUITES['wasm-iso-positive-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::iso_presentation_resource_refusals_never_publish_receipts'), 'wasm-group-iso-presentation'), [('wasm-iso-positive-replay', '        Claim::Isomorphism(c) => wire\n            .native_iso(c)?\n            .verify_admitted(native)\n            .map_err(iso_error),', '        Claim::Isomorphism(c) => { let _ = wire.native_iso(c)?; Ok(()) },')])

SUITES['wasm-iso-presentation-publication'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::iso_presentation_publication_requires_additional_native_replay'), 'wasm-group-iso-presentation'), [('wasm-iso-presentation-publication', '    check_certificate(&certificate, wire, native)?;', '    let _ = &certificate;')])

SUITES['wasm-presentation-bound-binding'] = ('crates/axeyum-wasm/src/cas_group_iso.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::presentation_genuine_completed_and_declined_scopes_round_trip'), 'wasm-group-iso-presentation'), [('wasm-presentation-bound-binding', '            max_cosets: Some(self.max_cosets),', '            max_cosets: None,')])

SUITES['wasm-presentation-decline-bound'] = ('crates/axeyum-wasm/src/cas_group_iso.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::iso_wire::tests::decline_observation_is_bound_to_requested_limit'), 'wasm-group-iso-presentation'), [('requested decline bound', '    if requested != observed {', '    if false {')])

SUITES['wasm-presentation-replay'] = ('crates/axeyum-wasm/src/cas_group.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::tests::iso_presentation_resource_refusals_never_publish_receipts'), 'wasm-group-iso-presentation'), [('wasm-presentation-replay', '        Claim::Presentation(c) => wire\n            .native_presentation(c)?\n            .verify_admitted(c.max_cosets(), native)\n            .map_err(presentation_error),', '        Claim::Presentation(c) => { let _ = wire.native_presentation(c)?; Ok(()) },')])

SUITES['wasm-root-component-normalization'] = ('crates/axeyum-wasm/src/cas_roots.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::roots::tests::reducible_components_preserve_machine_value_with_bounded_normalization'), 'wasm-root-components'), [('temporary component bit admission', '    if n > u64::from(outer.max_estimated_bits) || d > u64::from(outer.max_estimated_bits) {', '    if false {'), ('temporary reduction shares work and payload', '    b.admit_conversion(work, bytes).map_err(failure)?;', '    let _ = (work, bytes);')])

SUITES['wasm-root-output-admission'] = ('crates/axeyum-wasm/src/cas_roots.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::roots::tests::native_root_refusals_do_not_publish_partial_results'), 'wasm-root-wire'), [('root output quota before publication', '    if bytes > limits.max_output_bytes as usize {', '    if false {')])

SUITES['wasm-root-shared-conversion-admission'] = ('crates/axeyum-cas/src/sturm_admitted_budget.rs', Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::roots::tests::native_root_conversion_and_analysis_share_request_allowance'), 'wasm-root-wire'), [('conversion work shares native allowance', '        self.tick(work)?;\n        self.normalization', '        // Guard deleted in isolated control.\n        self.normalization'), ('conversion payload shares normalization allowance', '        self.normalization\n            .charge_storage(nominal_bytes)\n            .map_err(RootError::NormalizationLimited)', '        let _ = nominal_bytes;\n        Ok(())')])

SUITES["native-matrix-primality-admission"] = (
    "crates/axeyum-cas/src/matgroup_admitted.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "--release", "matgroup::admitted::tests::primality_work_is_shared_with_downstream_group_allowance"), "wasm-matrix-admission"),
    [("primality shares group work", "    budget.work(13 * span * span * span * 16)?;", "    // Work guard deleted in isolated control.")],
)

SUITES["native-matrix-copy-admission"] = (
    "crates/axeyum-cas/src/matgroup_admitted.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "--release", "matgroup::admitted::tests::matrix_copy_is_admitted_before_allocation"), "wasm-matrix-admission"),
    [("matrix copy is admitted", "    budget.bytes(bytes)?;", "    // Copy guard deleted in isolated control.")],
)

SUITES["native-matrix-point-count-admission"] = (
    "crates/axeyum-cas/src/matgroup_points_admitted.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "--release", "matgroup::admitted::points::tests::degree_refusal_has_an_independent_positive_control"), "wasm-matrix-points"),
    [("point count before multiplication", "    if increment > limit || current > (limit - increment) / p {", "    if false {")],
)

SUITES["native-matrix-point-storage-admission"] = (
    "crates/axeyum-cas/src/matgroup_points_admitted.rs",
    Cargo(("-p", "axeyum-cas", "--lib", "--release", "matgroup::admitted::points::tests::full_point_storage_is_admitted_before_output_allocation"), "wasm-matrix-points"),
    [("full point storage before allocation", "    budget.bytes(bytes)?;", "    // Storage guard deleted in isolated control.")],
)

SUITES['native-matrix-action-copy-admission'] = (
    'crates/axeyum-cas/src/matgroup_action_admitted.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'matgroup::admitted::action::tests::source_copy_admission_has_same_profile_positive_control'), "wasm-matrix-actions"),
    [('action source copy is admitted', '    budget.bytes(copy_bytes)?;', '    // Copy admission deleted in isolated control.')],
)

SUITES['native-matrix-action-point-replay'] = (
    'crates/axeyum-cas/src/matgroup_action_admitted.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'matgroup::admitted::action::tests::point_comparison_rejects_distinct_ordinary_arrays'), "wasm-matrix-actions"),
    [('canonical points are compared', '    if expected != actual {', '    if false {')],
)

SUITES['native-matrix-action-image-replay'] = (
    'crates/axeyum-cas/src/matgroup_action_admitted.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'matgroup::admitted::action::tests::image_comparison_rejects_distinct_permutations_and_counts'), "wasm-matrix-actions"),
    [('image count is checked', '    if expected.len() != actual.len() {', '    if false {'), ('each image is checked', '        if expected_image != actual_image {', '        if false {')],
)

SUITES['native-matrix-action-source-binding'] = (
    'crates/axeyum-cas/src/matgroup_action_admitted.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'matgroup::admitted::action::tests::source_comparison_preserves_ordered_generators_and_degree'), "wasm-matrix-actions"),
    [('ordered group source is bound', '    if expected_degree != actual_degree || expected != actual {', '    if false {')],
)

SUITES['wasm-matrix-source-binding'] = (
    'crates/axeyum-wasm/src/cas_group_matrix.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::matrix_wire::tests::genuine_receipt_binds_the_expected_matrix_source'), "wasm-matrix-wire"),
    [('bind expected matrix source', '    if action.p != source.p\n        || action.n != source.n\n        || action.action != source.action\n        || action.generators != source.generators\n    {', '    if false {')],
)

SUITES['wasm-matrix-scalar-admission'] = (
    'crates/axeyum-wasm/src/cas_group_matrix.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::matrix_wire::tests::conversion_admits_scalar_bytes_before_scanning_and_parsing'), "wasm-matrix-wire"),
    [('scalar bytes before scan', '    wire.charge(1, text.len() as u64 + 64)?;', '    // Scalar admission deleted in isolated control.')],
)

SUITES['wasm-matrix-publication-replay'] = (
    'crates/axeyum-wasm/src/cas_group_matrix.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::matrix_wire::tests::publication_includes_independently_measured_native_replay'), "wasm-matrix-wire"),
    [('action replay before publication', '                action.verify_admitted(native).map_err(action_error)?;', '                // Action replay deleted in isolated control.'), ('order replay before publication', '                group.verify_admitted(native).map_err(action_error)?;', '                // Order replay deleted in isolated control.')],
)

SUITES['wasm-matrix-import-replay'] = (
    'crates/axeyum-wasm/src/cas_group_matrix.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::matrix_wire::tests::genuine_import_replay_refuses_zero_work_without_partial_claims'), "wasm-matrix-wire"),
    [('imported action replay', '                Claim::Action { .. } => action.verify_admitted(native).map_err(action_error)?,', '                Claim::Action { .. } => (),'), ('imported action/order replay', '                    verify_matrix_action_and_order_admitted(&action, &order, native)\n                        .map_err(action_error)?;', '                    let _ = (&action, &order, native);')],
)

SUITES['wasm-matrix-output-admission'] = (
    'crates/axeyum-wasm/src/cas_group_matrix.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::group::matrix_wire::tests::output_projection_admission_has_same_profile_positive_control'), "wasm-matrix-wire"),
    [('receipt measurement before summary', '\n    measure_receipt(receipt, wire)?;', '\n    // Receipt admission deleted in isolated control.'), ('receipt measurement before projection', '\n        measure_receipt(receipt, wire)?;', '\n        // Projection admission deleted in isolated control.')],
)

SUITES['native-homology-full-dimension-binding'] = (
    'crates/axeyum-cas/src/homology.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'homology::tests::full_dimension_binding_checks_both_directions_and_matching_complexes'), "wasm-homology-binding"),
    [
        ('full complex dimension is bound', '    if expected != reported {', '    if false {'),
        ('entry point checks expected dimension', '        full_complex_dimension_matches(complex.max_dimension(), self.max_dimension)?;', '        // Dimension call deleted in isolated control.'),
    ],
)

SUITES['native-normalform-cell-admission'] = (
    'crates/axeyum-cas/src/normalforms_admitted.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'normalforms::admitted::tests::repeated_input_copies_share_cell_admission_with_a_positive_control'), "wasm-normalforms-admission"),
    [
        ('cumulative cells before copying', '        if next.coefficients > self.limits.coefficients {', '        if false {'),
        ('input entry point admits allocation', '        self.admit_matrix(source.rows(), source.cols())?;', '        // Matrix admission deleted in isolated control.'),
    ],
)
SUITES['native-normalform-storage-admission'] = (
    'crates/axeyum-cas/src/normalforms_admitted.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'normalforms::admitted::tests::payload_reservations_share_storage_and_reject_atomically'), "wasm-normalforms-admission"),
    [('cumulative nominal storage', '        if next.storage_bytes > self.limits.storage_bytes {', '        if false {')],
)
SUITES['native-normalform-work-admission'] = (
    'crates/axeyum-cas/src/normalforms_admitted.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'normalforms::admitted::tests::iteration_and_conversion_work_share_one_allowance'), "wasm-normalforms-admission"),
    [
        ('work shared across conversion and iterations', '        if next.work > self.limits.work {', '        if false {'),
        ('iterations shared across calls', '        if next.iterations > self.limits.iterations {', '        if false {'),
    ],
)

SUITES['native-normalform-engine'] = (
    'crates/axeyum-cas/src/normalforms_admitted_engine.rs',
    Cargo(('-p', 'axeyum-cas', '--lib', '--release', 'normalforms::admitted::engine::tests::'), "wasm-normalforms-engine"),
    [
        ('complete expected source is bound', '    if !equal(&expected, source, budget)? {', '    if false {'),
        ('product equality is checked', '    if !equal(product, claimed, budget)? {', '    if false {'),
        ('Smith publication replays', '    let certificate = search::smith(source, budget)?;\n    certificate.verify(source, budget)?;', '    let certificate = search::smith(source, budget)?;'),
        ('Hermite publication replays', '    let certificate = search::hermite(source, budget)?;\n    certificate.verify(source, budget)?;', '    let certificate = search::hermite(source, budget)?;'),
        ('Smith off-diagonal entries vanish', '            if row != col && matrix.data[row][col] != 0 {', '            if false {'),
        ('Smith diagonal is nonnegative', '        if value < 0 {', '        if false {'),
        ('Smith divisibility and trailing zeros', '        if let Some(prior) = previous\n            && ((prior == 0 && value != 0) || (prior != 0 && value.checked_rem(prior) != Some(0)))\n        {', '        if false {'),
        ('Hermite pivots and zero rows', '        if seen_zero || value <= 0 || previous.is_some_and(|prior| prior >= col) {', '        if false {'),
        ('Hermite above-pivot residues', '            if matrix.data[above][col] < 0 || matrix.data[above][col] >= value {', '            if false {'),
        ('integer determinant is a unit', '    if !matches!(determinant(matrix, budget)?, -1 | 1) {', '    if false {'),
        ('search step admission', '            budget.admit_iteration(1)?;', '            // Iteration admission deleted in isolated control.', 'crates/axeyum-cas/src/normalforms_admitted_search.rs'),
        ('numeric copy admission', '    budget.admit_matrix(input.rows, input.cols)?;', '    // Copy admission deleted in isolated control.'),
    ],
)

SUITES['wasm-normalform-scalar-admission'] = (
    'crates/axeyum-wasm/src/cas_normalforms.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::normalforms::tests::scalar_admission_precedes_scanning_and_parsing'), 'wasm-normalforms-wire'),
    [('scalar bytes/work before parsing', '    charge(\n        budget,\n        work,\n        bytes\n            .checked_add(64)\n            .ok_or_else(|| limited("normalform_storage_budget"))?,\n    )?;', '    // Scalar admission deleted in isolated control.')],
)

SUITES['wasm-normalform-replay'] = (
    'crates/axeyum-wasm/src/cas_normalforms.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::normalforms::tests::publication_and_import_need_replay_before_projection'), 'wasm-normalforms-wire'),
    [('same imported checker before projection', '    verify_receipt(receipt, expected, outer, budget)?;', '    // Imported/publication replay deleted in isolated control.')],
)

SUITES['wasm-normalform-output'] = (
    'crates/axeyum-wasm/src/cas_normalforms.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::normalforms::tests::output_admission_precedes_receipt_and_json_growth'), 'wasm-normalforms-wire'),
    [('Smith payload before wire conversion', '        native_output_admission(\n            &[\n                &native.source,\n                &native.left,\n                &native.diagonal,\n                &native.right,\n            ],\n            limits,\n            budget,\n        )?;', '        // Smith output admission deleted in isolated control.'), ('Hermite payload before wire conversion', '        native_output_admission(\n            &[&native.source, &native.left, &native.hermite],\n            limits,\n            budget,\n        )?;', '        // Hermite output admission deleted in isolated control.'), ('payload size before wire conversion', '    check_output(bytes, limits)?;', '    // Native output-size guard deleted in isolated control.'), ('JSON projection output bound', '    check_output(bound, limits)?;', '    // JSON output bound deleted in isolated control.')],
)

SUITES['wasm-normalform-projection'] = (
    'crates/axeyum-wasm/src/cas_normalforms.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::normalforms::tests::wire_matrix_projection_admits_cells_before_copying'), 'wasm-normalforms-wire'),
    [('wire coefficient cells before copying', '    budget\n        .admit_matrix(matrix.rows(), matrix.cols())\n        .map_err(native_error)?;', '    // Projection cell admission deleted in isolated control.')],
)

SUITES['wasm-normalform-address'] = (
    'crates/axeyum-wasm/src/cas_normalforms.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::normalforms::tests::typed_vector_addressability_precedes_allocation'), 'wasm-normalforms-wire'),
    [('typed vector address-space bound', '        .filter(|&bytes| bytes <= isize::MAX as usize)', '        // Address-space bound deleted in isolated control.')],
)

SUITES['native-homology-face-admission'] = (
    'crates/axeyum-cas/src/homology_admitted.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::tests::point_expansion_admits_every_copy_and_counter_phase'), 'wasm-homology-admission'),
    [('source sorting/copy before allocation', '        reserve_list::<usize>(simplex.len(), sorting, budget)?;', '        // Admission deleted in isolated control.'), ('subset counter before allocation', '        reserve_list::<bool>(vertices.len(), width, budget)?;', '        // Admission deleted in isolated control.'), ('face traversal and metadata before work', '            budget.admit_conversion(work, 128)?;', '            // Admission deleted in isolated control.'), ('face payload before copying', '            reserve_list::<usize>(length, count(length)?, budget)?;', '            // Admission deleted in isolated control.')],
)

SUITES['native-homology-boundary-admission'] = (
    'crates/axeyum-cas/src/homology_admitted.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::tests::edge_boundary_admits_index_payload_and_deletion_scratch'), 'wasm-homology-admission'),
    [('dense expression payload before allocation', '    reserve_list::<CasExpr>(cells, count(cells)?, budget)?;', '    // Admission deleted in isolated control.'), ('borrowed row index before allocation', '    budget.admit_conversion(key_work, index_bytes)?;', '    // Admission deleted in isolated control.'), ('deletion scratch before allocation', '                reserve_list::<usize>(simplex.len(), work, budget)?;', '                // Admission deleted in isolated control.')],
)

SUITES['native-homology-cell-admission'] = (
    'crates/axeyum-cas/src/homology_admitted.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::tests::boundary_cells_are_admitted_with_a_positive_control'), 'wasm-homology-admission'),
    [('dense numeric cells before allocation', '    budget.admit_matrix(rows, cols)?;', '    // Admission deleted in isolated control.')],
)

SUITES['native-homology-address-admission'] = (
    'crates/axeyum-cas/src/homology_admitted.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::tests::addressability_is_checked_without_allocating_a_list'), 'wasm-homology-admission'),
    [('target list addressability', '    if bytes > isize::MAX as usize {', '    if false {')],
)

SUITES['native-homology-engine-source'] = (
    'crates/axeyum-cas/src/homology_admitted_engine.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::engine::tests::unchanged_genuine_receipt_binds_labels_and_full_dimension'), 'wasm-homology-engine'),
    [('complete canonical complex equality', '    if expected != carried {', '    if false {'), ('verifier invokes source binding', '        bind_source(expected, &self.complex, budget)?;', '        // Source binding deleted in isolated control.'), ('verifier invokes full population check', '        population(\n            dimension,\n            self.max_dimension,\n            self.smith.len(),\n            self.report.simplex_counts.len(),\n            self.report.betti.len(),\n            self.report.torsion.len(),\n        )?;', '        // Population call deleted in isolated control.')],
)

SUITES['native-homology-engine-population'] = (
    'crates/axeyum-cas/src/homology_admitted_engine.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::engine::tests::complete_population_is_an_ordinary_shape_question'), 'wasm-homology-engine'),
    [('full dimension and exact populations', '    if claimed_dimension != dimension\n        || smith != boundaries\n        || counts != degrees\n        || betti != degrees\n        || torsion != degrees\n    {', '    if false {')],
)

SUITES['native-homology-engine-chain'] = (
    'crates/axeyum-cas/src/homology_admitted_engine.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::engine::tests::chain_zero_is_an_ordinary_integer_matrix_question'), 'wasm-homology-engine'),
    [('chain product is zero', '            if sum != 0 {', '            if false {'), ('chain work before arithmetic', '    budget.admit_conversion(work, 64)?;', '    // Chain admission deleted in isolated control.')],
)

SUITES['native-homology-engine-report'] = (
    'crates/axeyum-cas/src/homology_admitted_engine.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::engine::tests::invariant_comparison_is_an_ordinary_report_question'), 'wasm-homology-engine'),
    [('complete invariant report equality', '    if claimed != expected {', '    if false {')],
)

SUITES['native-homology-engine-publication'] = (
    'crates/axeyum-cas/src/homology_admitted_engine.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::engine::tests::publication_needs_independently_measured_full_replay'), 'wasm-homology-engine'),
    [('complete independent publication replay', '    certificate.verify(complex, budget)?;', '    // Publication replay deleted in isolated control.')],
)

SUITES['native-homology-engine-work'] = (
    'crates/axeyum-cas/src/homology_admitted_engine.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::admitted::engine::tests::chain_work_admits_outer_visits_and_checked_products'), 'wasm-homology-engine'),
    [('dot-product visits are admitted', '    let visits = terms.checked_add(1).ok_or(Limit::Work)?;', '    let visits = terms;')],
)

SUITES['wasm-homology-wire-source'] = (
    'crates/axeyum-wasm/src/cas_homology.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::homology::tests::early_source_binding_is_an_ordinary_complex_question'), 'wasm-homology-wire'),
    [('canonical source equality', '    if expected != carried {', '    if false {')],
)

SUITES['wasm-homology-wire-population'] = (
    'crates/axeyum-wasm/src/cas_homology.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::homology::tests::complete_population_is_an_ordinary_shape_question'), 'wasm-homology-wire'),
    [('expected full dimension', '    if claimed != Some(dimension)', '    if false'), ('complete Smith population', '        || Some(smith) != degrees.checked_add(1)', ''), ('complete counts population', '        || counts != degrees', ''), ('complete Betti population', '        || betti != degrees', ''), ('complete torsion population', '        || torsion != degrees', '')],
)

SUITES['wasm-homology-wire-copy'] = (
    'crates/axeyum-wasm/src/cas_homology.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::homology::tests::source_copy_admits_outer_and_vertex_payloads'), 'wasm-homology-wire'),
    [('outer source-copy list admission', '    list::<Vec<u32>>(source.maximal_simplices.len(), budget)?;', '    // Outer copy admission deleted in isolated control.'), ('vertex-copy payload admission', '        list::<u32>(face.len(), budget)?;', '        // Vertex copy admission deleted in isolated control.')],
)

SUITES['wasm-homology-wire-projection'] = (
    'crates/axeyum-wasm/src/cas_homology.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::homology::tests::genuine_receipt_projection_spends_its_allowance'), 'wasm-homology-wire'),
    [('JSON projection allocation admission', '    charge(budget, units, bytes)?;', '    // Projection admission deleted in isolated control.')],
)

SUITES['wasm-homology-wire-replay'] = (
    'crates/axeyum-wasm/src/cas_homology.rs',
    Cargo(('-p', 'axeyum-wasm', '--lib', '--release', 'cas::homology::tests::genuine_import_requires_full_native_replay_after_conversion'), 'wasm-homology-wire'),
    [('full native replay after wire conversion', '    certificate.verify(expected, budget).map_err(native_error)', '    Ok(certificate.report)')],
)

SUITES['native-homology-coefficient-population'] = (
    'crates/axeyum-cas/src/homology_coefficients.rs',
    Cargo(('-p','axeyum-cas','--lib','--release','homology::coefficients::tests::complete_degree_population_is_an_ordinary_source_shape_question'), 'wasm-homology-coefficient-binding'),
    [('complete outer coefficient population', '    if claimed_dimension != expected_dimension\n        || !rank_f2.keys().copied().eq(0..boundaries)\n        || !rank_q.keys().copied().eq(0..boundaries)\n        || !betti_f2.keys().copied().eq(0..degrees)\n        || !betti_q.keys().copied().eq(0..degrees)\n    {', '    if false {')],
)


# USLM lift of the U.S. Code (`scripts/uscode_uslm.py`), plus the GovInfo
# inline-element whitelist in `scripts/uscode_lift.py`. One mutation per gate;
# each removes the gate and must kill a test in `test_uscode_uslm`.
SUITES["uscode-uslm"] = (
    "scripts/uscode_uslm.py",
    "scripts.tests.test_uscode_uslm",
    [
        ("status read from @status", '    status = el.get("status") or "current"', '    status = "current"'),
        (
            "transfer targets only from codification notes",
            '            if note["topic"] == "codification":',
            "            if True:",
        ),
        ("statute tables kept as rows", '    if tag in ("table", "layout", "toc"):', "    if False:"),
        (
            "footnoteRef markers removed from text",
            '    if tag == "ref" and el.get("class") == "footnoteRef":',
            "    if False:",
        ),
        ("repeated <sup> footnote markers removed", "        if marker in ctx.footnote_by_marker:", "        if False:"),
        ("typeset-fraction numerator kept", "        if id(el) in ctx.fraction_sups:", "        if False:"),
        (
            "unknown element reported",
            '        ctx.report("unknown_element", where, element=tag, namespace=namespace(el))',
            "        pass",
        ),
        (
            "unknown inline class reported",
            '        if tag in INLINE_CLASSES and el.get("class") not in INLINE_CLASSES[tag]:',
            "        if False:",
        ),
        ("DTD/entity declarations refused", '    if b"<!DOCTYPE" in head or b"<!ENTITY" in data:', "    if False:"),
        ("dangling same-title refs flagged", '            ref["exists"] = exists(href)', '            ref["exists"] = True'),
        (
            "range sections cover their members",
            "        return section_of(href) == href and self.find(href) is not None",
            "        return False",
        ),
        ("note group from crossHeading", '                    group = note.get("topic")', "                    group = None"),
        (
            "enacting Act from the first credited law",
            '    if credit and credit["laws"] and credit["laws"][0]["act"]:',
            "    if False:",
        ),
        (
            "GovInfo unknown inline element fails the lift",
            "    if unknown:\n        raise LiftError(",
            "    if False:\n        raise LiftError(",
            "scripts/uscode_lift.py",
        ),
    ],
)

if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
