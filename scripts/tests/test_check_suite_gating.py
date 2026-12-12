"""Suite names contribute coverage only through recognized test commands."""
from pathlib import Path
import runpy


script = runpy.run_path(str(Path(__file__).resolve().parents[1] / "check-suite-gating.py"))
gated = script["gated"]


def test_comment_prose_and_test_filter_are_not_suite_commands():
    hook = """
# cargo test -p axeyum-solver --test commented
echo 'cargo test -p axeyum-solver --test prose'
cargo test -p axeyum-ir --test wrong_crate
cargo test -p axeyum-solver --test run -- --test filter
"""
    assert gated(hook, {"commented", "prose", "wrong_crate", "run", "filter"}) == {"run"}


def test_wrapped_and_expanded_suite_commands_count():
    hook = r'''
  for suite in first \
    second; do
    gated_test "suite: $suite" \
      cargo test -p axeyum-solver --features full --test "$suite"
  done
  for suite in unused; do
    echo "$suite"
  done
  gated_test "direct" env AXEYUM_TEST=1 \
    cargo test -p axeyum-solver --features full --test direct
'''
    assert gated(hook, {"first", "second", "direct", "unused"}) == {"first", "second", "direct"}
