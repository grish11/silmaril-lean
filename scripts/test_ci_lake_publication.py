import importlib.util
from datetime import datetime, timedelta, timezone
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_lake_publication", HERE / "ci-lake-publication.py")
pub = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pub)

NOW = datetime(2026, 12, 5, 3, 0, tzinfo=timezone.utc)
# Main's history, oldest first.
O, A, B, C = ("0" * 40), ("a" * 40), ("b" * 40), ("c" * 40)
ORDER = {O: 0, A: 1, B: 2, C: 3}
CALLS = []


def relation(base, other):
    """GitHub's compare status of `other` against `base` on the linear history above."""
    CALLS.append((base, other))
    if ORDER[other] == ORDER[base]:
        return "identical"
    return "ahead" if ORDER[other] > ORDER[base] else "behind"


def job(step=None, name="publish / Publish main's Lake build"):
    """A publish job as the jobs API lists it; `step` is the publish step's conclusion, or None
    when the job never reached it (the guard said no, or it was cancelled or queued)."""
    steps = [] if step is None else [{"name": pub.STEP, "conclusion": step}]
    return {"name": name, "conclusion": step, "steps": steps}


PUBLISHED, GUARD_ONLY, FAILED, CANCELLED = [job("success")], [job()], [job("failure")], [job("cancelled")]


def run(commit, minutes_ago=5, status="completed", jobs=PUBLISHED):
    at = NOW - timedelta(minutes=minutes_ago)
    return pub.Run(commit, status, at, at, lambda: pub.published(jobs))


class DispatchTests(unittest.TestCase):
    def dispatch(self, commit, head, runs):
        return pub.dispatch(commit, head, list(runs), NOW, relation)[0]

    def test_head_with_nothing_published_dispatches(self):
        self.assertEqual(self.dispatch(A, A, []), "dispatch")

    def test_published_or_running_publication_of_the_commit_covers_it(self):
        self.assertEqual(self.dispatch(A, A, [run(A)]), "skip")
        self.assertEqual(self.dispatch(A, A, [run(A, status="queued", jobs=[])]), "skip")

    def test_a_run_that_did_not_publish_does_not_cover_it(self):
        for jobs in (GUARD_ONLY, FAILED, CANCELLED):
            with self.subTest(jobs=jobs):
                self.assertEqual(self.dispatch(A, A, [run(A, jobs=jobs)]), "dispatch")

    def test_never_names_a_newer_unchecked_head(self):
        action, reason = pub.dispatch(A, C, [], NOW, relation)
        self.assertEqual(action, "dispatch")
        self.assertIn(f"publishing this run's {A}", reason)

    def test_a_newer_publication_covers_it(self):
        self.assertEqual(self.dispatch(A, C, [run(B, minutes_ago=120)]), "skip")

    def test_moved_on_throttle(self):
        self.assertEqual(self.dispatch(B, C, [run(A, status="in_progress", jobs=[])]), "skip")
        self.assertEqual(self.dispatch(B, C, [run(A, minutes_ago=29)]), "skip")
        self.assertEqual(self.dispatch(B, C, [run(A, minutes_ago=31)]), "dispatch")

    def test_failures_do_not_restart_the_window(self):
        runs = [run(A, minutes_ago=1, jobs=FAILED), run(O, minutes_ago=40)]
        self.assertEqual(self.dispatch(B, C, runs), "dispatch")


class GuardTests(unittest.TestCase):
    def guard(self, commit, attempts=(), runs=()):
        return pub.guard(commit, list(attempts), list(runs), relation)[0]

    def test_publishes_with_nothing_newer(self):
        self.assertEqual(self.guard(B, runs=[run(A), run(O, minutes_ago=50)]), "publish")

    def test_earlier_attempts(self):
        self.assertEqual(self.guard(B, attempts=[PUBLISHED]), "skip")
        for jobs in (GUARD_ONLY, FAILED, CANCELLED, []):
            with self.subTest(jobs=jobs):
                self.assertEqual(self.guard(B, attempts=[jobs]), "publish")

    def test_only_a_publish_step_that_succeeded_covers_the_commit(self):
        self.assertEqual(self.guard(B, runs=[run(B)]), "skip")
        self.assertEqual(self.guard(B, runs=[run(B, jobs=GUARD_ONLY), run(A, minutes_ago=50)]),
                         "publish")

    def test_retry_after_the_successor_was_cancelled_or_replaced(self):
        # A's first attempt deferred to newer B, which then never wrote a seed.
        for successor in (GUARD_ONLY, FAILED, CANCELLED):
            with self.subTest(successor=successor):
                self.assertEqual(self.guard(A, attempts=[GUARD_ONLY],
                                            runs=[run(B, minutes_ago=1, jobs=successor),
                                                  run(O, minutes_ago=50)]), "publish")

    def test_never_publishes_an_older_commit_after_a_newer_one(self):
        self.assertEqual(self.guard(B, runs=[run(C)]), "skip")

    def test_the_scan_stops_at_the_first_ancestor(self):
        CALLS.clear()
        self.assertEqual(self.guard(B, runs=[run(O, minutes_ago=5), run(C, minutes_ago=50)]),
                         "publish")
        self.assertEqual(CALLS, [(B, O)])


class BaseTests(unittest.TestCase):
    def base(self, before, runs, checked_commits):
        return pub.base_for(before, list(runs), relation, lambda c: c in checked_commits)

    def test_a_docs_only_push_that_replaced_a_lean_push(self):
        # B (Lean) was replaced by docs-only C before B's CI ran; A was checked and published.
        self.assertEqual(self.base(B, [run(A)], {A}), (A, False))

    def test_a_manual_publication_of_an_unchecked_commit_does_not_count(self):
        # B was published by hand but its CI never checked it: compare with checked A.
        self.assertEqual(self.base(B, [run(B, minutes_ago=1), run(A, minutes_ago=30)], {A}),
                         (A, False))

    def test_runs_that_did_not_publish_do_not_count(self):
        self.assertEqual(self.base(C, [run(B, jobs=GUARD_ONLY), run(O, minutes_ago=50)], {B, O}),
                         (O, False))

    def test_previous_tip_checked_and_published(self):
        self.assertEqual(self.base(B, [run(B)], {B}), (B, False))

    def test_none_in_view_selects_lean(self):
        self.assertEqual(self.base(B, [run(B)], set()), (B, True))
        self.assertEqual(self.base("x", [], set()), ("x", True))


class WorkflowTests(unittest.TestCase):
    def test_the_publish_step_keeps_the_names_the_guard_reads(self):
        workflow = (HERE.parent / ".github" / "workflows" / "lake-publish.yml").read_text()
        self.assertIn(f"      - name: {pub.STEP}\n", workflow)
        self.assertIn(f"    name: {pub.JOB}\n", workflow)

    def test_ci_keeps_the_lean_job_name_the_base_reads(self):
        self.assertIn("    name: check on prove\n",
                      (HERE.parent / ".github" / "workflows" / "ci-lean.yml").read_text())


if __name__ == "__main__":
    unittest.main()
