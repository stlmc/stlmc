import subprocess
import sys
import unittest
from unittest import mock
from pathlib import Path


PROJECT_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_ROOT / "src"))

from stlmc.execution.runner import NormalRunner, ParallelAlgRunner
from stlmc.execution.progress import ProgressTracker
from stlmc.solver.abstract_solver import JobSolver, SolveResult, SolverJob, SolverStatus, ThreadWorker


class FakeClock:
    def __init__(self):
        self.now = 0.0

    def monotonic(self):
        return self.now

    def advance(self, seconds):
        self.now += seconds


class SlowProcess:
    def __init__(self, pid, clock=None):
        self.pid = pid
        self.clock = clock
        self.terminated = False
        self.killed = False
        self.process_group = False
        self.worker_kind = "process"
        self.completion_worker = None

    def poll(self):
        return -9 if self.killed else None

    def terminate(self):
        self.terminated = True

    def kill(self):
        self.killed = True

    def wait(self, timeout=None):
        if self.killed:
            return -9
        if timeout:
            if self.clock is not None:
                self.clock.advance(timeout)
        raise subprocess.TimeoutExpired("fake solver", timeout)


class FinishedProcess:
    def __init__(self, scenario_count):
        self.scenario = "0-{}".format(scenario_count - 1)
        self.scenario_count = scenario_count
        self.worker_kind = "process"
        self.process_group = False
        self.completion_worker = None

    def poll(self):
        return 0


class JoinWorker:
    def __init__(self):
        self.exitcode = None
        self.terminated = False

    def is_alive(self):
        return self.exitcode is None

    def join(self, timeout=None):
        self.exitcode = 0

    def terminate(self):
        self.terminated = True
        self.exitcode = -15


class ParallelRunnerCleanupTest(unittest.TestCase):
    def test_sequential_solve_interrupt_reaps_its_worker(self):
        from stlmc.utils.interrupt import (
            StlmcInterrupted, clear_interrupt, request_interrupt,
        )
        worker = SlowProcess(100)
        job = SolverJob()
        job.set_worker(worker)

        class Solver(JobSolver):
            def submit(self, const, **kwargs):
                return job

        def interrupted_wait(timeout):
            request_interrupt()
            raise TimeoutError()

        try:
            with mock.patch.object(job, 'result', side_effect=interrupted_wait):
                with self.assertRaises(StlmcInterrupted):
                    Solver().solve(object())
            self.assertTrue(worker.terminated)
            self.assertTrue(worker.killed)
        finally:
            clear_interrupt()

    def test_sequential_timeout_reaps_its_worker(self):
        worker = SlowProcess(100)
        job = SolverJob()
        job.set_worker(worker)

        class Solver(JobSolver):
            def submit(self, const, **kwargs):
                return job

        result = Solver().solve(object(), timeout=0)
        self.assertEqual(result.result, 'Unknown')
        self.assertTrue(worker.killed)

    def test_cli_sigterm_interrupts_sequential_wait_without_orphan(self):
        import os
        import select
        import signal
        code = '''
import subprocess, sys
from unittest.mock import patch
from stlmc.cli.mc import main
from stlmc.solver.abstract_solver import JobSolver, SolverJob
class Solver(JobSolver):
    def submit(self, const, **kwargs):
        worker = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])
        job = SolverJob()
        job.set_worker(worker)
        print(worker.pid, flush=True)
        return job
def run(*args):
    Solver().solve(object())
sys.argv = ['stlmc', sys.argv[1]]
with patch('stlmc.update_check.notify_if_outdated'), patch(
        'stlmc.application.workflow.VerificationWorkflow.run', side_effect=run):
    raise SystemExit(main())
'''
        env = dict(os.environ, PYTHONPATH=str(PROJECT_ROOT / 'src'))
        process = subprocess.Popen([sys.executable, '-u', '-c', code, __file__],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
        worker_pid = None
        try:
            self.assertTrue(select.select([process.stdout], [], [], 15)[0])
            worker_pid = int(process.stdout.readline().strip())
            process.send_signal(signal.SIGTERM)
            stdout, stderr = process.communicate(timeout=10)
            self.assertEqual(process.returncode, 130, stdout + stderr)
            self.assertIn('interrupted by user', stdout)
            self.assertNotIn('Traceback', stdout + stderr)
            with self.assertRaises(ProcessLookupError):
                os.kill(worker_pid, 0)
        finally:
            if process.poll() is None:
                process.kill()
            process.communicate()
            if worker_pid is not None:
                try:
                    os.kill(worker_pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

    def test_progress_tracker_keeps_scenario_and_job_units_separate(self):
        progress = ProgressTracker()
        progress.scenario_generated(5)
        progress.job_submitted(5)
        progress.job_completed(5)

        self.assertEqual(progress.snapshot(active_workers=2), {
            "generated": 5,
            "submitted": 5,
            "completed": 5,
            "pending": 0,
            "submitted_jobs": 1,
            "completed_jobs": 1,
            "active_workers": 2,
        })

    def test_solver_job_result_honors_timeout(self):
        job = SolverJob()
        with self.assertRaises(TimeoutError):
            job.result(timeout=0)

    def test_solver_job_normalizes_multiprocessing_worker(self):
        worker = JoinWorker()
        job = SolverJob()
        job.set_worker(worker)
        self.assertIsNone(job.poll())
        self.assertEqual(job.wait(timeout=0.1), 0)
        self.assertEqual(job.poll(), 0)

    def test_thread_worker_exposes_process_compatible_liveness(self):
        worker = ThreadWorker()
        self.assertTrue(worker.is_alive())
        worker.finish()
        self.assertFalse(worker.is_alive())

    def test_completed_batch_counts_all_scenarios(self):
        runner = ParallelAlgRunner(25)
        runner.generated_scenarios = 5
        runner.submitted_scenarios = 5
        runner.submitted_jobs = 1
        worker = FinishedProcess(5)
        runner.procs.add(worker)
        runner.main_queue.put((
            SolveResult("True", None, elapsed=0.1), worker
        ))

        self.assertEqual(runner.check_sat(), (False, None))
        self.assertEqual(runner.completed_scenarios, 5)
        self.assertEqual(runner.completed_jobs, 1)
        self.assertEqual(runner.progress_snapshot()["pending"], 0)

    def test_pending_batch_is_reported_in_scenario_units(self):
        runner = ParallelAlgRunner(25)
        runner.generated_scenarios = 10
        runner.submitted_scenarios = 10
        runner.submitted_jobs = 2
        first = FinishedProcess(5)
        second = FinishedProcess(5)
        runner.procs.update((first, second))
        runner.main_queue.put(("True", None, id(first), 0.1, None))

        self.assertEqual(runner.check_sat(), (False, None))
        snapshot = runner.progress_snapshot()
        self.assertEqual(snapshot["completed"], 5)
        self.assertEqual(snapshot["pending"], 5)
        self.assertEqual(snapshot["completed_jobs"], 1)
        self.assertEqual(snapshot["submitted_jobs"], 2)

    def test_cleanup_uses_one_deadline_for_all_workers(self):
        runner = ParallelAlgRunner(4)
        runner.cleanup_timeout = 0.05
        clock = FakeClock()
        workers = [SlowProcess(pid, clock) for pid in range(100, 104)]
        runner.procs.update(workers)

        with mock.patch(
            "stlmc.execution.cleanup.time.monotonic",
            side_effect=clock.monotonic,
        ):
            runner.kill_all()

        self.assertAlmostEqual(clock.now, runner.cleanup_timeout)
        self.assertFalse(runner.procs)
        self.assertTrue(all(worker.terminated for worker in workers))
        self.assertTrue(all(worker.killed for worker in workers))

    def test_cleanup_falls_back_when_process_group_signal_is_denied(self):
        runner = ParallelAlgRunner(1)
        runner.cleanup_timeout = 0
        worker = SlowProcess(100)
        worker.process_group = True
        runner.procs.add(worker)

        with mock.patch(
            "stlmc.execution.cleanup.os.killpg",
            side_effect=PermissionError(1, "Operation not permitted"),
        ):
            runner.kill_all()

        self.assertTrue(worker.terminated)
        self.assertTrue(worker.killed)
        self.assertFalse(runner.procs)


class TimingProbeSolver(JobSolver):
    def __init__(self, probes):
        super().__init__()
        self.probes = iter(probes)
        self.calls = []
        self.originals = []

    def solve(self, all_consts=None, timeout=None, query_name=""):
        self.calls.append((all_consts, timeout, query_name))
        if timeout is not None:
            return next(self.probes)
        return SolveResult(SolverStatus.UNSAT, None)

    def submit(self, const, on_complete=None, query_name=""):
        job = SolverJob(on_complete)
        self.originals.append((const, query_name, job))
        return job


class TestTimingProbeRunner(unittest.TestCase):
    def test_serial_probe_status_and_exact_fallback(self):
        for status in (SolverStatus.UNSAT, SolverStatus.UNKNOWN, SolverStatus.SAT):
            with self.subTest(status=status):
                runner = NormalRunner()
                solver = TimingProbeSolver([SolveResult(status, "probe model", error="probe")])
                original, probe = object(), object()
                runner.set_debug("candidate")
                runner.set_scenario("S", 3)
                runner.run(solver, original, timing_probe=probe)
                won = status is SolverStatus.SAT
                self.assertEqual(runner.check_sat(), (won, "probe model" if won else None))
                expected = [(probe, 2.0, "candidate_timing")]
                if not won:
                    expected.append((original, None, "candidate"))
                self.assertEqual(solver.calls, expected)
                self.assertFalse(runner.had_unknown)
                self.assertEqual((runner.submitted_scenarios, runner.completed_scenarios), (3, 3))

    def test_parallel_reserves_slot_and_drains_originals_with_metadata(self):
        solver = TimingProbeSolver([
            SolveResult(SolverStatus.UNKNOWN, None, error="timed out"),
            SolveResult(SolverStatus.UNSAT, None),
        ])
        runner = ParallelAlgRunner(2, timing_probes=True)
        originals = [object(), object()]
        for index, original in enumerate(originals):
            runner.set_debug(f"query{index}")
            runner.set_scenario(f"S{index}", index + 2)
            runner.run(solver, original, timing_probe=object())
            self.assertEqual(runner.check_sat(), (False, None))
        self.assertEqual(len(solver.calls), 2)
        self.assertEqual(len(solver.originals), 1)
        self.assertEqual(solver.originals[0][:2], (originals[0], "query0"))
        solver.originals[0][2].complete(SolveResult(SolverStatus.UNSAT, None))
        self.assertEqual(runner.check_sat(), (False, None))
        self.assertEqual(solver.originals[1][:2], (originals[1], "query1"))
        self.assertEqual(solver.originals[1][2].scenario, "S1")
        solver.originals[1][2].complete(SolveResult(SolverStatus.SAT, "fallback model"))
        self.assertEqual(runner.wait_and_check_sat(), (True, "fallback model"))
        self.assertEqual(runner.winning_scenario, "S1")
        self.assertEqual((runner.submitted_scenarios, runner.completed_scenarios), (5, 5))
        self.assertFalse(runner.had_unknown)
        self.assertFalse(runner.unknown_errors)

    def test_parallel_bound_drain_releases_probe_slot(self):
        class CompleteInSecondSlot(TimingProbeSolver):
            def submit(self, const, on_complete=None, query_name=""):
                job = super().submit(const, on_complete, query_name)
                if len(self.originals) == 2:
                    for _, _, active in self.originals:
                        active.complete(SolveResult(SolverStatus.UNSAT, None))
                return job

        solver = CompleteInSecondSlot([])
        runner = ParallelAlgRunner(2, timing_probes=True)
        runner.run(solver, object())
        runner.run(solver, object())
        self.assertEqual(len(solver.originals), 1)
        self.assertEqual(runner.wait_and_check_sat(), (False, None))
        self.assertEqual(len(solver.originals), 2)
        self.assertEqual(runner.completed_scenarios, 2)

    def test_parallel_probe_winner_cancels_live_and_queued_originals(self):
        solver = TimingProbeSolver([
            SolveResult(SolverStatus.UNSAT, None),
            SolveResult(SolverStatus.UNKNOWN, None),
            SolveResult(SolverStatus.SAT, "probe model"),
        ])
        runner = ParallelAlgRunner(2, timing_probes=True)
        for index in range(3):
            runner.set_scenario(f"S{index}")
            runner.run(solver, object(), timing_probe=object())
        self.assertEqual(len(solver.originals), 1)
        worker = solver.originals[0][2]
        with mock.patch("stlmc.execution.runner.terminate_workers", return_value=[worker]) as terminate:
            self.assertEqual(runner.check_sat(), (True, "probe model"))
            terminate.assert_called_once()
        self.assertFalse(runner.procs)
        self.assertEqual(runner.wait_and_check_sat(), (False, None))
        self.assertEqual(len(solver.originals), 1)
        self.assertEqual(runner.winning_scenario, "S2")
        self.assertEqual((runner.submitted_scenarios, runner.completed_scenarios), (2, 1))


if __name__ == "__main__":
    unittest.main()
