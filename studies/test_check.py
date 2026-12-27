"""Test the study checker with a stub in place of Lean.

Run `python -B studies/test_check.py` from the repository root.
"""
import _thread
import contextlib
import io
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Barrier, Event, Lock
import time

import check

HERE = Path(__file__).resolve()
# Six roots, enough for three jobs to meet twice, and a chain above them.
ROOTS = ["Root" + str(i) for i in range(6)]
FILES = {name: b"" for name in ROOTS}
FILES["Decline"] = b"import Root0\nimport Root5\n"
FILES["StudyCertificate"] = b"import Decline\n"


def stub(log, args):
    """Stand in for Lean. Comments in the source say what to do."""
    log = Path(log)
    if args[-1] == "--stdin":
        text = sys.stdin.read()
        for name, message in (("RejectedStudy", "Unexpected axiom forgedAnswer"),
                              ("RejectedAxiom", "Untrusted declaration forgedAnswer")):
            if "import " + name in text:
                sys.exit(message)
        count = len(re.findall("^import ", text, re.M)) - 2
        print(f"Audit passed for {count} modules")
        return
    path = Path(args[-1])
    text = path.read_text()
    if "hang" in text or "leave" in text:
        # The work is in a grandchild, as when `lean` is a launcher.
        # It stops after a minute even if the checker fails to end it.
        beat = ("import sys, time\nfor _ in range(1200):\n"
                "    open(sys.argv[1], 'a').write('x'); time.sleep(0.05)\n")
        worker = subprocess.Popen([sys.executable, "-c", beat, str(log / "heartbeat")])
        while "leave" in text and not (log / "heartbeat").exists():
            time.sleep(0.02)
        if "hang" in text:
            worker.wait()
    want = int(re.search(r"meet (\d+)|$", text)[1] or 0)
    (log / (path.stem + ".start")).write_text(str(time.time_ns()))
    limit = time.monotonic() + 30
    while len(list(log.glob("Root*.start"))) < want and time.monotonic() < limit:
        time.sleep(0.02)
    if path.stem in ROOTS:
        time.sleep(0.5)  # long enough for extra processes to overlap
    if "reject" in text:
        sys.exit("planted error in " + path.stem)
    (log / (path.stem + ".end")).write_text(str(time.time_ns()))


def child(log, extra):
    """Run the checker's own command line over FILES, with the stub as Lean."""
    files = {name: data + extra.get(name, extra.get("*", "")).encode()
             for name, data in FILES.items()}
    check.sources = lambda root: files
    check.LEAN = [sys.executable, str(HERE), "stub", log]
    sys.exit(check.main())


def start(log, extra, *args, **options):
    code = (f"import sys; sys.path.insert(0, {str(HERE.parent)!r}); import test_check;"
            f"sys.argv = ['check.py'] + sys.argv[1:]; test_check.child({str(log)!r}, {extra!r})")
    env = dict(os.environ, LEAN_PATH="", PYTHONDONTWRITEBYTECODE="1", **options.pop("env", {}))
    return subprocess.Popen([sys.executable, "-c", code, *args], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **options)


def command(extra, *args, **options):
    """Return exit code, output and the peak number of stubs running at once."""
    with TemporaryDirectory() as log:
        p = start(log, extra, *args, **options)
        out = p.communicate(timeout=120)[0]
        times = [(int(f.read_text()), 1 if f.suffix == ".start" else -1)
                 for f in Path(log).glob("*.[se]*") if f.suffix in (".start", ".end")]
        peak = now = 0
        for _, step in sorted(times):
            now += step
            peak = max(peak, now)
        still = growing(Path(log, "heartbeat"))
        return p.returncode, out, peak, still


def growing(beat):
    """Is the grandchild still running? None if it never started."""
    if not beat.exists():
        return None
    size = beat.stat().st_size
    time.sleep(0.5)
    return beat.stat().st_size != size


def quiet(deps, jobs, work):
    with contextlib.redirect_stdout(io.StringIO()) as out:
        return check.run_all(deps, jobs, work), out.getvalue()


def test_imports_finish_first():
    deps = {"a": set(), "b": set(), "c": {"a", "b"}, "d": {"c"}, "e": {"a"}}
    finished = set()

    def work(name):
        missing = deps[name] - finished
        assert not missing, f"{name} started before {missing} finished"
        time.sleep(0.1)
        finished.add(name)

    results, _ = quiet(deps, 4, work)
    assert {status for status, _ in results.values()} == {"PASS"}, results


def test_peak_equals_jobs():
    lock, meet, active, peak = Lock(), Barrier(3), [0], [0]

    def work(name):
        with lock:
            active[0] += 1
            peak[0] = max(peak[0], active[0])
        meet.wait(30)
        time.sleep(0.1)
        with lock:
            active[0] -= 1

    results, _ = quiet({str(i): set() for i in range(12)}, 3, work)
    assert {status for status, _ in results.values()} == {"PASS"}, results
    assert peak[0] == 3, peak


def test_report_order_ignores_finish_order():
    last = Event()

    def work(name):
        if name == "a":
            assert last.wait(30)
        if name == "c":
            last.set()
        if name != "b":
            raise check.Rejected("reason for " + name)

    _, out = quiet({"c": set(), "b": set(), "a": set(), "top": {"c"}}, 3, work)
    assert out == ("1 FAIL a\nreason for a\n2 PASS b\n3 FAIL c\nreason for c\n"
                   "4 BLOCKED top\nImport did not pass: c\n"), out


def test_worker_errors_are_reported():
    def work(name):
        if name == "missing":
            check.LEAN, saved = ["no-such-lean"], check.LEAN
            try:
                check.run([], None, 5)
            finally:
                check.LEAN = saved
        if name == "broken":
            raise KeyError("oops")

    results, _ = quiet({"missing": set(), "broken": set(), "fine": set()}, 1, work)
    assert results["missing"][0] == results["broken"][0] == "ERROR", results
    assert "FileNotFoundError" in results["missing"][1], results
    assert results["fine"][0] == "PASS", results


def test_command_line_jobs():
    meet = {name: "-- meet 3\n" for name in ROOTS}
    code, wide, peak, _ = command(meet, "--jobs", "3", env={"PYTHONHASHSEED": "1"})
    assert (code, peak) == (0, 3), (code, peak, wide)
    code, narrow, peak, _ = command({}, "--jobs", "1", env={"PYTHONHASHSEED": "2"})
    assert (code, peak) == (0, 1), (code, peak, narrow)
    assert wide.split("\n")[1:] == narrow.split("\n")[1:], wide + narrow
    assert "All companion modules passed." in wide, wide
    code, out, _, _ = command({}, "--jobs", "0")
    assert code == 2, out


def test_command_line_rejection():
    code, out, _, _ = command({"Root5": "-- reject\n"}, "--jobs", "2")
    assert code == check.REJECTED, out
    assert "FAIL Root5\nplanted error in Root5\n" in out, out
    assert "BLOCKED 2 of 8 modules: Decline, StudyCertificate" in out, out
    assert "All companion modules passed." not in out, out


def test_command_line_timeout():
    code, out, _, still = command({"Root5": "-- hang\n"}, "--jobs", "2", "--timeout", "5")
    assert code == 1, out
    assert "ERROR Root5\nRuntimeError: Timed out after 5 s" in out, out
    assert still is False, f"a process survived its timeout, or none started: {still}"


def test_launcher_that_exits_first():
    code, out, _, still = command({"Root5": "-- leave\n"}, "--jobs", "2")
    assert code == 0, out
    assert still is False, f"a process outlived its launcher, or none started: {still}"


def test_total_limit():
    code, out, _, still = command({"Root1": "-- hang\n"}, "--jobs", "1", "--total", "10")
    assert code == 1, out
    assert "Traceback" not in out, out
    # Root1 was cut short and Root2 never started.
    assert "UNREACHED Root1\n" in out and "UNREACHED Root2\n" in out, out
    assert re.search(r"UNREACHED \d of 8 modules: .*Root1, Root2, ", out), out
    assert still is False, f"a process survived the limit, or none started: {still}"


def test_failed_cleanup_is_bounded_and_reported():
    class Stuck:
        pid = 0

        def wait(self, timeout=None):
            assert timeout is not None and timeout <= 60, "unbounded wait"
            raise subprocess.TimeoutExpired("lean", timeout)

    for signaled in (True, False):
        check.signal_tree, saved = lambda p, job: signaled, check.signal_tree
        try:
            check.end_tree(Stuck(), None)
        except check.NotEnded as e:
            assert "may still be running" in str(e), e
        else:
            raise AssertionError("a failed cleanup was not reported")
        finally:
            check.signal_tree = saved

    class Ended(Stuck):
        def wait(self, timeout=None):
            return 0

    check.signal_tree, saved = lambda p, job: False, check.signal_tree
    try:
        check.end_tree(Ended(), None)
    except check.NotEnded:
        pass
    else:
        raise AssertionError("a refused signal was not reported")
    finally:
        check.signal_tree = saved


def test_failed_cleanup_is_reported_after_an_interrupt():
    def work(name):
        time.sleep(0.3)  # let the main thread start waiting
        _thread.interrupt_main()
        assert check.STOP.wait(30)
        raise check.NotEnded("stuck process")

    with contextlib.redirect_stdout(io.StringIO()) as out:
        try:
            check.run_all({"a": set()}, 1, work)
        except KeyboardInterrupt:
            pass
        else:
            raise AssertionError("the interrupt was lost")
        finally:
            check.STOP.clear()
    assert "ERROR a\nstuck process" in out.getvalue(), out.getvalue()


def test_interrupt():
    windows = os.name == "nt"
    flags = {"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP} if windows else {}
    with TemporaryDirectory() as log:
        p = start(log, {"*": "-- hang\n"}, "--jobs", "2", **flags)
        limit = time.monotonic() + 60
        while (not Path(log, "heartbeat").exists() and p.poll() is None
               and time.monotonic() < limit):
            time.sleep(0.05)
        if not Path(log, "heartbeat").exists():
            p.kill()
            raise AssertionError("no child was running to interrupt")
        p.send_signal(signal.CTRL_BREAK_EVENT if windows else signal.SIGTERM)
        try:
            out = p.communicate(timeout=30)[0]
        except subprocess.TimeoutExpired:
            p.kill()
            raise AssertionError("the checker hung after an interrupt")
        assert p.returncode not in (0, check.REJECTED), (p.returncode, out)
        assert "KeyboardInterrupt" in out, "the checker did not handle the interrupt: " + out
        assert growing(Path(log, "heartbeat")) is False, "a process survived the interrupt"


def report_timing():
    # For information only. Machine load decides this, so nothing depends on it.
    times = []
    for jobs in (1, 4):
        begin = time.perf_counter()
        quiet({str(i): set() for i in range(24)}, jobs, lambda name: time.sleep(0.1))
        times.append(time.perf_counter() - begin)
    print(f"24 waits of 0.1 s: 1 job {times[0]:.2f} s, 4 jobs {times[1]:.2f} s")


if __name__ == "__main__":
    if sys.argv[1:2] == ["stub"]:
        stub(sys.argv[2], sys.argv[3:])
    else:
        failed = 0
        for name, test in list(globals().items()):
            if name.startswith("test_"):
                try:
                    test()
                    print("ok:", name, flush=True)
                except Exception as e:
                    failed = 1
                    print("TEST FAILED:", name, repr(e), flush=True)
        report_timing()
        sys.exit(failed)
