"""Compile the companion studies under lake env. No packages are downloaded here."""
import argparse
import ctypes
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from threading import Event
import time
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
# Four leaves have the same names as modules already in the parent lab.
# Rule imports the lab's Decision. The unrelated cost example is a leaf.
LEAVES = {"Decision", "Calibration", "Resolution", "Certificate"}
RELEASE = "5656374f8e1eb645468a30528f441bbe2bcbb7ac4011603af8f04b2d7b6aff30"

LEAN = ["lean"]
# Exit code when Lean rejected a study and nothing else went wrong.
REJECTED = 3
STOP = Event()  # set when the check is abandoned; ends every running process


class Rejected(RuntimeError):
    """Lean ran and reported an error in the source."""


class Stopped(Exception):
    """The check was abandoned before this process finished."""


class NotEnded(Exception):
    """A process may have survived the attempt to end it."""


def module(p):
    if p.parent.name in ("Carse", "Frontier"):
        return p.parent.name + "." + p.stem
    return "Study" + p.stem if p.stem in LEAVES else p.stem


def sources(root):
    # Pin the paths and bytes, then compile that same in-memory snapshot.
    digest = sha256()
    files = {}
    for p in sorted(root.rglob("*.lean"), key=lambda f: f.relative_to(root).as_posix()):
        name, data = module(p), p.read_bytes()
        if name in files:
            raise ValueError("Duplicate study module " + name)
        digest.update(p.relative_to(root).as_posix().encode("utf-8") + b"\0")
        digest.update(sha256(data).digest())
        files[name] = data
    if len(files) != 268 or digest.hexdigest() != RELEASE:
        sys.exit("Study sources differ from this release")
    return files


# `lean` may be a launcher whose child does the work, so a process is always ended
# together with everything it started, even if it has already exited itself.
# Windows needs a job object for that. Elsewhere a process group does it.
if os.name == "nt":
    KERNEL = ctypes.WinDLL("kernel32")
    KERNEL.CreateJobObjectW.restype = ctypes.c_void_p


def open_job(p):
    if os.name != "nt":
        return None
    job = ctypes.c_void_p(KERNEL.CreateJobObjectW(None, None))
    if not KERNEL.AssignProcessToJobObject(job, ctypes.c_void_p(int(p._handle))):
        p.kill()
        KERNEL.CloseHandle(job)
        raise NotEnded(f"No control over process {p.pid}; its children may still be running")
    return job


def signal_tree(p, job):
    if os.name == "nt":
        ended = KERNEL.TerminateJobObject(job, 1)
        KERNEL.CloseHandle(job)
        return bool(ended)
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass  # nothing is left in the group
    except OSError:
        return False
    return True


def end_tree(p, job):
    ended = signal_tree(p, job)
    try:
        p.wait(10)
    except subprocess.TimeoutExpired:
        ended = False
    if not ended:
        raise NotEnded(f"Process {p.pid} or a child may still be running")


def execute(cmd, env, source, timeout):
    if STOP.is_set():
        raise Stopped
    # Files, not pipes: a surviving grandchild cannot then block the read.
    with TemporaryFile() as stdin, TemporaryFile() as log:
        stdin.write(source or b"")
        stdin.seek(0)
        # The new session makes the process group. Windows ignores that argument.
        p = subprocess.Popen(cmd, stdin=stdin, stdout=log, stderr=subprocess.STDOUT,
                             env=env, start_new_session=True)
        job = open_job(p)
        try:
            deadline = time.monotonic() + timeout
            while True:
                try:
                    code = p.wait(0.2)
                    break
                except subprocess.TimeoutExpired:
                    if STOP.is_set():
                        raise Stopped from None
                    if time.monotonic() > deadline:
                        raise RuntimeError(f"Timed out after {timeout:g} s") from None
        finally:
            end_tree(p, job)
        log.seek(0)
        return code, log.read().decode("utf-8", "replace")


def run(args, env, timeout, rejection=None, source=None):
    code, log = execute(LEAN + args, env, source, timeout)
    if rejection:
        if not code or rejection not in log:
            raise RuntimeError("expected " + rejection + "\n" + log[-1500:])
    elif code == 1:
        raise Rejected(log[-2500:])
    elif code:
        raise RuntimeError(f"Lean exited with code {code}\n" + log[-2500:])
    return log


def audit(mods, env, timeout, rejection=None):
    imports = "".join("import " + m + "\n" for m in mods)
    names = ", ".join("`" + m for m in mods)
    source = (imports + "import Lean.Elab.Command\nimport LabAudit\n" + """
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  let mods : Array Name := #[MODULE_NAMES]
  let mut roots : Array Name := #[]
  let mut count := 0
  for m in mods do
    unless env.header.moduleNames.contains m do throwError "Missing {m}"
  for m in env.header.moduleNames, data in env.header.moduleData do
    if mods.contains m then
      for ci in data.constants do
        if ci.isAxiom || ci.isUnsafe then throwError "Untrusted declaration {ci.name}"
        if ci matches .thmInfo _ then count := count + 1
        roots := roots.push ci.name
  let allowed := [AXIOM_LIST]
  let state := LabAudit.collect env roots
  for a in state.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  if count == 0 then throwError "No theorems"
  logInfo m!"Audit passed for {mods.size} modules and {count} theorem declarations"
""".replace("MODULE_NAMES", names).replace("AXIOM_LIST", ", ".join(
        "``" + s for s in ["propext", "Classical.choice", "Quot.sound"])))
    log = run(["-j1", "--stdin"], env, timeout, rejection, source.encode("ascii"))
    if not rejection:
        if f"Audit passed for {len(mods)} modules" not in log:
            raise ValueError("missing audit output")
        print(log.strip(), flush=True)


def environment(out):
    return dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])


def compile_one(out, name, data, env, timeout):
    path = out.joinpath(*name.split("."))
    path.parent.mkdir(parents=True, exist_ok=True)
    source = path.with_suffix(".lean")
    source.write_bytes(data)
    run(["-j1", "-DwarningAsError=true", "-R", str(out),
         "-o", str(path.with_suffix(".olean")), str(source)], env, timeout)


def check_controls(timeout):
    # Neither the bad axiom nor its consumer belongs in the retained library.
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        env = environment(tmp)
        compile_one(tmp, "RejectedAxiom", b"axiom forgedAnswer : False\n", env, timeout)
        audit(["RejectedAxiom"], env, timeout, "Untrusted declaration forgedAnswer")
        compile_one(tmp, "RejectedStudy", b"import RejectedAxiom\n"
                    b"theorem forgedResult : False := forgedAnswer\n", env, timeout)
        audit(["RejectedStudy"], env, timeout, "Unexpected axiom forgedAnswer")
    print("Rejected both direct and imported planted axioms.", flush=True)


def run_all(deps, jobs, work, end=math.inf):
    """Call work(name) once the imports of name have passed, `jobs` at a time.

    Return {name: (status, detail)}, printed in a fixed order in which imports
    come first. PASS: work returned. FAIL: Lean rejected the module. BLOCKED: an
    import did not pass, so it was not tried. ERROR: anything else, such as a
    timeout or a missing program. No status stops unrelated modules. UNREACHED:
    the clock passed `end` before the module finished.
    """
    graph = {name: sorted(deps[name]) for name in sorted(deps)}
    order = list(TopologicalSorter(graph).static_order())
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    results, running, printed = {}, {}, 0
    pool = ThreadPoolExecutor(jobs)
    try:
        while sorter.is_active():
            if time.monotonic() > end:
                STOP.set()
            for name in sorter.get_ready():
                if STOP.is_set():
                    results[name] = "UNREACHED", ""
                    sorter.done(name)
                    continue
                bad = sorted(d for d in deps[name] if results[d][0] != "PASS")
                if bad:
                    results[name] = "BLOCKED", "Import did not pass: " + ", ".join(bad)
                    sorter.done(name)
                else:
                    running[pool.submit(work, name)] = name
            # A finite wait lets Windows deliver an interrupt.
            for future in wait(running, 0.5, FIRST_COMPLETED).done:
                name = running.pop(future)
                try:
                    future.result()
                    results[name] = "PASS", ""
                except Rejected as e:
                    results[name] = "FAIL", str(e)
                except Stopped:
                    results[name] = "UNREACHED", ""
                except Exception as e:
                    results[name] = "ERROR", f"{type(e).__name__}: {e}"
                sorter.done(name)
            while printed < len(order) and order[printed] in results:
                name = order[printed]
                status, detail = results[name]
                printed += 1
                print(printed, status, name, flush=True)
                if detail:
                    print(detail.rstrip(), flush=True)
    except BaseException:
        STOP.set()
        pool.shutdown(cancel_futures=True)
        for future, name in running.items():
            if not future.cancelled() and isinstance(future.exception(), NotEnded):
                print("ERROR", name + "\n" + str(future.exception()), flush=True)
        raise
    finally:
        pool.shutdown(cancel_futures=True)
    return results


def build(out, files, jobs, timeout, total):
    """Return the exit code. Any other trouble is raised."""
    end = time.monotonic() + total
    check_controls(timeout)
    env = environment(out)
    deps = {name: set(re.findall(r"^import (\S+)", data.decode("ascii"), re.M)) & files.keys()
            for name, data in files.items()}
    results = run_all(deps, jobs,
                      lambda name: compile_one(out, name, files[name], env, timeout), end)
    counts = {status: sorted(n for n in results if results[n][0] == status)
              for status in ("FAIL", "ERROR", "BLOCKED", "UNREACHED")}
    for status, names in counts.items():
        if names:
            print(status, len(names), "of", len(files), "modules:", ", ".join(names))
    if counts["ERROR"] or counts["UNREACHED"]:
        return 1
    if counts["FAIL"]:
        return REJECTED
    # Decline repeats Carse results. The affine and certificate
    # examples also use the same top-level names for different tables.
    separate = {"Decline", "StudyCertificate"}
    for group in (sorted(set(files) - separate), ["Decline"], ["StudyCertificate"]):
        audit(group, env, min(timeout, max(1, end - time.monotonic())))
    print("All companion modules passed.")
    return 0


def positive(text):
    n = int(text)
    if n < 1:
        raise ValueError
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", metavar="NEW_DIRECTORY", type=Path)
    parser.add_argument("--jobs", type=positive, default=min(4, os.cpu_count() or 1),
                        help="Lean processes at once (default: CPU count, at most 4)")
    parser.add_argument("--timeout", type=positive, default=1800, metavar="SECONDS",
                        help="limit for each Lean process (default: 1800)")
    parser.add_argument("--total", type=positive, default=math.inf, metavar="SECONDS",
                        help="limit for the whole check (default: none)")
    args = parser.parse_args()
    for name in ("SIGTERM", "SIGBREAK"):
        if hasattr(signal, name):
            signal.signal(getattr(signal, name), signal.default_int_handler)
    files = sources(HERE)
    print("Checking", len(files), "modules with", args.jobs, "jobs", flush=True)
    if args.output is None:
        # A surviving process could hold a file. Its own error matters more.
        with TemporaryDirectory(ignore_cleanup_errors=True) as folder:
            return build(Path(folder), files, args.jobs, args.timeout, args.total)
    folder = args.output.resolve()
    if folder.is_relative_to(HERE.parent):
        sys.exit("Choose an output directory outside the lab repository")
    folder.mkdir(exist_ok=False)
    return build(folder, files, args.jobs, args.timeout, args.total)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit("Interrupted")
