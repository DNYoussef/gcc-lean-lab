"""Compile the companion studies under lake env. No packages are downloaded here."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
# Four leaves have the same names as modules already in the parent lab.
# Rule imports the lab's Decision. The unrelated cost example is a leaf.
LEAVES = {"Decision", "Calibration", "Resolution", "Certificate"}
RELEASE = "eefbe96c90be66946592f04549dbd21972f19d133011739b90482119f5efda49"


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
    if len(files) != 266 or digest.hexdigest() != RELEASE:
        sys.exit("Study sources differ from this release")
    return files


def run(cmd, env, rejection=None, source=None):
    r = subprocess.run(cmd, input=source, capture_output=True, env=env)
    log = (r.stdout + r.stderr).decode("utf-8", "replace")
    if rejection:
        if not r.returncode or rejection not in log:
            raise RuntimeError("expected " + rejection + "\n" + log[-1500:])
    elif r.returncode:
        raise RuntimeError(str(cmd[-1]) + "\n" + log[-2500:])
    return log


def audit(mods, env, rejection=None):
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
    log = run(["lean", "-j1", "--stdin"], env, rejection, source.encode("ascii"))
    if not rejection:
        if f"Audit passed for {len(mods)} modules" not in log:
            raise ValueError("missing audit output")
        print(log.strip(), flush=True)


def environment(out):
    return dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])


def compile_one(out, name, data, env):
    path = out.joinpath(*name.split("."))
    path.parent.mkdir(parents=True, exist_ok=True)
    source = path.with_suffix(".lean")
    source.write_bytes(data)
    run(["lean", "-j1", "-DwarningAsError=true", "-R", str(out),
         "-o", str(path.with_suffix(".olean")), str(source)], env)


def check_controls():
    # Neither the bad axiom nor its consumer belongs in the retained library.
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        env = environment(tmp)
        compile_one(tmp, "RejectedAxiom", b"axiom forgedAnswer : False\n", env)
        audit(["RejectedAxiom"], env, "Untrusted declaration forgedAnswer")
        compile_one(tmp, "RejectedStudy", b"import RejectedAxiom\n"
                    b"theorem forgedResult : False := forgedAnswer\n", env)
        audit(["RejectedStudy"], env, "Unexpected axiom forgedAnswer")
    print("Rejected both direct and imported planted axioms.", flush=True)


def build(out, files):
    check_controls()
    env = environment(out)
    deps = {name: set(re.findall(r"^import (\S+)", data.decode("ascii"), re.M)) & files.keys()
            for name, data in files.items()}
    for i, name in enumerate(TopologicalSorter(deps).static_order(), 1):
        compile_one(out, name, files[name], env)
        print(i, name, flush=True)
    # Decline repeats Carse results. The affine and certificate
    # examples also use the same top-level names for different tables.
    separate = {"Decline", "StudyCertificate"}
    for group in (sorted(set(files) - separate), ["Decline"], ["StudyCertificate"]):
        audit(group, env)


if __name__ == "__main__":
    files = sources(HERE)
    print("Checking", len(files), "modules", flush=True)
    if len(sys.argv) == 1:
        with TemporaryDirectory() as folder:
            build(Path(folder), files)
    elif len(sys.argv) == 3 and sys.argv[1] == "--output":
        folder = Path(sys.argv[2]).resolve()
        if folder.is_relative_to(HERE.parent):
            sys.exit("Choose an output directory outside the lab repository")
        folder.mkdir(exist_ok=False)
        build(folder, files)
    else:
        sys.exit("Usage: check.py [--output NEW_DIRECTORY]")
    print("All companion modules passed.")
