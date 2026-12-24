"""Offline one-job build using the frozen sibling midpoint source and package pins."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SOLVER_HASH = "da583fba31c71b030c201811ce650e8e305629d56e85d630f5dd4301be5bbce7"
PINS_HASH = "0ef7d6148e753ff82711492d26900500a37eda726cc3f598a1379da424e6179f"


def checked_bytes(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"frozen source changed: {path}")
    return data


def revision(pkg):
    meta = pkg / ".git"
    head = (meta / "HEAD").read_text().strip()
    if not head.startswith("ref: "):
        return head
    ref = head[5:]
    if (meta / ref).is_file():
        return (meta / ref).read_text().strip()
    for row in (meta / "packed-refs").read_text().splitlines():
        if row.endswith(" "+ref):
            return row.split()[0]
    raise ValueError(f"Missing revision for {pkg}")


def main(compiler, manifest, proofs, balanced):
    checked_bytes(balanced / "verify.py", PINS_HASH)
    original = checked_bytes(proofs / "ContinuousSteps/ContinuousSteps.lean", SOLVER_HASH)
    pins = runpy.run_path(str(balanced / "verify.py"))
    version = subprocess.check_output([str(compiler),"--version"], text=True).strip()
    pins["check_version"](version)
    packages = {v["name"]:(manifest.parent/v["dir"]).resolve(strict=True) for v in json.loads(manifest.read_bytes())["packages"]}
    if {key:revision(p) for key,p in packages.items()} != pins["PINS"]:
        raise ValueError("incorrect mathlib or dependency revision")
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(
            [tmp,*[str(p/".lake/build/lib/lean") for p in packages.values()]]))
        for name, source in [("ContinuousSteps",original), ("InvisibleClock",(HERE/"InvisibleClock.lean").read_bytes()),
                             ("Wrong",(HERE/"Wrong.lean.control").read_bytes())]:
            source.decode("ascii")
            print(name, hashlib.sha256(source).hexdigest(), flush=True)
            (Path(tmp)/(name+".lean")).write_bytes(source)
            result = subprocess.run([str(compiler),"-j1","-DwarningAsError=true","-o",
                                     name+".olean",name+".lean"], cwd=tmp,env=env,
                                    capture_output=True,encoding="utf8")
            log = result.stdout+result.stderr
            if name == "Wrong":
                if result.returncode!=1 or log.count("error")!=1 or "type mismatch" not in log.lower():
                    raise ValueError("unexpected negative control output: "+log)
                print("FALSE_SAMPLED_DERIVATIVE_REJECTED",flush=True)
            else:
                if result.returncode or "sorryAx" in log:
                    raise ValueError(log)
                if name == "InvisibleClock":
                    for theorem in ["sameStages", "perturbDerivative", "unchangedAtNode", "inverseSample", "distinctOffGrid",
                                    "offGridExists", "continuousFamily", "cubicSlope"]:
                        prefix = f"'InvisibleClock.{theorem}'"
                        lines = [line for line in log.splitlines() if line.startswith(prefix)]
                        if len(lines) != 1:
                            raise ValueError("missing axiom output: "+theorem)
                        line = lines[0][len(prefix):].strip()
                        if line == "does not depend on any axioms":
                            continue
                        matched = re.fullmatch(r"depends on axioms: \[([^\]]+)\]",line)
                        if not matched or not set(matched[1].split(", ")).issubset(
                                {"propext","Classical.choice","Quot.sound"}):
                            raise ValueError("unexpected axiom output: "+log)
                    print(log, end="")
    print(version)
    print("INVISIBLE_CLOCK_VERIFIED")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--manifest",type=Path,required=True)
    p.add_argument("--lean",type=Path,default=Path.home()/".elan/toolchains/leanprover--lean4---v4.28.0/bin"/("lean.exe" if os.name=="nt" else "lean"))
    p.add_argument("--proofs",type=Path,default=HERE.parent)
    p.add_argument("--balanced",type=Path)
    args = p.parse_args()
    main(args.lean.resolve(),args.manifest.resolve(),args.proofs,args.balanced or args.proofs/"Balanced")
