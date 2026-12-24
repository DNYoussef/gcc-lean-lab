"""One local Lean job at a time. The sibling file supplies the pinned package revisions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
PIN_HASH = "0ef7d6148e753ff82711492d26900500a37eda726cc3f598a1379da424e6179f"


def revision(pkg):
    meta = pkg/".git"
    head = (meta/"HEAD").read_text().strip()
    if not head.startswith("ref: "):
        return head
    ref = head[5:]
    if (meta/ref).is_file():
        return (meta/ref).read_text().strip()
    return next(line.split()[0] for line in (meta/"packed-refs").read_text().splitlines()
                if line.endswith(" "+ref))


def main(compiler, manifest, balanced):
    checker = balanced/"verify.py"
    if hashlib.sha256(checker.read_bytes()).hexdigest() != PIN_HASH:
        raise ValueError("dependency pin file changed")
    pins = runpy.run_path(str(checker))
    version = subprocess.check_output([str(compiler),"--version"], text=True).strip()
    pins["check_version"](version)
    packages = {p["name"]: (manifest.parent/p["dir"]).resolve(strict=True) for p in json.loads(manifest.read_bytes())["packages"]}
    if {name:revision(pkg) for name,pkg in packages.items()} != pins["PINS"]:
        raise ValueError("dependency revision mismatch")
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(
            [tmp,*[str(pkg/".lake/build/lib/lean") for pkg in packages.values()]]))
        for name, file in [("ContinuousSteps","ContinuousSteps.lean"),("Wrong","Wrong.lean.control")]:
            source = (HERE/file).read_bytes()
            source.decode("ascii")
            print(file,hashlib.sha256(source).hexdigest(),flush=True)
            (Path(tmp)/(name+".lean")).write_bytes(source)
            r = subprocess.run([str(compiler),"-j1","-DwarningAsError=true","-o",name+".olean",
                                name+".lean"],cwd=tmp,env=env,capture_output=True,encoding="utf8")
            log = r.stdout+r.stderr
            if name == "Wrong":
                if r.returncode!=1 or log.count("error")!=1 or "type mismatch" not in log.lower():
                    raise ValueError("unexpected control response: "+log)
                print("JUMP_CONTINUITY_REJECTED")
            else:
                if r.returncode or "sorryAx" in log:
                    raise ValueError(log)
                for theorem in ["endpointContinuous","exactHit","strictPassNeighborhood","jumpDiscontinuous"]:
                    if f"'ContinuousSteps.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log:
                        raise ValueError("unexpected axiom report: "+log)
                print(log, end="")
    print(version)
    print("CONTINUOUS_STEPS_VERIFIED")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--manifest",type=Path,required=True)
    p.add_argument("--lean",type=Path,default=Path.home()/".elan/toolchains/leanprover--lean4---v4.28.0/bin"/("lean.exe" if os.name=="nt" else "lean"))
    p.add_argument("--balanced",type=Path,default=HERE.parent/"Balanced")
    args = p.parse_args()
    main(args.lean.resolve(),args.manifest.resolve(),args.balanced.resolve())
