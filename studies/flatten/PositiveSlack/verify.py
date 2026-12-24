"""Rebuild in a clean directory using the pinned local Lean and mathlib."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
MATHLIB="8f9d9cff6bd728b17a24e163c9402775d9e6a365"
LEAN="7e01a1bf5c70fc6167d49c345d3bf80596e9a79b"
ALLOWED={"propext","Classical.choice","Quot.sound"}


def check(ok,why):
    if not ok:raise ValueError(why)


def slot():
    if os.name!="nt":return
    script=("@(Get-Process lean -ErrorAction SilentlyContinue | "
            "Where-Object WorkingSet64 -gt 33554432).Count; "
            "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory")
    while True:
        count,free=map(int,subprocess.check_output(
            ["powershell.exe","-NoProfile","-Command",script],text=True).split())
        if count==0 or (count==1 and free>3*1024**2):return
        time.sleep(3)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index",type=Path)
    parser.add_argument("--lean",type=Path,default=Path.home()/".elan/toolchains/leanprover--lean4---v4.28.0/bin"/
                        ("lean.exe" if os.name=="nt" else "lean"))
    parser.add_argument("--balanced",type=Path,default=HERE.parent/"Balanced")
    opts=parser.parse_args()
    index=opts.index.resolve(strict=True)
    packs={p["name"]:(index.parent/p["dir"]).resolve(strict=True)
           for p in json.loads(index.read_bytes())["packages"]}
    ml=packs["mathlib"]
    head=subprocess.check_output(["git","--no-optional-locks","--no-replace-objects",
                                  "-C",str(ml),"rev-parse","HEAD"],text=True).strip()
    check(head==MATHLIB,"mathlib revision")
    version=subprocess.check_output([str(opts.lean),"--version"],text=True).strip()
    check("version 4.28.0," in version and LEAN in version,"Lean version")
    print(version,"mathlib",head,flush=True)
    balanced=(opts.balanced/"Balanced.lean").read_bytes()
    check(hashlib.sha256(balanced).hexdigest()=="9f3432f47e2187241e50d30431ef89710dc4afac23c673b81da4dd28e764e053","changed Balanced.lean")
    raw=(HERE/"PositiveSlack.lean").read_bytes()
    plain=raw.decode("ascii")
    check(not re.search(r"\b(sorry|admit|axiom)\b",plain),"unchecked declaration")
    libs=[str(root/".lake/build/lib/lean") for root in packs.values()
          if (root/".lake/build/lib/lean").is_dir()]
    cmd=[str(opts.lean),"-j1","-DwarningAsError=true"]
    with tempfile.TemporaryDirectory(dir=HERE) as name:
        work=Path(name)
        env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join([name,*libs]))
        def run(args):
            slot()
            return subprocess.run(cmd+args,cwd=work,env=env,stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT,encoding="utf8")
        (work/"Balanced.lean").write_bytes(balanced)
        built=run(["-o","Balanced.olean","Balanced.lean"])
        if built.returncode:raise RuntimeError(built.stdout)
        print("BALANCED_DEPENDENCY_OK",flush=True)
        (work/"PositiveSlack.lean").write_bytes(raw)
        valid=run(["-o","PositiveSlack.olean","PositiveSlack.lean"])
        if valid.returncode:raise RuntimeError(valid.stdout)
        names=re.findall(r"^#print axioms (PositiveSlack\.\w+)",plain,re.M)
        check(len(names)==5,"missing exported claim")
        for declaration in names:
            pattern=r"'"+re.escape(declaration)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
            m=re.search(pattern,valid.stdout)
            check(m and set(filter(None,(m[1] or "").split(", ")))<=ALLOWED,declaration)
        print("PROVED",*names,"SHA256",hashlib.sha256(raw).hexdigest(),flush=True)
        # Reverse the actual strict counterexample as if positive state alone sufficed.
        wrong="""import PositiveSlack
open BalancedRectangle
example : (2*1*2 / (flux 1 2 2)^2 : Real)*(2-1)*(3-2) <= inc (logFlux 1) 1 2 2 3 :=
  PositiveSlack.negative_field_counterexample
"""
        (work/"Wrong.lean").write_text(wrong,encoding="ascii")
        bad=run(["Wrong.lean"])
        check(bad.returncode!=0 and "type mismatch" in bad.stdout.lower(),
              "wrong negative-field control not cleanly rejected: "+bad.stdout)
        print("REJECTED_NEGATIVE_FIELD_MARGIN")
    print("POSITIVE_SLACK_OK")


if __name__=="__main__":main()
