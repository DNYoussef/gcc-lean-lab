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
    dependencies=(("Integrated builds/objects","Tradeoffs","59c2eeaa73a4259e376473b1bda63ad5e89a4768e837623cce02884e5f16ae8d"),
                  ("When a price misses a winner","Missed","d31bf5f01ff0a7d0520596f7f75a3a097144a310aa61ffff2422cb0e7c9899c2"),
                  ("Caps and prices","CapsPrices","dbed7389f5425f4281ef0d2d84f7bd772b135d9bd5ce0c49749caca91054107c"))
    raw=(HERE/"PriceBridge.lean").read_bytes()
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
        for folder,module,digest in dependencies:
            data=(HERE.parent/folder/(module+".lean")).read_bytes()
            check(hashlib.sha256(data).hexdigest()==digest,"wrong source "+module)
            (work/(module+".lean")).write_bytes(data)
            built=run(["-o",module+".olean",module+".lean"])
            if built.returncode:raise RuntimeError(built.stdout)
            print("BUILT",module,flush=True)
        (work/"PriceBridge.lean").write_bytes(raw)
        valid=run(["-o","PriceBridge.olean","PriceBridge.lean"])
        if valid.returncode:raise RuntimeError(valid.stdout)
        names=re.findall(r"^#print axioms (PriceBridge\.\w+)",plain,re.M)
        check(len(names)==9,"missing exported claim")
        for declaration in names:
            pattern=r"'"+re.escape(declaration)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
            m=re.search(pattern,valid.stdout)
            check(m and set(filter(None,(m[1] or "").split(", ")))<=ALLOWED,declaration)
        print("PROVED",*names,"SHA256",hashlib.sha256(raw).hexdigest(),flush=True)
        negative = (("WrongZero", "PriceBridge.zeroClaim", "PriceBridge.zeroRefuted"),
                    ("WrongTie", "PriceBridge.tieClaim", "PriceBridge.tieRefuted"))
        for module, claim, refutation in negative:
            source = f"import PriceBridge\nexample : {claim} := by\n  rw [iff_false_intro {refutation}]\n  norm_num\n"
            (work/(module+".lean")).write_text(source,encoding="ascii")
            bad=run([module+".lean"])
            check(bad.returncode!=0 and "unsolved goals" in bad.stdout.lower() and "False" in bad.stdout,
                  module+" failed for an unexpected reason: "+bad.stdout)
            print("REJECTED",module,flush=True)
    print("PRICE_BRIDGE_OK")

if __name__=="__main__":main()
