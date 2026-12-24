"""Compile Cut and ClockBlock in a clean directory and reject two altered claims."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
siblings = [here.parent, here.parents[1]/"GlobalMOO inverse search"]
cut = (Path(sys.argv[1]) if len(sys.argv)>1 else
       next((p/"Proof of a cut"/"Cut.lean" for p in siblings
             if (p/"Proof of a cut"/"Cut.lean").is_file()), None))
if not cut:
    raise FileNotFoundError("Supply the path to Cut.lean as the first argument")
src = (here/"ClockBlock.lean").read_text("ascii")
with TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN="leanprover/lean4:v4.28.0")
    env.pop("LEAN_SRC_PATH",None)
    def run(*args):
        return subprocess.run(["lean",*args],cwd=tmp,env=env,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,encoding="utf8",timeout=120)
    version = run("--version")
    if version.returncode or "version 4.28.0," not in version.stdout:
        raise RuntimeError(version.stdout)
    print(version.stdout.strip())
    def build(name, code, reject=False):
        file = name+".lean"
        (Path(tmp)/file).write_bytes(code.encode("ascii"))
        r = run("-j1","-DwarningAsError=true","-DautoImplicit=false","-o",name+".olean",file)
        if reject:
            if r.returncode != 1 or "omega could not prove" not in r.stdout:
                raise ValueError(ascii(r.stdout))
            print("REJECTED",name)
            return
        if r.returncode or "sorry" in r.stdout:
            raise ValueError(ascii(r.stdout))
        return r.stdout

    build("Cut",cut.read_text("ascii"))
    result = build("ClockBlock",src)
    for name in ["compareKey","frontiers","cheapest"]:
        lines = [x for x in result.splitlines() if x.startswith("'ClockBlock."+name+"' ")]
        if len(lines)!=1:
            raise ValueError(name)
        if not lines[0].endswith("does not depend on any axioms"):
            m = re.search(r"depends on axioms: \[([^]]+)\]$",lines[0])
            if not m or set(m[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                raise ValueError(lines)
        print(lines[0])
    for name,old,new in [("WeakFirst","22000000 * unit","1000000 * unit"),
                         ("CheapRival","6 + 18*k.2","6 + 1*k.2")]:
        if src.count(old)!=1:
            raise ValueError("changed control anchor")
        build(name,src.replace(old,new),True)
print("CLOCK_BLOCK_OK 3 reports 2 controls")
