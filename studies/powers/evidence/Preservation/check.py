"""Replay the finite-list equivalences and require two false variants to fail."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
default = here.parent/"Proof of a cut/Cut.lean"
cut = Path(sys.argv[1]) if len(sys.argv)>1 else default
base = cut.read_bytes()
if hashlib.sha256(base).hexdigest() != "37e809cb5882034229ca976ba1dc706f3ecb92873c04d76a929ba7e80395b80d":
    raise ValueError("unexpected Cut.lean")
source = (here/"Preservation.lean").read_text("ascii")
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
            reason = "could not unify" if name=="IgnoreSize" else "mismatch"
            if r.returncode != 1 or "error" not in r.stdout or reason not in r.stdout.lower():
                raise ValueError(ascii(r.stdout))
            print("REJECTED",name)
            return
        if r.returncode or "sorry" in r.stdout:
            raise ValueError(ascii(r.stdout))
        return r.stdout

    build("Cut",base.decode("ascii"))
    result = build("Preservation",source)
    for name in ["above","exactFilter","triples","prices32"]:
        lines = [x for x in result.splitlines() if x.startswith("'Preservation."+name+"' ")]
        if len(lines)!=1:
            raise ValueError(name)
        if not lines[0].endswith("does not depend on any axioms"):
            m = re.search(r"depends on axioms: \[([^]]+)\]$",lines[0])
            if not m or set(m[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                raise ValueError(lines)
        print(lines[0])
    for name,old,new in [("KeepOne","forall x, Front (pool xs) better x -> keep x",
                           r"exists x, Front (pool xs) better x /\ keep x"),
                         ("IgnoreSize","Front (pool xs) cheaper x -> keep x",
                          "Front (pool xs) (fun y x => work y < work x) x -> keep x")]:
        if source.count(old)!=1:
            raise ValueError("changed control anchor")
        build(name,source.replace(old,new),True)
print("PRESERVATION_OK 4 reports 2 controls")
