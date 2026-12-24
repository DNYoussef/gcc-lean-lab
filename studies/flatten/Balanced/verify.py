"""Local-only Lean 4.28.0 verification. One compiler process with one job at a time."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
REV="7e01a1bf5c70fc6167d49c345d3bf80596e9a79b"
PINS={
    "mathlib":"8f9d9cff6bd728b17a24e163c9402775d9e6a365",
    "plausible":"55c8532eb21ec9f6d565d51d96b8ca50bd1fbef3",
    "LeanSearchClient":"c5d5b8fe6e5158def25cd28eb94e4141ad97c843",
    "importGraph":"85b59af46828c029a9168f2f9c35119bd0721e6e",
    "proofwidgets":"be3b2e63b1bbf496c478cef98b86972a37c1417d",
    "aesop":"f642a64c76df8ba9cb53dba3b919425a0c2aeaf1",
    "Qq":"b8f98e9087e02c8553945a2c5abf07cec8e798c3",
    "batteries":"495c008c3e3f4fb4256ff5582ddb3abf3198026f",
    "Cli":"4f10f47646cb7d5748d6f423f4a07f98f7bbcc9e"}


def check_version(reported):
    if "version 4.28.0," not in reported or REV not in reported:
        raise ValueError("incorrect Lean version")


def main(manifest,compiler):
    rev=subprocess.check_output([str(compiler),"--version"],text=True).strip()
    check_version(rev)
    try:check_version(rev.replace("4.28.0","4.28.1"))
    except ValueError:pass
    else:raise ValueError("incorrect compiler version accepted")
    print(rev,flush=True)
    roots={r["name"]:Path(r["dir"]) for r in json.loads(manifest.read_bytes())["packages"]}
    assert set(roots)==set(PINS)
    for name,pkg in roots.items():
        head=(pkg/".git/HEAD").read_text().strip()
        if head.startswith("ref: "):
            ref=head[5:];path=pkg/".git"/ref
            if path.is_file():head=path.read_text().strip()
            else:head=next(x.split()[0] for x in (pkg/".git/packed-refs").read_text().splitlines() if x.endswith(" "+ref))
        if head!=PINS[name]:raise ValueError("incorrect checkout: "+name)
    print("PINNED_MATHLIB",PINS["mathlib"],"with all eight package revision checks",flush=True)
    args=[str(compiler),"-j1","-DwarningAsError=true"]
    src=(HERE/"Balanced.lean").read_bytes();src.decode("ascii")
    print("Balanced.lean SHA256",hashlib.sha256(src).hexdigest(),flush=True)
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        folder=Path(tmp)
        env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join([tmp,*[str(p/".lake/build/lib/lean") for p in roots.values()]]))
        def run(file,raw,produce=False):
            (folder/file).write_bytes(raw)
            opts=["-o",file.removesuffix(".lean")+".olean"] if produce else []
            return subprocess.run([*args,*opts,file],cwd=tmp,env=env,capture_output=True,encoding="utf8")
        r=run("Balanced.lean",src,True);print(r.stdout,r.stderr,flush=True);r.check_returncode()
        for theorem in ("minimax","lowerBound","cornerValues","minimaxValue","fluxMinimax",
                        "oneFifthImpossible","negativeStateExample"):
            entry=next((line for line in r.stdout.splitlines() if ("'BalancedRectangle."+theorem+"' depends on axioms:") in line),None)
            if entry is None or "sorryAx" in entry:raise ValueError("unexpected axiom report for "+theorem)
        bad=run("Wrong.lean",(HERE/"Wrong.lean.control").read_bytes())
        if (bad.returncode!=1 or "type mismatch" not in bad.stdout.lower()
                or bad.stdout.count("error")!=1):
            raise ValueError("wrong one-fifth application did not fail as expected: "+bad.stdout)
        print("FALSE_FIFTH_REJECTED and WRONG_COMPILER_VERSION_REJECTED")
        print("BALANCED_RECTANGLE_VERIFIED")


if __name__=="__main__":
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument("--manifest",type=Path,required=True)
    p.add_argument("--lean",type=Path,default=Path.home()/".elan/toolchains/leanprover--lean4---v4.28.0/bin/lean.exe")
    a=p.parse_args();main(a.manifest.resolve(),a.lean.resolve())
