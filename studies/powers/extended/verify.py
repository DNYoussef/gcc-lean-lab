"""Rebuild the original 33 sources and four scope checks from local files."""
from hashlib import sha256
import importlib.util
from pathlib import Path
import argparse, os, subprocess, tempfile

HERE = Path(__file__).resolve().parent
PIN = "352e8103215194c8636780bd2fd21e5cfa5f32d0d60028075cbc7a74892489b4"
EXTRA = {
    "Bindings.lean": "e48616b02bbcd8abe4c5ecb3cb6e28058fc1d80e5dab124ed05069edf30a06e8",
    "Anchors.lean": "7c03e49f912adf275c0ae45e61478dfc1113a9c69d30bd710f611514cae68ca1",
    "PriceRule.lean": "926d01778519accde6d5d1ffe9135ecc0d79991e5c3f7916ff81af2a6e760ba7",
    "OnePower.lean": "a8d088dd27682408e806a9b812b00cabab2480b44d32e412593d2fc51da74f05",
}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def linked_source():
    # The sibling verifier must exist in exactly one of Proofs or costs.
    choices = [HERE.parent / name / "verify.py" for name in ["Proofs", "costs"]]
    path, = (p for p in choices if p.is_file())
    require(sha256(path.read_bytes()).hexdigest() == PIN, "base verifier changed")
    spec = importlib.util.spec_from_file_location("base", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def scope(base):
    result = base.sources()
    require({p.name for p in HERE.glob("*.lean")} == set(EXTRA), "extension inventory")
    for name, digest in EXTRA.items():
        data = (HERE / name).read_bytes()
        require(data.isascii() and sha256(data).hexdigest() == digest, "changed " + name)
        require(name not in result, "duplicate source " + name)
        result[name] = data
    return result


def reject_substitution(work, lean, libs, original):
    expected = b"TimeGrid.coeff (-2/1) 3"
    require(original.count(expected) == 1, "row 205 formula absent")
    wrong = original.replace(expected, b"TimeGrid.coeff (-1/1) 3")
    (work / "Changed.lean").write_bytes(wrong)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(work), *libs]))
    result = subprocess.run([str(lean), "-j1", "-DwarningAsError=true", "Changed.lean"],
                            cwd=work, env=env, capture_output=True, encoding="utf8")
    log = (result.stdout + result.stderr).lower()
    require(result.returncode == 1 and "error" in log and "205" in log and
            ("rfl" in log or "type mismatch" in log), "wrong power control failed " + log[:450])
    print("REJECTED_WRONG_BINDING", flush=True)


def main():
    binary = "lean.exe" if os.name == "nt" else "lean"
    default = Path.home() / ".elan/toolchains/leanprover--lean4---v4.28.0/bin" / binary
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path, help="local package index with packages[].name and dir")
    parser.add_argument("--lean", type=Path, default=default, help="installed Lean 4.28.0 binary")
    parser.add_argument("--check", action="store_true", help="verify inputs only, without compiling")
    args = parser.parse_args()
    base = linked_source()
    inputs = scope(base)
    index = args.index.resolve(strict=True)
    initial = index.read_bytes()
    libs = base.packages(index)
    lean = args.lean.resolve(strict=True)
    if args.check:
        print("EXTENDED_INPUTS_OK", len(inputs), "pinned modules, no Lean build")
        return
    with tempfile.TemporaryDirectory(prefix="choices-") as tmp:
        count = base.build(Path(tmp), lean, libs, inputs)
        reject_substitution(Path(tmp), lean, libs, inputs["Bindings.lean"])
    require(scope(linked_source()) == inputs, "reader changed during compilation")
    require(index.read_bytes() == initial and base.packages(index) == libs, "package index changed")
    print("REPORTS_OK", count)
    print("EXTENDED_OK", len(inputs), "modules")


if __name__ == "__main__":
    main()
