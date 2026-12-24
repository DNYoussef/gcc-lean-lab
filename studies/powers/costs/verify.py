"""Rebuild the pinned B109 modules from local files. No downloads or Lake builds."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "8f9d9cff6bd728b17a24e163c9402775d9e6a365"
PINS = (
    ("B109Menu", "b4238b5b04adfe563654835ce0a6c9d19c35c011ec2165fe0c15a381c3863993"),
    ("Ordinary", "ea33e94add064ea4a7c18f7e201b57c4cb1a4af4fd869f8096c194778cb24222"),
    ("ChangedState", "af53a6f758c6b9b42ce9ba16c9fb678258d8de87255aa45d9c1e09b3ed10fddc"),
    ("LogCases", "87a06a4581274e42cc3d921dd13e175b9a0422f6d8508cc05b9aa4ec8c229e04"),
    ("TimePowers", "f5141d0d4c5be6a1d2be1c0fa7ad388258695b75d84c284bd748b4f797c00372"),
    ("B109", "d6d42bcde25807e0f19cc94b21feeb97d9e7046f498363c31d8ffa7f51eeb4d9"),
    ("Exhaustion", "7261d457fb6b6881ffe695f0e37f81c4a7aa31630c84e6e592e4aa90a11593b0"),
    ("Physical", "2d66573aa59d2df251bdc652f63026422f848d5fe59d3df62866be85a66032ae"),
    ("Both", "86347f2b9be225ce1a0ab1e7ba484f05c8811bb4eee8157637d455d4786248bf"),
    ("PhysicalBoth", "b507b64dcb34ba8594724e2cfbec256eaf36c91ee728dd440989ebbbe7b97397"),
    ("Domain", "d2fad749b928d4801960e6b919fcb3f91a7941812c43d66d8eca48e1c8aaf36e"),
    ("Transport", "8a24228c50eaf438df18bba91dfd7865df0de7d5905a6bab1902291a53e1bc67"),
    ("Coordinates", "505bf6351e042582cf0d690f2c0c5b70353608dd2e284ca6442b2a113356e8cd"),
    ("LogStateTime", "2eb82afccfce6ff8e706459e0c4d34ce65dd0f70d33e41b0b205d46f73a426fb"),
    ("LogTimeState", "0347e5141d0a5d01ead6ff5a3c7fccf811719fd498b6c16a4c7ebafcd5a70b75"),
    ("RepeatedLogState", "24a59883bcd99aaf80aae79c73f7b9f19e222c54e1a95e0faf7fb124d4cdab0b"),
    ("RepeatedLogTime", "3b4e634c5f575804d616d2713a3ac07ceade7663c0cae0fdf8c2124aadf258ab"),
    ("Accumulation", "cb0d58f7adc30c8b18ea68db3fcb1e8700106ee21f8a17f71a3036a98d1e159c"),
    ("TimeGrid", "b2c495e343003ab5dcce43e015cfbfc50a239e83be22a6c6a4c5abcefd27adaf"),
    ("PowerRows", "eed64c8b4419bdb8114553febe9549eabfff9d8bb7a32cc30d796996281c2407"),
    ("Capstone", "e3c0b1dec6bc288fe9263c160a07cc34bcf255f1e2793ec94e24d8043496c07b"),
    ("FormulaBindings", "86470c2df47d492621dd99ce2913a5c19bebd171ad042889cc41dc91c0f645dc"),
    ("LogCharts", "fd42b7d4101e34a3ca8d332625c3f85b8eb975889eee1bfbae68ba18e4ddbb9e"),
    ("Price", "54617287769bde2943955d2dd2de639158704b0c4678b418ab13d10efbe6057f"),
    ("Decision", "314d081b1999466bc3bc2f109824cf498126ca66b28fdacecab4269417e95bfe"),
    ("EveryCount", "a18727e37b6a95c482de78a3549f4d50e81c3b7aacca3e13981b857bcc9af496"),
    ("EveryPrice", "3bed1fc1b91dfea8c7c9829aa684e5f9990ec9e7de881bc206b25518549bf6a8"),
    ("Reuse", "dfe2b97c7a799b8b6b4ef962ac94e069c0810e4c3e2956d542ffc0a35b0749cf"),
    ("OddLogState", "2edbae26d18b37a965daed7022bbb030719cf36aa4d39abcdf0397ab22351e56"),
    ("OddLogTime", "4dbf9dd2eae544d8b31474e23d8d0679eef6c5ce69a83ad8c06c387d18e19899"),
    ("PlainCounts", "0b1d293405fb75530c1f1ae9c39aad77d083aa16f62f90ec2ae61f962b6e278d"),
    ("OddPower", "6179c442c85cb8ec986dc6c7b8e9e6b7edd04f778e1aca825db0941bd0fbb16e"),
    ("AllCounts", "54d03c39f436aae9ddfe34e8f5bd2cc862ee151b9963442fe86c8550f314242a"),
)
SAMPLE = r"""import Decision
import AllCounts
#print axioms Capstone.frontiers
#print axioms Decision.optima
#print axioms Decision.opposite32
#print axioms AllCounts.frontiers
#print axioms AllCounts.optima

example (other : Nat -> Prop) (j : Nat) :
    Exhaustion.Front B109Menu.literal (Both.passes Capstone.result other) j <->
      j = 223 \/ j = 228 :=
  (Capstone.frontiers Both.existsSolution other j).2
"""


def require(ok, note):
    if not ok:
        raise ValueError(note)


def sources():
    files = {name + ".lean": digest for name, digest in PINS}
    require(len(files) == len(PINS) and "Capstone.lean" in files, "invalid source inventory")
    actual = {p.name for p in HERE.iterdir() if p.suffix.lower() == ".lean"}
    require(actual == set(files), "missing or extra Lean files: " + str(actual ^ set(files)))
    result = {}
    for name, digest in files.items():
        path = HERE / name
        require(path.resolve() == path and path.is_file(), name)
        data = path.read_bytes()
        require(sha256(data).hexdigest() == digest, "changed bytes: " + name)
        result[name] = data
    require(len(result) == 33 and "AllCounts.lean" in result, "expected complete inventory")
    wrong_frontier(result["AllCounts.lean"])
    return result


def wrong_frontier(data):
    # Recheck the same declaration with its proposed winning index changed.
    # Keep imports and the original proof intact, regardless of binder names.
    header = re.search(rb"(?ms)^theorem\s+frontiers\b.*?(?=:=)", data)
    require(header, "AllCounts.frontiers statement missing")
    changed, n = re.subn(rb"(\b[A-Za-z_]\w*\s*=\s*)455\b", rb"\g<1>456", header[0])
    require(n > 0, "no index 455 in AllCounts.frontiers")
    return data[:header.start()] + changed + data[header.end():]


def packages(index):
    data = index.read_bytes()
    paths = {}
    for item in json.loads(data)["packages"]:
        name = item["name"]
        require(name not in paths, "duplicate package: " + name)
        paths[name] = (index.parent / item["dir"]).resolve(strict=True)
    root = paths["mathlib"]
    top, rev = subprocess.check_output(
        ["git", "--no-optional-locks", "--no-replace-objects", "-C", str(root),
         "rev-parse", "--show-toplevel", "HEAD"], text=True).splitlines()
    require(Path(top).resolve() == root and rev == MATHLIB, "Mathlib checkout or HEAD mismatch")
    lib = Path(".lake/build/lib/lean")
    require((root / lib / "Mathlib").is_dir(), "Mathlib needs a local build")
    print("MATHLIB_HEAD", rev, "PACKAGE_INDEX_SHA256", sha256(data).hexdigest(), flush=True)
    return [str(p / lib) for p in paths.values() if (p / lib).is_dir()]


def reports(source, log):
    names = re.findall(rb"^#print axioms\s+([\w.']+)", source, re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in names:
        prefix = "'" + name.decode("ascii") + "' "
        lines = [s[len(prefix):] for s in log.splitlines() if s.startswith(prefix)]
        require(len(lines) == 1, "missing or repeated report for " + prefix)
        if lines[0] != "does not depend on any axioms":
            match = re.fullmatch(r"depends on axioms: \[(.+)\]", lines[0])
            require(match and set(match[1].split(", ")) <= allowed, "unexpected axioms for " + prefix)
    return len(names)


def build(work, lean, libs, inputs):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(work), *libs]))
    def run(*args, negative=False):
        proc = subprocess.run([str(lean), "-j1", "-DwarningAsError=true", *args],
            cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        log = proc.stdout
        print(log.encode("ascii", "backslashreplace").decode().strip(), flush=True)
        if negative:
            require(proc.returncode == 1 and "type mismatch" in log.lower() and "456" in log,
                    "expected wrong frontier substitution to fail")
        else:
            proc.check_returncode()
            require("sorryAx" not in log and "warning:" not in log, "unexpected Lean diagnostic")
        return log

    require(run("--version").startswith("Lean (version 4.28.0,"), "expected Lean 4.28.0")
    count = 0
    for name, data in inputs.items():
        path = work / name
        path.write_bytes(data)
        log = run("-o", path.stem + ".olean", name)
        require(path.with_suffix(".olean").is_file(), "no compiled module: " + name)
        count += reports(data, log)
        print("BUILT", name, sha256(data).hexdigest(), flush=True)
    good = SAMPLE.encode("ascii")
    bad = wrong_frontier(inputs["AllCounts.lean"])
    (work / "Sample.lean").write_bytes(good)
    require(reports(good, run("Sample.lean")) == 5, "missing frontier or decision report")
    print("DECISION_AXIOMS_OK Decision.optima Decision.opposite32", flush=True)
    print("ALL_COUNTS_AXIOMS_OK AllCounts.frontiers AllCounts.optima", flush=True)
    print("CAPSTONE_LITERAL_SAMPLE_OK", flush=True)
    (work / "Wrong.lean").write_bytes(bad)
    run("Wrong.lean", negative=True)
    print("REJECTED_WRONG_FRONTIER_455_TO_456", flush=True)
    return count


def main():
    binary = "lean.exe" if os.name == "nt" else "lean"
    default = Path.home() / ".elan/toolchains/leanprover--lean4---v4.28.0/bin" / binary
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path, help="local package index with packages[].name and dir")
    parser.add_argument("--lean", type=Path, default=default, help="installed Lean 4.28.0 binary")
    parser.add_argument("--check", action="store_true", help="verify inputs only, without compiling")
    args = parser.parse_args()
    inputs = sources()
    index = args.index.resolve(strict=True)
    initial = index.read_bytes()
    libs = packages(index)
    lean = args.lean.resolve(strict=True)
    if args.check:
        print("B109_INPUTS_OK", len(inputs), "pinned modules, no Lean build")
        return
    with tempfile.TemporaryDirectory(prefix="b109-") as tmp:
        count = build(Path(tmp), lean, libs, inputs)
    require(sources() == inputs, "reader changed during compilation")
    require(index.read_bytes() == initial and packages(index) == libs, "package index changed")
    print("B109_PINNED_OK", len(inputs), "modules", count, "source reports and one capstone sample")


if __name__ == "__main__":
    main()
