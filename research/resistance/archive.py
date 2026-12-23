"""Compile trusted archive inputs without extracting files into the checkout."""
from argparse import ArgumentParser
from hashlib import sha256
import os
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from zipfile import ZipFile

parser = ArgumentParser(description=__doc__)
parser.add_argument("archive", type=Path)
parser.add_argument("lean", nargs="?", default="lean", help="Lean 4.28.0 executable")
args = parser.parse_args()
pins = {
    "EdgeRemainder": "9e01cfe7642c8ddf2824e5af1d18f58642c621ef99503a5381ea043474f71a3b",
    "PathFloor": "6a8eb99ae9079b2a582b8534fe3ba21423f41b24e3888499b816184a0c543f36",
}
sources = {}
with ZipFile(args.archive) as archive:
    for name, expected in pins.items():
        member = "Lean-Research/05-Resistance/Project/" + name + ".lean"
        if archive.namelist().count(member) != 1:
            raise ValueError("Missing or duplicate source for " + name)
        source = archive.read(member)
        if sha256(source).hexdigest() != expected:
            raise ValueError("Unexpected source for " + name)
        sources[name] = source

outputs = {name: Path(name + ".olean") for name in sources}
for path in outputs.values():
    if os.path.lexists(path):
        raise FileExistsError(path)

# Compile the pair in isolation before making either result available.
with TemporaryDirectory(dir=Path.cwd()) as work:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [work, env.get("LEAN_PATH")]))
    for name, source in sources.items():
        run([args.lean, "-j2", "--stdin", "-o", str(Path(work) / outputs[name])],
            input=source, check=True, env=env)
    for i, path in enumerate(outputs.values()):
        try:
            os.link(Path(work) / path, path)
        except OSError:
            # A concurrent writer may already own the previous output name.
            if i:
                print("Partial output. Retry in a new empty directory.", file=sys.stderr)
            raise
for name in sources:
    print(name, pins[name])
print("ARCHIVE_READY")
