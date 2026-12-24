# Checking the flattening proofs

Use Python 3.10 or later with assertions enabled, Git, Lean 4.28.0 and
the nine package revisions in [Balanced/verify.py](Balanced/verify.py).
Keep all nine folders together in a writable copy. Preserve line endings.
The checkers build in temporary directories under their own folders.

## Which proof answers my question?

- To see what can be learned from four slopes, start with
  [four samples](Rectangle/README.md). For a whole rectangle, compare
  [additive error](Balanced/README.md) and [relative error](Relative/README.md).
- For the M4 example, see [the explicit clock](Baseline/README.md),
  [smaller rectangles](PositiveSlack/README.md) and
  [an oscillating clock](Certified/README.md).
- To check whether one answer is unique, see [different optimal fits](Nonunique/README.md).
  The [midpoint grid](Invisible/README.md) and [tuned step](ContinuousSteps/README.md)
  show why agreement at sampled points has limits.

## Package list

The JSON index lists each package name and absolute checkout directory.
A standard Lake project keeps these under .lake/packages. Each needs
its own .git directory and compiled objects in .lake/build/lib/lean.
The Lake manifest alone lacks the required directory entries.

From the lab root, after preparing dependencies, run this command to
create a new packages.json. Keep the file private because it contains
local paths. The command refuses to overwrite an existing file.

    python -I -B -c "import json,pathlib; p=pathlib.Path; names=[v['name'] for v in json.loads(p('lake-manifest.json').read_bytes())['packages']]; rows=[dict(name=n,dir=str((p('.lake/packages')/n).resolve(strict=True))) for n in names]; print(json.dumps(dict(packages=rows),indent=2),file=open('packages.json','x',encoding='ascii'))"

For other dependency layouts, substitute the actual absolute paths.
Use absolute paths for the list and the Lean executable. Inside Balanced,
ContinuousSteps, Invisible and Nonunique run

    python -I -B verify.py --manifest "path/to/packages.json" --lean "path/to/lean"

Inside Baseline, Certified, PositiveSlack, Rectangle and Relative run

    python -I -B verify.py "path/to/packages.json" --lean "path/to/lean"

On Windows some checkers wait for a free compiler slot using PowerShell.
Run one checker at a time. Keep each Wrong.lean.control beside its checker.
From this folder, run python -I -S -B check_pins.py for a quick integrity
test of the shared verifier. It does not run Lean.
