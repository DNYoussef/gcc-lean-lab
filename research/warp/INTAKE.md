# A mass envelope changes the wall problem

Source comparison, 19 December 2026. The local inputs are two different
private packages named WarpLab. Retain both. The file Warp/Shell.lean
means something different in each package, even though both expose the
namespace Warp.Shell. An overlay or a blanket import would lose that
distinction.

## What the six Downloads files contribute

| Files | What to preserve or reuse |
|---|---|
| Warp-Research.pdf and Warp-Lab-Lean.zip (Lab) | Pages 2-5 separate density, flux and observer tests. Radial.projection allows arbitrary endpoint drops. Dominant.Wall.edge_law and Dominant.Geometry.necessary bound the shift near the shell's inner face. ShellNull treats a particular mass-matched counterexample. |
| Warp-Explorer.html | The first panel uses the normalized tanh wall and the forward axial root. The second panel compares paired entropy, binary Jeffreys and squared rapidity increments on linear and regridded drift samples. See Lab page 6 and Warp/Explore*.lean. |
| Warp-Drive-Research.pdf and Warp-Drive-Lean.zip (Drive) | Pages 2-6 connect transverse density, a forward causal barrier, optimized axial and zero-expansion actions, a curved pocket and material support. Warp/Wall.lean supplies the twice-matched soft family. |
| Warp-Explorer (1).html | Drive page 7 and Warp/Explorer.lean describe a different experiment. The harmonic gasket's normalized first and second load moments shrink by factors 4/5 and 528/625. The third combines two modes with a growing leading term for nonconstant data and nonzero speed. This mesh has no assigned spacetime geometry. |

The first HTML matches Lab's Warp-Explorer.html byte for byte. The second
matches Drive's Explorer.html. Both standalone PDFs differ in bytes from
their packaged versions, with identical extracted text on every page.
That does not establish identical artwork or links. The supplied build scripts and custom audit code were not run. The two HTMLs were inspected as text for this comparison.

## How the existing work fits

* The adjacent Wall.lean, Matching.lean and FlatFamily.lean and Drive's
  Warp/Wall.lean share the finite annulus, reciprocal optimum and first
  taper family. Their normalized coordinates have opposite signs. Even
  powers agree. Keep this branch's GK integral transport and the more
  general endpoint projection in Lab. Drive adds a second family with
  two vanishing derivatives at the endpoints. Lab's written quintic
  example costs 10/7 of capacity, as in Drive's cubic_quintic theorem.
* Frames.lean checks a stationary axial light speed and a special
  constraint. Lab's ADM, ADMNull and Observers and Drive's Constraint,
  Causal, Stationary and Energy develop different, stronger statements
  under their own hypotheses. Drive's optimized zero-expansion to axial
  cost ratio exceeds 9/4 in its radial comparison (Warp.Aspect.floor_lt).
  The physical reduction to a radial stream action stays external.
* Lab's Radiation and Drive's Rocket share the exterior radiation budget
  used by Warp.reversal in Frames.lean.
  Cavity motion and the external mass law remain separate questions.
  The latter's underlying paper is [Le, Eq. 2.10](https://arxiv.org/pdf/2606.22531).
* Drive's GrossmanKatz/Base.lean and GKRelatives/Gasket.lean are exact
  copies of the lab sources under parts/gk. Avoid vendoring duplicates.
  Keep both explorers with separate labels and separate measures.

## A new conditional consequence

[IntakeBound.lean](IntakeBound.lean) uses Lab's stationary equatorial
shell assumptions and Drive's profile class. Write w = v f for the
covariant shift amplitude with v positive and f going from 1 to 0 on
[a,b]. The symbols s and H bound the spatial factor q from below and
lapse N from above. The enclosed mass function is m. These quantities
belong to a stationary shell. No measured speed is inferred from v.

Lab's first-order Wall includes the zero core mass, zero inner strain,
radial derivatives, metric bounds, Hamiltonian inequality, momentum
equation and the equatorial flux test. Given the stronger Geometry and
its flux test, use Geometry.wall to obtain this input. The flux test is
necessary for the dominant energy condition. It does not certify it.

On this shape use the comparison functional J = integral of r^2 f'(r)^2.
In a flat-slice axial metric it has the interpretation given in README.md.
Here it measures shape alone. No identification with curved-shell energy,
ADM mass or propulsion cost is assumed.

At any interior radius r define

    R = 1/a - 1/r,   T = 1/r - 1/b,   S = R + T,
    A = 6 H (r-a) m(r) / (a^2 s^2 v).

1. Apply Lab's capacity inequality on the two subintervals. Completing
   the square gives (R - S (1-f(r)))^2 <= R T (S J - 1).
2. The shell edge law gives 1-f(r) <= A. Thus
   max(0,R-S A)^2 <= R T (S J - 1). A positive deficit at any radius
   gives a quantitative penalty. Neither step assumes monotonicity.
3. Drive's soft profile of positive even exponent n has
   S J - 1 = (11 n + 5)/((3 n + 1)(4 n + 1)) < 1/n.
   Consequently n max(0,R-S A)^2 < R T. For a = 1, b = 2 and r = 8/7,
   the condition 48 H m(r) <= 7 s^2 v implies n < 12. This sufficient
   exclusion test makes no claim that smaller exponents are feasible.
4. The strongest result, Warp.Cross.uniform_gap, lets the entire profile
   and shell vary. Fix a, b, s, H and v. Require one common upper bound M
   for enclosed mass, continuous at a with M(a) = 0. Near a, choose r so
   M(r) < a s^2 v / (12 H b S). This makes S A <= R/2. The positive
   lower bound S J >= 1 + R/(4 T) at that chosen radius is uniform over
   all such candidates. No Lipschitz assumption on f' is needed.

The last statement complements [SlopeBudget.lean](SlopeBudget.lean),
where a bound on slope change controls the gap directly. The common
mass envelope is substantive. Allowing it to change without a shared
bound, or allowing s or v to approach zero, removes this uniform
argument. A future numerical test should bound integration errors and
sample the excess against the largest certified deficit. The inequality
does not prove existence or stability of any candidate.

## How the check is isolated

Use Lean 4.28.0 with mathlib 4.28.0. The source bundle Pair.lean for this
check uses the unedited module bodies in the following order.

1. From Lab's Warp directory take Shell, Radial, Budget, Dominant, Bridge.
2. Append only Wall from Drive's Warp directory.
3. Hoist distinct mathlib imports in sorted order. Each of these six
   pinned sources leaves one noncomputable section open. Close that
   section and the surrounding wrapper with one end apiece. Each Lab
   import outside mathlib refers to an earlier file in this list.
   Drive's Wall.lean imports only mathlib, including no Warp.Shell.
   The script assumes the pinned import layout. It checks the first
   module on each matched import line and the net section count.
   It is not a general Lean parser.

Alternatively build the same six sources as individual modules in a
fresh package and make Pair.lean import Warp.Bridge and Warp.Wall.
Do not import the archive-wide Warp root or Drive's Shell. The intake
check used the first method. Pair is an isolated dependency outside the
default lab build. The proof is pending packaging for that build.
The SHA256 of the local Pair.lean used for checking was
837372e279e28b066e2abe84e673ba28c773d745100e57743ef478d66d7e663c.

Save the snippet as pair.py in a fresh directory. Pass the paths to
the private Lab and Drive ZIPs, in that order. The script checks both
inputs and generated bytes before creating Pair.lean. With the pinned
Lean compiler on PATH and mathlib and its dependencies already on
LEAN_PATH, use the following commands in PowerShell. Substitute your
actual paths. To include Stability.lean, first run
`lake build GrossmanKatz WallResearch` in the lab. Use its Lake
environment so Wall.olean and the GrossmanKatz modules are on LEAN_PATH.
Copy IntakeBound.lean and Stability.lean from this folder to the fresh
directory alongside pair.py. Run the commands there.

    python pair.py "PATH/TO/Warp-Lab-Lean.zip" "PATH/TO/Warp-Drive-Lean.zip"
    lean -j1 -o Pair.olean Pair.lean
    $env:LEAN_PATH = (Get-Location).Path + [IO.Path]::PathSeparator + $env:LEAN_PATH
    lean -j1 -o IntakeBound.olean IntakeBound.lean
    lean -j1 Stability.lean

The archive hashes pin the inputs, including their exact text layout.

```python
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import sys
from zipfile import ZipFile

packages = [
    ("Lab", ["Shell", "Radial", "Budget", "Dominant", "Bridge"],
     "efdbf38accf95a6c0ebbf15d116e7d6de9523c33c5a2b1d59b510b78dcab59a5"),
    ("Drive", ["Wall"],
     "0d482195e56ad57879b1efe3e44c9f43c5675ad05c2b3eaae38b5334ad6d42ff"),
]
imports = set()
bodies = ""
if len(sys.argv) != 3:
    raise SystemExit("Usage: pair.py LAB_ZIP DRIVE_ZIP")
seen = set()
for path, (edition, modules, digest) in zip(sys.argv[1:], packages):
    data = Path(path).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Wrong {edition} ZIP: {path}")
    with ZipFile(BytesIO(data)) as z:
        for name in modules:
            raw = z.read(f"WarpLab/Warp/{name}.lean").decode("utf8")
            raw = raw.replace("\r\n", "\n")
            for dep in re.findall(r"^import (\S+)", raw, re.M):
                if dep.startswith("Mathlib."):
                    imports.add(dep)
                elif dep not in seen or edition == "Drive":
                    raise ValueError(f"Unexpected import in {name}: {dep}")
            seen.add("Warp." + name)
            opens = re.findall(r"^(?:noncomputable section|section|namespace)\b",
                               raw, re.M)
            if len(opens) - len(re.findall(r"^end\b", raw, re.M)) != 1:
                raise ValueError(f"Unexpected section count in {name}")
            body = re.sub(r"^import .*\n", "", raw, flags=re.M)
            bodies += "\nsection\n" + body + "\nend\nend\n"
checks = ("#print axioms Warp.Dominant.Geometry.necessary\n"
          "#print axioms Warp.Wall.soft_action")
header = "\n".join("import " + m for m in sorted(imports))
data = (header + "\n" + bodies + "\n" + checks).replace("\n", "\r\n").encode()
if sha256(data).hexdigest() != (
    "837372e279e28b066e2abe84e673ba28c773d745100e57743ef478d66d7e663c"
):
    raise ValueError("Unexpected bundle digest")
with open("Pair.lean", "xb") as out:
    out.write(data)
```
