# What changes when the guest answers?

**One commonly computable rule must separate a modeller-supplied
list of world pairs.** A council member votes yes or no. A guest
answers yes or no. Two clerks must each produce the same action,
using only their own observations. The action is a pair containing
the verdict and a copy of the guest's answer. The modeller stipulates
whether the verdict follows the vote or always reverses it.

| Vote | Guest | Verdict | Reversed verdict | Log under the original rule |
| --- | --- | --- | --- | --- |
| No | No | No | Yes | No, No |
| No | Yes | No | Yes | No, Yes |
| Yes | No | Yes | No | Yes, No |
| Yes | Yes | Yes | No | Yes, Yes |

Compare rows one and two, then three and four. [The requests](Council.lean#L8)
include those pairs in both directions. The vote stays fixed and the
reply changes. This is how the modeller singles out the guest.

## Three choices about the record

1. Both clerks see both inputs. Publish only the verdict. Reversing
   the vote flips every verdict. The proof of council uses rows one
   and two, where the vote is No. That pair alone defeats the test
   under either convention. Read the Yes-vote case directly from
   rows three and four. Changing the reply leaves each verdict fixed.
2. Keep the same observations and publish the entire log. For either
   verdict convention one rule now distinguishes both pairs. It
   achieves this simply by copying the reply. The guest still does
   not control a verdict.
3. Publish the log but let one clerk see only the vote. That clerk
   must give the same answer in the first two rows. Agreement forces
   failure even if all restrictions on actions are removed.
   With the required log, the clerk cannot copy the unseen reply.
   The fourth claim of council would therefore hold even with no
   requests. The separate result blocked removes the action rule
   and isolates the failure to distinguish the two rows.

[visible](Council.lean#L27) handles full observation and any public
projection. [blocked](Council.lean#L46) proves the missing-observation
obstruction. [council](Council.lean#L59) puts the cases together.
Each verdict convention is held fixed across the four rows. The
modeller fixes the allowed actions, observers, public outputs and
requests. No speaker identity or causal intervention is inferred.

James P. Carse's *Finite and Infinite Games*, section 43, motivates
the question provisionally. This is one test of distinctions within
a fixed activity. A participant might instead change the activity
itself. The calculation cannot select a unique interpretation of the
passage or establish that having a voice means leaving a public trace.

## Replay

From the gcc-lean-lab repository root with leanprover/lean4:v4.28.0,
run the independent Std proof.

    lean -j1 -DwarningAsError=true parts/connections/Connections/Council.lean

In a scratch copy, replace the reversed vote in logbook with the vote
itself. The first claim of council fails. In a fresh copy keep the
verdict rule but replace the copied reply w.2 in logbook with false.
The first two rows then have the same log, and the third claim fails.

## Optional comparison with the companion studies

[Test](Council.lean#L17) mirrors
[Carse.Voice.Responsive](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/passages/Voice.lean#L46-L48).
The first condition uses
[Implementable](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/Cooperation.lean#L17-L18),
whose defining condition reads

    forall i, exists localRule : R -> A, forall w, localRule (obs i w) = f w

The standalone module imports only Std. Only the optional comparison
below imports the actual study definitions and tests their match.
Iff.rfl succeeds when the two propositions agree by definition.

Use the repository's compiled Mathlib dependencies from lake-manifest.json
at revision 8f9d9cff6bd728b17a24e163c9402775d9e6a365. Save the Lean block
as Check.lean and the Python block as check.py together in a fresh
directory outside the repository. From the repository root run
lake env python -I -S -B /absolute/path/to/check.py using Python 3.10
or later. Only temporary copies receive object files.

```lean
import Voice
import Council
open Connections.Council
example {O : Type} (obs : Bool -> World -> World) (r : Bool)
    (out : World -> O) (f : World -> World) :
    Test obs r out f <-> Carse.Voice.Responsive obs (allowed r) out ask f := Iff.rfl
example (r : Bool) :
    exists f, Carse.Voice.Responsive both (allowed r) id ask f :=
  council.2.2.1 r
example (r : Bool) :
    Not (exists f, Carse.Voice.Responsive both (allowed r) Prod.fst ask f) :=
  council.2.1 r
example (r : Bool) :
    Not (exists f, Carse.Voice.Responsive limited (allowed r) id ask f) :=
  council.2.2.2 r
```

```python
from pathlib import Path
import os, subprocess, tempfile

root = Path.cwd()
prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
check = Path(__file__).with_name("Check.lean")
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
    mods = "Channel Reading Coalitions CoalitionEvidence Communication"
    mods += " Foundations Alignment Counterexamples Treaty Alignment_v2 Cooperation"
    files = {Path("Carse") / (m + ".lean"): root / "studies/cooperation"
             for m in mods.split()}
    files[Path("Voice.lean")] = root / "studies/passages"
    files[Path("Council.lean")] = root / "parts/connections/Connections"
    files[Path("Check.lean")] = check.parent
    for rel, src in files.items():
        dst = folder / rel
        dst.parent.mkdir(exist_ok=True)
        dst.write_bytes((src / rel).read_bytes())
        subprocess.run([str(lean), "-j1",
                        "-DwarningAsError=true", "-o", str(rel.with_suffix(".olean")),
                        str(rel)], cwd=folder, env=env, check=True)
    print("VOICE_BRIDGE_OK")
```
