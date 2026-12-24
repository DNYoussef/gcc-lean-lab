# Choosing powers before integration

Start with one real power of a positive input multiplied by a fixed
coefficient. Add one to its exponent. Use that sum as the new time power
for a constant integrand, or half the sum for a line through the origin.
Either needs only one midpoint panel in exact arithmetic. For example,
an exponent of seven thirds gives powers ten thirds and five thirds.
If the original exponent is minus one, use natural log time instead.
The zeroth power is constant and has no inverse.

* Power.lean checks the signed derivative, inverse and transformed exponent.
  A negative power reverses the direction of time. Keep both the derivative
  sign and the transformed endpoints in their original traversal order.
* Panels.lean proves preservation of the signed integral for every nonzero
  power on positive endpoints. It checks the two midpoint choices and the
  reciprocal log case. A zero coefficient or equal endpoints give trivial
  ties. The proofs do not establish strict error for every other chart.
* State.lean handles a differential equation whose slope is a constant
  times a power of time times a power of the positive state. Subtract the
  state exponent from one and raise the state to that power. If the state
  exponent is one, take its natural logarithm instead. Both remove the
  state factor locally. A power state must stay positive for decoding.
  The proof does not establish existence through the endpoint or safety
  of intermediate stages. A log state may be negative.

The rule proposes coordinates from the formula. It does not prove that a
generator offers them, that a search discovers them, or that a solver
executes the reduced formula. Mixed sums, singularities and nonpositive
inputs require separate analysis. These three proofs leave rounding,
work and ranking open.

## Where to look for the measurements

- [Cost of a change of state](costs/README.md) and [one extra power](extended/README.md)
  compare two ways to count work. [Direction of the error](direction/README.md)
  and [cancellation](scalar/README.md) examine the real arithmetic.
- [Search grid](grid/README.md), [size limits](caps/README.md) and
  [evidence for a choice](evidence/README.md) distinguish the cheapest
  passing settings from a complete list of tradeoffs.
- [Predictions](forecast/README.md), [more clocks](clocks/README.md) and
  [keeping charts](keep/README.md) compare choices before and after
  scoring. Each study names its own inputs and limits.
- An example with eight charts follows the [first step](curvature/First%20step/README.md),
  [normalized step](curvature/Normalized%20step/README.md),
  [curvature bound](curvature/General%20bound/README.md),
  [rounding](curvature/Implementation/README.md) and [prices](curvature/Prices/README.md).

## Reference Python build

The finite grid, clock, forecast and chart retention replays use CPython
3.10.21. The reference run used 64-bit Windows on AMD64 (MSC v.1944).
The interpreter, runtime DLL and fractions module match the stripped
Windows build from [Astral's python-build-standalone release 20260901](https://github.com/astral-sh/python-build-standalone/releases/tag/20260901).

    cpython-3.10.21+20260901-x86_64-pc-windows-msvc-install_only_stripped.tar.gz
    SHA-256 423464e7b3951317c7888fb890a9fa5f6a9d4e0ff71eb1b865b316eaaf63717d

The four drivers check the Python version. On another platform, math
library rounding can change the last digits. Keep the recorded checksums
unchanged when comparing results.

## Check the three coordinate proofs in a disposable copy of the lab

Start at the lab root with Lean 4.28.0, the pinned Mathlib build and Python 3.
The first command builds the shared module. The next two add this folder
to the Lake search path and check its two consumers independently.

    lake env lean -j1 -DwarningAsError=true -R studies/powers -o studies/powers/Power.olean studies/powers/Power.lean
    lake env python -c "import os,subprocess; os.environ['LEAN_PATH']=os.path.abspath('studies/powers')+os.pathsep+os.environ['LEAN_PATH']; subprocess.run(['lean','-j1','-DwarningAsError=true','-R','studies/powers','studies/powers/Panels.lean'],check=True)"
    lake env python -c "import os,subprocess; os.environ['LEAN_PATH']=os.path.abspath('studies/powers')+os.pathsep+os.environ['LEAN_PATH']; subprocess.run(['lean','-j1','-DwarningAsError=true','-R','studies/powers','studies/powers/State.lean'],check=True)"

Require exit zero each time. The printed theorem dependencies should use
only propext, Classical.choice and Quot.sound. The controls reject the
wrong exponent and the wrong sign on an inverse-square integral.

[Public edition and source checksums](Public%20edition.md)
