# Returning the shift to zero can force an action gap

[ReturnGap.lean](ReturnGap.lean) extends [IntakeBound](INTAKE.md) for
the stationary covariant shift metric used by Warp.JointFlux. Assume
the original spatial metric, a positive shift amplitude v, w = v f on
[a,b], f(a) = 1, f(b) = 0, continuous derivative, w nonnegative, and
vanishing outer strain P(b) = 0. Use the complete Warp.Dominant.Wall
hypotheses, including inner core and strain data, the two reduced
equatorial equations or inequalities, the necessary dominant flux test,
the spatial lower bound s > 0 and lapse upper bound H > 0.

The ordinary profile cost J is the integral of r^2 times the squared
derivative of f. These results about a shape comparison functional
do not assign a curved-shell energy or a transportation benefit.

## What changes

The previous uniform_gap needed a common continuous bound on enclosed
mass vanishing at the core. Under the additional return conditions and
a sufficiently small exterior mass ceiling, one total bound suffices.
This is a different sufficient condition. The older theorem still applies
without the return assumptions when its own hypotheses hold.

* return_slope combines the inner slope estimate with JointFlux.residual_mass.
  Write M for an upper bound on m(b). Negative radial shift derivative
  times a^2 s^2 is at most both 6 H m(r) and 4 H (M - m(r)).
  The maximum of their lower envelope is 12 H M / 5. No monotonicity
  of f is assumed. This envelope calculation also underlies the existing
  JointFlux.paired_budget theorem.
* Put L = 12 H M / (5 a^2 s^2 v). Then 1 - f(r) <= L (r-a).
  Write R = 1/a - 1/r, T = 1/r - 1/b and S = R + T.
  return_gap combines this one-sided estimate with the two-interval
  split_cost from IntakeBound. At any interior radius,

      S J >= 1 + max(0, R - S L (r-a))^2 / (R T).

* total_mass_gap chooses a common interior radius with r < 1/(a S L)
  whenever M > 0 and 12 H M S < 5 s^2 v. The excess is then uniformly
  positive across all admissible shell and profile choices. Feasibility
  itself is open. The return budget already requires L (b-a) >= 1.
* return_example sets a = 1, b = 2, assumes 8 H m(2) <= 5 s^2 v and
  tests r = 8/7. Taking L = 3/2 gives a resistance deficit of 1/56
  and S J >= 148/147. This is a certified lower bound, with no claim
  of sharpness.

The full squared time-tilt geometry in the Fusion numerical experiment
adds a spatial term proportional to minus the square of the tilt. These
results cannot be transferred to it without rederiving the constraints.

## Reproduce from the private archives

Use [the Pair recipe](INTAKE.md) for the Lab and Drive inputs in a fresh
working directory. Build Pair.olean there and put that directory and the
pinned mathlib dependencies on LEAN_PATH. Copy IntakeBound.lean and
ReturnGap.lean from this branch into that directory. Use Lean 4.28.0.

Warp-Fusion-Lean.zip has SHA256
e623285e2ee32881dcbe5d0265fc16e7fa7a9f3db86e67f76d73048ace6850d2.
Verify its digest. Copy only Fusion/Warp/Observers.lean and
Fusion/Warp/JointFlux.lean to Warp/Observers.lean and Warp/JointFlux.lean.
Create a one-line Warp/Bridge.lean containing only `import Pair`. The
bridge and its dependencies are already in Pair. The shim keeps the
import in the original JointFlux file working without duplicating them.
Compile in this order, stopping if any command fails.

    lean -j1 -o Warp/Bridge.olean Warp/Bridge.lean
    lean -j1 -o Warp/Observers.olean Warp/Observers.lean
    lean -j1 -o Warp/JointFlux.olean Warp/JointFlux.lean
    lean -j1 -o IntakeBound.olean IntakeBound.lean
    lean -j1 ReturnGap.lean

IntakeBound.lean prints five axiom reports. The final command prints
four. The only permitted axioms are propext, Classical.choice and
Quot.sound.
This proof is outside the default lab build.
