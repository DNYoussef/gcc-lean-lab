import Mathlib

/-!
# Loss margin (Shang brief)

The application supplies two bounds on the mass of the largest readings.

Reading of the letters: `b` is `sum |f|` over all line readings of a
candidate difference `f`. The masses of the 10 and 11 readings of largest absolute value
are `a` and `s`. Assume `a <= 5b/12`. Sorting gives `10 s <= 11 a`: the eleventh reading
is at most the average `a/10` of the ten largest, so `s <= a + a/10`. Then an 11-entry corrupted set `B`
has `sum_B |f| <= s`, so `b - 2 s`, which the decoder argument uses as a lower bound on the
residual-loss increase, is at least `b/12`. In the decoder application, `b > 0` makes the bound
`b/12` strictly positive.

Lean proves the last arithmetic step on three reals. Both the mass bound and the sorting
inequality are hypotheses of `loss_margin`.

Reference for context.

* [CandesTao2005] E. Candes and T. Tao, "Decoding by Linear Programming", 2005,
  arXiv:math/0502327 (abstract). Their result concerns exact recovery by l1 minimization under
  conditions on the coding matrix and a bound on the fraction of corrupted entries. The
  fraction 5/12 here is the assumed bound on absolute mass of the ten largest readings.
-/

namespace Connections.Briefs

/-- If `12 a <= 5 b` and `10 s <= 11 a`, then `b/12 <= b - 2 s`. Reason: `s <= 11a/10 <= 11b/24`, so
`b - 2s >= b - 11b/12 = b/12`. If `b > 0`, this lower bound is strictly positive.
`linarith` checks the linear combination:
10 s <= 11 a and 12 a <= 5 b give 120 s <= 55 b. -/
theorem loss_margin {a b s : Real} (h : 12 * a <= 5 * b) (hs : 10 * s <= 11 * a) :
    b / 12 <= b - 2 * s := by linarith

end Connections.Briefs
