import Mathlib

/-!
# Loss margin (Shang brief)

Source: an uncompiled proposed lemma in the private Shang brief (not published).

Reading of the letters: `b` is `sum |f|` over all line readings of a
candidate difference `f`; `a` is the mass of the 10 readings of largest absolute value and `s` the
mass of the
11 of largest absolute value. The certified bound is `a <= 5b/12` (from the brief's check log: the
10 largest carry at most
5/12), and the sorted-average step gives `10 s <= 11 a` (the 11th largest reading is at most the
average a/10 of the ten largest, so s <= a + a/10). Then an 11-entry corrupted set `B`
has `sum_B |f| <= s`, so `b - 2 s`, which the decoder argument uses as a lower bound on the
residual-loss increase, is at least `b/12`. In the decoder application, `b > 0` makes the bound
`b/12` strictly positive;
the Lean theorem itself allows `a = b = s = 0`.

As a Lean statement this is plain linear arithmetic on three reals. It has no tie to
tomography beyond the hypotheses, which are assumed here, not derived: the `5/12` bound rests
on the external certificate, and `10 s <= 11 a` on sorting. It is only the last
arithmetic step of the exact-recovery argument. Not a corollary of a repo theorem.

Route comparison: none; the step is elementary and we did not compare it with a published proof.

References (checked 2026-12-16 at the arXiv abstract page).

* [CandesTao2005] E. Candes and T. Tao, "Decoding by Linear Programming", 2005,
  arXiv:math/0502327 (abstract only). Exact recovery by l1 (least absolute deviation)
  minimization when the number of
  arbitrary corruptions is at most a fixed fraction of the length, under conditions on the coding
  matrix; the abstract gives no value for the fraction. The Shang brief's certificate
  bounds the mass of the ten readings of largest absolute value by five twelfths of the total
  absolute mass. `loss_margin` proves the arithmetic consequence of that
  bound and the sorting inequality.
-/

namespace Connections.Briefs

/-- If `12 a <= 5 b` and `10 s <= 11 a`, then `b/12 <= b - 2 s`. Reason: `s <= 11a/10 <= 11b/24`, so
`b - 2s >= b - 11b/12 = b/12`. These are the last arithmetic steps of the decoder argument; the margin
is positive only when b > 0 (the bound b/12 is). `linarith` checks the linear combination:
10 s <= 11 a and 12 a <= 5 b give 120 s <= 55 b. -/
theorem loss_margin {a b s : Real} (h : 12 * a <= 5 * b) (hs : 10 * s <= 11 * a) :
    b / 12 <= b - 2 * s := by linarith

end Connections.Briefs
