import GKResearchLab.ShapeTest

/-!
# Alberti brief: a ratio gap rules out confusability

Source: a proposed lemma in the private Alberti brief (not published).

Plain meaning: compare the two signal ratios `x i / z i` and `x j / z j`. An unknown
relative gain `g` must fit the error bounds at both samples. At sample `i` the noisy readings
around `x i` and `g * z i` can agree exactly when `g` lies between
`((1-e)/(1+e)) * (x i / z i)` and `((1+e)/(1-e)) * (x i / z i)`. If the first ratio divided by
the second exceeds `((1+e)/(1-e))^2`, that is `(1+e)^2 * x j * z i < (1-e)^2 * x i * z j`, the
lower endpoint at `i` exceeds the upper endpoint at `j`, so no gain works at both samples. Then, for
positive
responses and relative error 0 <= e < 1, no positive relative gain and no shared
measurement vector on the sample set can make the two responses overlap within
relative error `e` (the `Confusable` model of `GK.ShapeTest`).

Direct corollary of `GK.ShapeTest.confusable_iff` (the nonempty hypothesis is
supplied by the sample `i`). The Lean statement below follows from `confusable_iff`
under the positivity, error-bound and sample-membership hypotheses shown.

Why it holds. The theorem `confusable_iff` says two responses are confusable exactly when
for every pair of samples `i`, `j` the cross-product inequality
`(1-e)^2 * x i * z j <= (1+e)^2 * x j * z i` holds; the unknown gain has cancelled. The
hypothesis `gap` is the strict reverse of that inequality for the pair `(i, j)`, so the
required inequality fails at `(i, j)` and, by `confusable_iff`, the responses are not
confusable. No outside source is cited: this is a one-step use of a library theorem.
-/

namespace Connections.Briefs

/-- A ratio gap for one pair of samples rules out confusability: for positive `x`, `z` on
the sample set `s`, noise `0 <= e < 1`, and samples `i`, `j` with
`(1+e)^2 * x j * z i < (1-e)^2 * x i * z j`, the two responses are not confusable. Proof:
if they were, `confusable_iff` would give the opposite non-strict inequality for `(i, j)`,
contradicting `gap`. -/
theorem ratio_obstruction {iota : Type*} {s : Finset iota}
    {x z : iota -> Real} {e : Real} (he : 0 <= e) (he' : e < 1)
    (hx : forall i, Membership.mem s i -> 0 < x i) (hz : forall i, Membership.mem s i -> 0 < z i)
    {i j : iota} (hi : Membership.mem s i) (hj : Membership.mem s j)
    (gap : (1+e)^2 * x j * z i < (1-e)^2 * x i * z j) :
    Not (GK.ShapeTest.Confusable s x z e) := by
  intro h
  -- `confusable_iff` turns `h` into the cross-product inequality for the pair `(i, j)`,
  -- which contradicts the strict reverse inequality `gap`.
  exact (not_le.mpr gap)
    ((GK.ShapeTest.confusable_iff (Exists.intro i hi) he he' hx hz).mp h i hi j hj)

end Connections.Briefs
