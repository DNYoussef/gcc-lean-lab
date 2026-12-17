import GKResearchLab.ShapeTest

/-!
# Alberti brief: a ratio gap rules out confusability

Source: a proposed lemma in the private Alberti brief (not published).

Plain meaning: if for two samples i, j the cross-ratio of the two signals
differs by more than the noise allows, namely
`(1+e)^2 * x j * z i < (1-e)^2 * x i * z j`, then, for positive
responses and relative error 0 <= e < 1, no positive relative gain and no shared
measurement vector on the sample set can make the two responses overlap within
relative error `e` (the `Confusable` model of `GK.ShapeTest`).

Direct corollary of `GK.ShapeTest.confusable_iff` (the nonempty hypothesis is
supplied by the sample `i`). The brief's statement is correct as written.
-/

namespace Connections.Briefs

theorem ratio_obstruction {iota : Type*} {s : Finset iota}
    {x z : iota -> Real} {e : Real} (he : 0 <= e) (he' : e < 1)
    (hx : forall i, Membership.mem s i -> 0 < x i) (hz : forall i, Membership.mem s i -> 0 < z i)
    {i j : iota} (hi : Membership.mem s i) (hj : Membership.mem s j)
    (gap : (1+e)^2 * x j * z i < (1-e)^2 * x i * z j) :
    Not (GK.ShapeTest.Confusable s x z e) := by
  intro h
  exact (not_le.mpr gap)
    ((GK.ShapeTest.confusable_iff (Exists.intro i hi) he he' hx hz).mp h i hi j hj)

end Connections.Briefs
