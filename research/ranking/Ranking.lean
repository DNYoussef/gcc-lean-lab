import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/- Compare true peak scores divided by the same five positive ideals.
   The rational inputs come from external computations, not Lean. -/
namespace Ranking

private theorem upper {a b c : Real} (hc : 0 < c) (h : a < b*c) : a/c < b := by
  apply (mul_lt_mul_iff_of_pos_right hc).mp
  rwa [div_mul_cancel_of_imp (by intro z; exact (hc.ne' z).elim)]

private theorem lower {a b c : Real} (hc : 0 < c) (h : b*c < a) : b < a/c := by
  apply (mul_lt_mul_iff_of_pos_right hc).mp
  rwa [div_mul_cancel_of_imp (by intro z; exact (hc.ne' z).elim)]

noncomputable def score (E J P K U e0 j0 p0 k0 u0 : Real) :=
  max (max (E/e0) (P/p0)) (max (K/k0) (max (U/u0) (J/j0)))

theorem strict
    {E J P K U E' J' P' K' U' e0 j0 p0 k0 u0 : Real}
    (he : 0.0019 < e0) (hj : 0.000272 < j0) (hp : 0.000035 < p0)
    (hk : 0.0028 < k0) (hu : 0.49 < u0)
    (hj' : j0 < 0.00030) (hu' : u0 < 0.505)
    (be : E < 0.002022) (bj : J < 0.000325) (bp : P < 0.0000381)
    (bk : K < 0.00305) (bu : U < 0.534)
    (rival : Or (0.00033 < J') (0.61 < U')) :
    score E J P K U e0 j0 p0 k0 u0 <
    score E' J' P' K' U' e0 j0 p0 k0 u0 := by
  have e : E/e0 < 1.1 := (upper (by linarith : 0 < e0)) (by linarith)
  have p : P/p0 < 1.1 := (upper (by linarith : 0 < p0)) (by linarith)
  have k : K/k0 < 1.1 := (upper (by linarith : 0 < k0)) (by linarith)
  have u : U/u0 < 1.1 := (upper (by linarith : 0 < u0)) (by linarith)
  have jpos : 0 < j0 := by linarith
  have upos : 0 < u0 := by linarith
  have h : And (1.1 < max (U'/u0) (J'/j0)) (J/j0 < max (U'/u0) (J'/j0)) := by
    rcases rival with v | v
    . have a : 1.1 < J'/j0 := (lower jpos) (by linarith)
      have b : J/j0 < J'/j0 := div_lt_div_of_pos_right (by linarith) jpos
      exact And.intro (a.trans_le (le_max_right _ _)) (b.trans_le (le_max_right _ _))
    . have a : 1.2 < U'/u0 := (lower upos) (by linarith)
      have b : J/j0 < 1.2 := (upper jpos) (by linarith)
      have c := a.trans_le (le_max_left (U'/u0) (J'/j0))
      exact And.intro (lt_trans (by norm_num : (1.1:Real) < 1.2) c) (b.trans c)
  unfold score
  refine lt_of_lt_of_le ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
  exact max_lt (max_lt (e.trans h.1) (p.trans h.1))
    (max_lt (k.trans h.1) (max_lt (u.trans h.1) h.2))

end Ranking
#print axioms Ranking.strict
