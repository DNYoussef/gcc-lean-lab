import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
namespace Decode

private theorem relative {x m e : Real} (he : 0 < e)
    (h : Or (x < m /\ m < e) (e < m /\ m < x)) :
    |m / e - 1| < |x / e - 1| := by
  cases h with
  | inl left =>
    have hm := (div_lt_one he).mpr left.2
    have hx := (div_lt_one he).mpr (left.1.trans left.2)
    rw [abs_of_neg (sub_neg.mpr hm), abs_of_neg (sub_neg.mpr hx)]
    exact neg_lt_neg (sub_lt_sub_right (div_lt_div_of_pos_right left.1 he) 1)
  | inr right =>
    have hm := (one_lt_div he).mpr right.1
    have hx := (one_lt_div he).mpr (right.1.trans right.2)
    rw [abs_of_pos (sub_pos.mpr hm), abs_of_pos (sub_pos.mpr hx)]
    exact sub_lt_sub_right (div_lt_div_of_pos_right right.2 he) 1

/-- A positive intermediate value remains strictly closer after decoding.
Negative powers reverse the order of all three positive values. -/
theorem closer {X M E r : Real} (hx : 0 < X) (hm : 0 < M) (he : 0 < E)
    (hr : Ne r 0) (between : Or (X < M /\ M < E) (E < M /\ M < X)) :
    |M ^ ((1 : Real)/r) / E ^ ((1 : Real)/r) - 1| <
    |X ^ ((1 : Real)/r) / E ^ ((1 : Real)/r) - 1| := by
  apply relative (Real.rpow_pos_of_pos he _)
  cases lt_or_gt_of_ne hr with
  | inl neg =>
    have hn := div_neg_of_pos_of_neg zero_lt_one neg
    cases between with
    | inl h => exact Or.inr (And.intro (Real.rpow_lt_rpow_of_neg hm h.2 hn)
        (Real.rpow_lt_rpow_of_neg hx h.1 hn))
    | inr h => exact Or.inl (And.intro (Real.rpow_lt_rpow_of_neg hm h.2 hn)
        (Real.rpow_lt_rpow_of_neg he h.1 hn))
  | inr pos =>
    have hp := div_pos zero_lt_one pos
    cases between with
    | inl h => exact Or.inl (And.intro (Real.rpow_lt_rpow hx.le h.1 hp)
        (Real.rpow_lt_rpow hm.le h.2 hp))
    | inr h => exact Or.inr (And.intro (Real.rpow_lt_rpow he.le h.1 hp)
        (Real.rpow_lt_rpow hm.le h.2 hp))

#print axioms Decode.closer
end Decode
