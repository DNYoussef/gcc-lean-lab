import Link

/-! Compare two fixed protocols in the rest frame of the source and
receiver layout. This is a latency comparison, not a signal velocity. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Timing
open Observer.Meeting Observer.Link Observer.Plan
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]

def central (x y : V) := Norm.norm x + Norm.norm y
def direct (x y : V) := max (Norm.norm (y-x)) (Norm.norm (y+x))

/-- Exact accounting for the timing gap. The two nonnegative corrections
are imbalance between the radii and between the diagonal lengths. -/
theorem gap (x y : V) :
    2 * direct x y ^ 2 - central x y ^ 2 =
      (Norm.norm x - Norm.norm y)^2 +
      abs (Norm.norm (y-x)^2 - Norm.norm (y+x)^2) := by
  have p := parallelogram_law_with_norm Real y x
  unfold direct central
  rcases le_total (Norm.norm (y-x)) (Norm.norm (y+x)) with h | h
  . rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr (by simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) h))]
    linarith
  . rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (by simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) h))]
    linarith

theorem limits (x y : V) :
    direct x y <= central x y /\ central x y ^ 2 <= 2 * direct x y ^ 2 := by
  constructor
  . unfold direct central
    rw [add_comm (Norm.norm x) (Norm.norm y)]
    exact max_le (norm_sub_le _ _) (norm_add_le _ _)
  . have g := gap x y
    linarith [sq_nonneg (Norm.norm x - Norm.norm y),
      abs_nonneg (Norm.norm (y-x)^2 - Norm.norm (y+x)^2)]

theorem sharp (x y : V) :
    central x y ^ 2 = 2 * direct x y ^ 2 <->
      Norm.norm x = Norm.norm y /\ Norm.norm (y-x) = Norm.norm (y+x) := by
  have g := gap x y
  constructor
  . intro h
    have z : (Norm.norm x - Norm.norm y)^2 +
        abs (Norm.norm (y-x)^2 - Norm.norm (y+x)^2) = 0 := by linarith
    have a := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (abs_nonneg _)).mp z
    have b := sub_eq_zero.mp (abs_eq_zero.mp a.2)
    exact And.intro (sub_eq_zero.mp (eq_zero_of_pow_eq_zero a.1))
      (by nlinarith [norm_nonneg (y-x),norm_nonneg (y+x)])
  . intro h
    rw [h.1,h.2,sub_self,sub_self,abs_zero] at g
    linarith

/-- One erasure and one arbitrary corruption per block. Four copies of
each classical bit suffice. In the earlier window one central measurement
fails even with perfect unlimited classical fan-out. -/
theorem window (T : Real) (lo : 5 <= T) (hi : T < 7) :
    identifiesAt (0,horizontal) (0,-horizontal) (T,vertical) 4 1 1 (1/4) /\
    identifiesAt (0,horizontal) (0,-horizontal) (T,-vertical) 4 1 1 (1/4) /\
    Not (serves (0,horizontal) (0,-horizontal) (T,vertical) (T,-vertical)) := by
  have d := example_deadlines T
  have direct_ok := (speed horizontal vertical T 4 1 1 (1/4) (by norm_num)
    (by norm_num)).mpr (And.intro ((separate _ _ _).mp (d.2.mpr lo)) (by decide))
  exact And.intro direct_ok.1 (And.intro direct_ok.2 (fun s => not_le.mpr hi (d.1.mp s)))

end Observer.Timing
#print axioms Observer.Timing.gap
#print axioms Observer.Timing.limits
#print axioms Observer.Timing.sharp
#print axioms Observer.Timing.window
