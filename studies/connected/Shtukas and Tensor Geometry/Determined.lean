import ExampleDistance
import NestedDistance

namespace Reading
open Finset
open scoped Classical
variable {X A B : Type} [Fintype X] [Nonempty X]

/-- Equal entropy under refinement implies equal partitions on the source. -/
theorem reverse_refinement (f : X -> A) (g : X -> B)
    (refines : forall x y, f x = f y -> g x = g y) (eq : H f = H g) :
    forall x y, g x = g y -> f x = f y := by
  intro x y hxy
  by_contra ne
  have hn : 0 < (Fintype.card X : Real) := Nat.cast_pos.mpr Fintype.card_pos
  have pos {C : Type} (u : X -> C) (z : X) : 0 < ((fiber u z).card : Real) :=
    Nat.cast_pos.mpr (card_pos.mpr (Exists.intro z (by simp [fiber])))
  have sub (z : X) : fiber f z <= fiber g z := fun w hw =>
    mem_filter.mpr (And.intro (mem_univ _) (refines z w (mem_filter.mp hw).2))
  have proper : fiber f x < fiber g x := by
    apply lt_of_le_of_ne (sub x)
    intro e
    have mem : Membership.mem (fiber g x) y := mem_filter.mpr (And.intro (mem_univ _) hxy)
    rw [<- e] at mem
    exact ne (mem_filter.mp mem).2
  apply eq.not_gt
  apply div_lt_div_of_pos_right _ hn
  apply sum_lt_sum
  . intro z _
    exact Real.log_le_log (div_pos hn (pos g z))
      (div_le_div_of_nonneg_left hn.le (pos f z) (Nat.cast_le.mpr (card_le_card (sub z))))
  exact Exists.intro x (And.intro (mem_univ _) (Real.log_lt_log (div_pos hn (pos g x))
    (div_lt_div_of_pos_left hn (pos f x) (Nat.cast_lt.mpr (card_lt_card proper)))))

theorem forced_iff (f : X -> A) (g : X -> B) :
    Real.sqrt (abs (H f - H g)) =
      Real.sqrt (H (paired f g) - H g) + Real.sqrt (H (paired f g) - H f) <->
    Or (forall x y, f x = f y -> g x = g y) (forall x y, g x = g y -> f x = f y) := by
  have fst : forall x y, paired f g x = paired f g y -> f x = f y :=
    fun _ _ e => congrArg Prod.fst e
  have snd : forall x y, paired f g x = paired f g y -> g x = g y :=
    fun _ _ e => congrArg Prod.snd e
  have hf := H_refinement _ _ fst
  have hg := H_refinement _ _ snd
  constructor
  . intro eq
    rcases le_total (H g) (H f) with h | h
    . have e : H (paired f g) = H f := by
        apply le_antisymm _ hf
        by_contra! lt
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at eq
        have strict := Real.sqrt_lt_sqrt (sub_nonneg.mpr h) (sub_lt_sub_right lt (H g))
        linarith only [eq, strict, Real.sqrt_nonneg (H (paired f g) - H f)]
      exact Or.inl fun x y hxy => snd x y (reverse_refinement _ _ fst e x y hxy)
    . have e : H (paired f g) = H g := by
        apply le_antisymm _ hg
        by_contra! lt
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at eq
        have strict := Real.sqrt_lt_sqrt (sub_nonneg.mpr h) (sub_lt_sub_right lt (H f))
        linarith only [eq, strict, Real.sqrt_nonneg (H (paired f g) - H g)]
      exact Or.inr fun x y hxy => fst x y (reverse_refinement _ _ snd e x y hxy)
  intro either
  rcases either with h | h
  . have e := le_antisymm (H_refinement f (paired f g)
      (fun x y e => Prod.ext e (h x y e))) hf
    rw [e, sub_self, Real.sqrt_zero, add_zero,
      abs_of_nonneg (sub_nonneg.mpr (H_refinement f g h))]
  . have e := le_antisymm (H_refinement g (paired f g)
      (fun x y e => Prod.ext (h x y e) e)) hg
    rw [e, sub_self, Real.sqrt_zero, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (H_refinement g f h))]

/-- Pointwise interpolation of distances preserves the laws. -/
noncomputable def interpolate (p : Real) (lo : 0 <= p) (hi : p <= 1)
    (D E : DistanceLaws) : DistanceLaws where
  d f g := (1-p)*D.d f g + p*E.d f g
  nonneg f g := add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (D.nonneg f g))
    (mul_nonneg lo (E.nonneg f g))
  symm f g := by rw [D.symm f g, E.symm f g]
  triangle f g h := by
    linarith only [mul_le_mul_of_nonneg_left (D.triangle f g h) (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left (E.triangle f g h) lo]
  nested f g h := by
    rw [nested_agreement D f g E h, show (1-p)*E.d f g + p*E.d f g = E.d f g by ring]
    exact E.nested f g h
  uniform u g hL he h := by
    rcases le_total (D.d u g) (E.d u g) with de | ed
    . apply (D.uniform u g hL he h).trans
      rw [sq, sq]
      apply mul_self_le_mul_self (D.nonneg u g)
      linarith only [mul_le_mul_of_nonneg_left de lo]
    . apply (E.uniform u g hL he h).trans
      rw [sq, sq]
      apply mul_self_le_mul_self (E.nonneg u g)
      linarith only [mul_le_mul_of_nonneg_left ed (sub_nonneg.mpr hi)]
  replicate f g n := by
    have bound (F : DistanceLaws) : F.d (copies f n) (copies g n) <= Real.sqrt n * F.d f g := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (F.nonneg f g))
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact F.replicate f g n
    rw [<- Real.sq_sqrt (Nat.cast_nonneg n), <- mul_pow, sq, sq]
    apply mul_self_le_mul_self
    . exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (D.nonneg _ _))
        (mul_nonneg lo (E.nonneg _ _))
    linarith only [mul_le_mul_of_nonneg_left (bound D) (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left (bound E) lo]

theorem interpolate_continuous (D E : DistanceLaws) (f : X -> A) (g : X -> B) :
    Continuous (fun p : Set.Icc (0 : Real) 1 =>
      (interpolate p.val p.property.1 p.property.2 D E).d f g) :=
  ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

#print axioms reverse_refinement
#print axioms forced_iff
#print axioms interpolate
#print axioms interpolate_continuous
end Reading

