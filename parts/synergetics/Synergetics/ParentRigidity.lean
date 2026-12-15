import Synergetics.ParentRigiditySeed

/-!
# Every positive-scale parent FCC contact framework is infinitesimally rigid

The octahedral starting frame removes exactly the six ambient velocity
parameters. In the Coxeter chamber every remaining vertex has three bars
to lower radial shells with independent directions. Strong induction then
forces a zero residual velocity everywhere. This is a statement about the
actual embedded bars, with no assumption of isotropy of the displacement
field and no generic-position hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity.Crystal
open Coxeter
open FCC (site Inside neighbors)
variable {m : ℕ} {u : Velocity}

private theorem pos_operate (s : Signed) (p : FCC.Point) :
    pos (operate s p) = act s (pos p) := by
  rw [pos,site_operate]
  funext i
  simp only [Lattice.embed,pos,act]
  split <;> simp

private theorem diff_operate (s : Signed) (p q : Point) :
    act s p - act s q = act s (p-q) := by
  funext i
  simp only [Pi.sub_apply,act]
  split <;> ring

private theorem dot_operate (s : Signed) (p q : Point) :
    dot3 (act s p) (act s q) = dot3 p q := by
  rw [dot_as_product,dot_as_product,dotProduct,dotProduct,
    ← Equiv.sum_comp s.pick (fun i => p i * q i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold act
  split <;> simp

def pull (s : Signed) (u : Velocity) (p : FCC.Point) := act s⁻¹ (u (operate s p))

theorem Flex.pullback (hu : Flex m u) (s : Signed) : Flex m (pull s u) := by
  intro p q hp hq
  obtain ⟨hq,h⟩ := Frame.adjacent_iff.mp hq
  have a := hu.bar ((inside_operate s _ _).mpr hp) ((inside_operate s _ _).mpr hq)
    ((Frame.quadrance_operate s p q).trans h)
  rw [pos_operate,pos_operate,diff_operate] at a
  rw [pull,pull,diff_operate,← dot_operate s,← act_mul,mul_inv_cancel,act_one]
  exact a

private theorem act_zero (s : Signed) : act s (0 : Point) = 0 := by
  funext i
  simp [act]

private theorem InnerFixed.pullback (h : InnerFixed m u) (s : Signed) : InnerFixed m (pull s u) := by
  intro p hp lt
  rw [pull,h _ ((inside_operate _ _ _).mpr hp) ((Frame.radial_operate s p).le.trans lt),act_zero]

private theorem chamber (hu : Flex m u) (base : InnerFixed m u)
    {a b c : ℤ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c)
    (hp : Inside m (a,b,c))
    (ih : ∀ q, Inside m q → Frame.radial q < Frame.radial (a,b,c) → u q = 0) :
    u (a,b,c) = 0 := by
  have pin (q : FCC.Point) (hq : Inside m q) (lt : Frame.radial q < Frame.radial (a,b,c))
      (e : Frame.quadrance (a,b,c) q = 2) : Anchor m u (a,b,c) q :=
    ⟨hq,e,ih q hq lt⟩
  by_cases cz : c = 0
  · subst c
    by_cases small : a ≤ 1
    · apply base _ hp
      simp only [Frame.radial,Frame.inner]
      have h₁ : a = 0 ∨ a = 1 := by omega
      have h₂ : b = 0 ∨ b = 1 := by omega
      rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> decide
    refine hu.pin hp (a-1,b-1,0) (a-1,b,-1) (a-1,b,1) ?_ ?_ ?_ ?det
    case det =>
      norm_num [pos,Lattice.embed,site,triple,Matrix.cons_val_two]
    all_goals
      apply pin
      · simp only [Inside,FCC.peak,FCC.mass,Nat.max_le] at hp ⊢
        omega
      · simp only [Frame.radial,Frame.inner]
        nlinarith
      · unfold Frame.quadrance
        ring
  · refine hu.pin hp (a-1,b-1,c) (a-1,b,c-1) (a,b-1,c-1) ?_ ?_ ?_ ?det
    case det =>
      norm_num [pos,Lattice.embed,site,triple,Matrix.cons_val_two]
    all_goals
      apply pin
      · simp only [Inside,FCC.peak,FCC.mass,Nat.max_le] at hp ⊢
        omega
      · simp only [Frame.radial,Frame.inner]
        linarith [show 1 ≤ c by omega]
      · unfold Frame.quadrance
        ring

private theorem shell (hu : Flex m u) (base : InnerFixed m u) {p : FCC.Point} (hp : Inside m p)
    (ih : ∀ q, Inside m q → Frame.radial q < Frame.radial p → u q = 0) :
    u p = 0 := by
  obtain ⟨s,h⟩ := chamber_exists (site p)
  have ba : (operate s p).2.1 ≤ (operate s p).1 := h.1 (by decide : (0:Fin 3) ≤ 1)
  have cb : (operate s p).2.2 ≤ (operate s p).2.1 := h.1 (by decide : (1:Fin 3) ≤ 2)
  have pos : 0 ≤ (operate s p).2.2 := h.2 2
  have fixed : pull s⁻¹ u (operate s p) = 0 := by
    refine chamber (hu.pullback _) (base.pullback _) ba cb pos ((inside_operate s m p).mpr hp) ?_
    intro q hq lt
    change Frame.radial q < Frame.radial (operate s p) at lt
    rw [Frame.radial_operate] at lt
    rw [pull,ih _ ((inside_operate _ _ _).mpr hq) (by rw [Frame.radial_operate]; exact lt),act_zero]
  rw [pull,operate_inv,inv_inv] at fixed
  rw [← act_inv s (u p),fixed,act_zero]

theorem pinned (hm : 0 < m) (hu : Flex m u) (h : Poles (offset m) u 0)
    {p : FCC.Point} (hp : Inside m p) : u p = 0 := by
  have base := inner_fixed hm hu h
  suffices aux : ∀ n : ℕ, ∀ q, Inside m q → (Frame.radial q).toNat = n → u q = 0 from
    aux _ p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq eq
    apply shell hu base hq
    intro r hr lt
    have := Frame.radial_nonneg r
    exact ih (Frame.radial r).toNat (by omega) r hr rfl

theorem Flex.reconstruct (hm : 0 < m) (hu : Flex m u) (p : FCC.Point) (hp : Inside m p) :
    u p = motion (read (offset m) u) p := by
  obtain ⟨a,b,c,d,e,f⟩ := reference_motion hm hu
  have z : Poles (offset m) (u - motion (read (offset m) u)) 0 := by
    simp only [Poles,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]
    exact ⟨a,b,c,d,e,f⟩
  exact sub_eq_zero.mp (pinned hm (hu.sub (motion_flex _ _)) z hp)

/-- All and only translations plus infinitesimal rotations, with unique
six parameters, preserve the bars to first order. No condition is
imposed on velocities assigned outside the crystal. -/
theorem infinitesimal_rigidity (hm : 0 < m) (u : Velocity) :
    Flex m u ↔ ∃! a : Fin 6 → ℝ, ∀ p, Inside m p → u p = motion a p := by
  constructor
  · intro hu
    refine ⟨read (offset m) u,hu.reconstruct hm,fun a h => ?_⟩
    obtain ⟨v,w,x,y,z,t⟩ := poles_inside hm
    exact (read_eq (show Poles (offset m) u (motion a) from
      ⟨h _ v,h _ w,h _ x,h _ y,h _ z,h _ t⟩)).symm
  · rintro ⟨a,h,_⟩ p q hp hq
    rw [h p hp,h q (Frame.adjacent_iff.mp hq).1]
    exact motion_flex m a p q hp hq

end Synergetics.Rigidity.Crystal
end
