import Synergetics.ParentRigiditySeed

/-!
# Every positive-scale parent FCC contact framework is infinitesimally rigid

Pin the six reference sites to remove the six ambient velocity parameters.
The lemma `inner_fixed` then fixes all sites of squared radius at most two.
In the subsequent shell induction, three independent bars to nearer sites
force each remaining velocity to vanish. These arguments use the actual bar
coordinates and require neither a generic placement nor an isotropic field.

For positive scale `infinitesimal_rigidity` identifies every
first-order motion of the given bars with a translation and
an infinitesimal rotation. One octahedron determines the six
parameters. A residual motion that fixes its six vertices
vanishes on successive shells by `pinned`.

For the initial convex octahedron see [Izmestiev2011],
Theorem 3.4. For the determinant in each three-bar
attachment see [WhiteWhiteley1983], p. 500. The nonlinear estimate in
[LazzaroniEtAl2017], revised preprint, Lemma 3.4 and (20) on p. 16,
concerns one octahedron with a convex image.
The shell argument checks the stated finite crystal at its
actual coordinates.

References
[WhiteWhiteley1983] Neil L. White and Walter Whiteley.
The Algebraic Geometry of Stresses in Frameworks.
SIAM Journal on Algebraic and Discrete Methods 4 (4), 1983. doi:10.1137/0604049

[Izmestiev2011] Ivan Izmestiev.
Infinitesimal rigidity of convex surfaces through the second derivative of the Hilbert-Einstein
functional I: Polyhedral case.
Preprint, version 1, 2011. arxiv:1105.5066

[LazzaroniEtAl2017] Giuliano Lazzaroni, Mariapia Palombaro and Anja Schlomerkemper.
Rigidity of three-dimensional lattices and dimension reduction in heterogeneous nanowires.
Discrete and Continuous Dynamical Systems Series S 10, 119-139, 2017. doi:10.3934/dcdss.2017007
Revised preprint at cvgmt.sns.it/paper/2619/ (file LPS-3d-revised-preprint).
-/

set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity.Crystal
open Coxeter
open FCC (site Inside neighbors)
variable {m : ℕ} {u : Velocity}

/-- Applying a signed permutation to a lattice site acts by the same transformation on its position. -/
private theorem pos_operate (s : Signed) (p : FCC.Point) :
    pos (operate s p) = act s (pos p) := by
  rw [pos,site_operate]
  funext i
  simp only [Lattice.embed,pos,act]
  split <;> simp

/-- Signed permutations commute with taking vector differences. -/
private theorem diff_operate (s : Signed) (p q : Point) :
    act s p - act s q = act s (p-q) := by
  funext i
  simp only [Pi.sub_apply,act]
  split <;> ring

/-- Reindexing the coordinates and reversing matching signs preserves the dot product. -/
private theorem dot_operate (s : Signed) (p q : Point) :
    dot3 (act s p) (act s q) = dot3 p q := by
  rw [dot_as_product,dot_as_product,dotProduct,dotProduct,
    ← Equiv.sum_comp s.pick (fun i => p i * q i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold act
  split <;> simp

/-- Transform a velocity field by moving its argument forward and its vector back. -/
def pull (s : Signed) (u : Velocity) (p : FCC.Point) := act s⁻¹ (u (operate s p))

/-- The pulled velocity field obeys the bar equations of the same crystal. -/
theorem Flex.pullback (hu : Flex m u) (s : Signed) : Flex m (pull s u) := by
  intro p q hp hq
  obtain ⟨hq,h⟩ := Frame.adjacent_iff.mp hq
  have a := hu.bar ((inside_operate s _ _).mpr hp) ((inside_operate s _ _).mpr hq)
    ((Frame.quadrance_operate s p q).trans h)
  rw [pos_operate,pos_operate,diff_operate] at a
  rw [pull,pull,diff_operate,← dot_operate s,← act_mul,mul_inv_cancel,act_one]
  exact a

/-- Every signed permutation fixes the zero velocity. -/
private theorem act_zero (s : Signed) : act s (0 : Point) = 0 := by
  funext i
  simp [act]

/-- A signed permutation preserves the inner set and the vanishing condition there. -/
private theorem InnerFixed.pullback (h : InnerFixed m u) (s : Signed) : InnerFixed m (pull s u) := by
  intro p hp lt
  rw [pull,h _ ((inside_operate _ _ _).mpr hp) ((Frame.radial_operate s p).le.trans lt),act_zero]

/-- Use the fixed inner sites as a base and three independent bars to lower shells
for the remaining cases in the ordered chamber. -/
private theorem chamber (hu : Flex m u) (base : InnerFixed m u)
    {a b c : ℤ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c)
    (hp : Inside m (a,b,c))
    (ih : ∀ q, Inside m q → Frame.radial q < Frame.radial (a,b,c) → u q = 0) :
    u (a,b,c) = 0 := by
  have pin (q : FCC.Point) (hq : Inside m q) (lt : Frame.radial q < Frame.radial (a,b,c))
      (e : Frame.quadrance (a,b,c) q = 2) : Anchor m u (a,b,c) q :=
    ⟨hq,e,ih q hq lt⟩
  -- On the coordinate plane the two neighbors off the plane supply opposite vertical components.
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
  -- With positive last coordinate use the three ways of reducing two coordinates by one.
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

/-- Change signed coordinates to put the site in the ordered chamber, then transform its velocity back.
-/
private theorem shell (hu : Flex m u) (base : InnerFixed m u) {p : FCC.Point} (hp : Inside m p)
    (ih : ∀ q, Inside m q → Frame.radial q < Frame.radial p → u q = 0) :
    u p = 0 := by
  obtain ⟨s,h⟩ := chamber_exists (site p)
  have ba : (operate s p).2.1 ≤ (operate s p).1 := h.1 (by decide : (0:Fin 3) ≤ 1)
  have cb : (operate s p).2.2 ≤ (operate s p).2.1 := h.1 (by decide : (1:Fin 3) ≤ 2)
  have pos : 0 ≤ (operate s p).2.2 := h.2 2
  -- Apply the chamber argument to the transformed velocity field and pull the conclusion back.
  have fixed : pull s⁻¹ u (operate s p) = 0 := by
    refine chamber (hu.pullback _) (base.pullback _) ba cb pos ((inside_operate s m p).mpr hp) ?_
    intro q hq lt
    change Frame.radial q < Frame.radial (operate s p) at lt
    rw [Frame.radial_operate] at lt
    rw [pull,ih _ ((inside_operate _ _ _).mpr hq) (by rw [Frame.radial_operate]; exact lt),act_zero]
  rw [pull,operate_inv,inv_inv] at fixed
  rw [← act_inv s (u p),fixed,act_zero]

/-- A flex stationary on the six reference sites is stationary throughout the crystal. -/
theorem pinned (hm : 0 < m) (hu : Flex m u) (h : Poles (offset m) u 0)
    {p : FCC.Point} (hp : Inside m p) : u p = 0 := by
  have base := inner_fixed hm hu h
  suffices aux : ∀ n : ℕ, ∀ q, Inside m q → (Frame.radial q).toNat = n → u q = 0 from
    aux _ p hp rfl
  intro n
  -- Every chosen anchor has smaller squared radius, so strong induction supplies its zero velocity.
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq eq
    apply shell hu base hq
    intro r hr lt
    have := Frame.radial_nonneg r
    exact ih (Frame.radial r).toNat (by omega) r hr rfl

/-- At each site the velocity equals the rigid motion read from the six reference velocities. -/
theorem Flex.reconstruct (hm : 0 < m) (hu : Flex m u) (p : FCC.Point) (hp : Inside m p) :
    u p = motion (read (offset m) u) p := by
  obtain ⟨a,b,c,d,e,f⟩ := reference_motion hm hu
  -- Subtract the rigid motion before pinning. Its six reference values agree with the original field.
  have z : Poles (offset m) (u - motion (read (offset m) u)) 0 := by
    simp only [Poles,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]
    exact ⟨a,b,c,d,e,f⟩
  exact sub_eq_zero.mp (pinned hm (hu.sub (motion_flex _ _)) z hp)

/-- All and only translations plus infinitesimal rotations, with unique
six parameters, preserve the bars to first order. No condition is
imposed on velocities assigned outside the crystal. -/
theorem infinitesimal_rigidity (hm : 0 < m) (u : Velocity) :
    Flex m u ↔ ∃! a : Fin 6 → ℝ, ∀ p, Inside m p → u p = motion a p := by
  -- The six reference sites belong to the crystal. Reading the motion there proves uniqueness.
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
