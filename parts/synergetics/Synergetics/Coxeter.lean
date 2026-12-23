import Synergetics.WalkHistory
import Synergetics.WalkLattice
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-!
# The rank-three signed permutation group

The reflection generators of type B₃ permute two adjacent coordinates
or change the sign of the last one. We exhibit the finite group, its
action on the round sphere and the canonical representative of each orbit.

Two adjacent swaps and a change of the last sign generate the
48 signed permutations of three coordinates. [Reading2005], p. 9,
numbers the same type B generators from the sign-changing end.
For the sphere and its 48 chambers see [BowdenEtAl2017], Figure 2
and p. 5.

Sorting absolute values works over a linearly ordered additive
commutative group. Every orbit has exactly one representative in
the closed chamber, even on a mirror. For distinct nonzero
magnitudes `unique_sector` also gives a unique group element.
On the positive-scale crystal `graph_iff_signed` identifies the same
partition of sites for both actions. It makes no assertion
that each graph automorphism is a signed permutation.

References
[Reading2005] Nathan Reading.
Cambrian lattices.
Author preprint, version 2, 2005. arxiv:math/0402086

[BowdenEtAl2017] Laney Bowden, Andrea Haynes, Clayton Shonkwiler and Aaron Shukert.
Spherical Geometry and the Least Symmetric Triangle.
Preprint, 2017. arxiv:1708.01559
-/

set_option autoImplicit false
namespace Synergetics.Coxeter

/-- In row i, pick a source coordinate and optionally negate it. -/
@[ext] structure Signed where
  pick : Equiv.Perm (Fin 3)
  flip : Fin 3 → Bool

instance : DecidableEq Signed := fun g h =>
  decidable_of_iff ((∀ i, g.pick i = h.pick i) ∧ (∀ i, g.flip i = h.flip i))
    ⟨fun e => Signed.ext (Equiv.ext e.1) (funext e.2), by rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Encode a signed permutation by one index permutation and three Boolean signs. -/
private def codes : Signed ≃ Equiv.Perm (Fin 3) × (Fin 3 → Bool) :=
  ⟨fun g => (g.pick, g.flip), fun u => ⟨u.1,u.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype Signed := Fintype.ofEquiv _ codes.symm

/-- There are six coordinate orders with eight choices of signs each. -/
theorem signed_card : Fintype.card Signed = 48 := by
  rw [Fintype.card_congr codes, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rfl

instance : Group Signed where
  one := ⟨Equiv.refl _, fun _ => false⟩
  mul g h := ⟨g.pick.trans h.pick, fun i => g.flip i ^^ h.flip (g.pick i)⟩
  inv g := ⟨g.pick.symm, g.flip ∘ g.pick.symm⟩
  one_mul g := by
    refine Signed.ext (Equiv.refl_trans _) (funext fun i => ?_)
    exact Bool.false_xor _
  mul_one g := by
    refine Signed.ext (Equiv.trans_refl _) (funext fun i => ?_)
    exact Bool.xor_false _
  mul_assoc g h j := by
    refine Signed.ext (Equiv.trans_assoc _ _ _) (funext fun i => ?_)
    exact Bool.xor_assoc _ _ _
  inv_mul_cancel g := by
    refine Signed.ext (Equiv.symm_trans_self _) (funext fun i => ?_)
    exact Bool.xor_self _

/-- Reorder the coordinates without changing signs. -/
def permute (π : Equiv.Perm (Fin 3)) : Signed := ⟨π, fun _ => false⟩
/-- Change the indicated signs without reordering the coordinates. -/
def toggle (b : Fin 3 → Bool) : Signed := ⟨Equiv.refl _, b⟩

/-- Exchange the first two coordinates. -/
def s₁ : Signed := permute (Equiv.swap 0 1)
/-- Exchange the last two coordinates. -/
def s₂ : Signed := permute (Equiv.swap 1 2)
/-- Negate only the last coordinate. -/
def s₃ : Signed := toggle (fun i => decide (i = 2))

/-- Each of the three generating reflections has order two. -/
theorem generator_orders : orderOf s₁ = 2 ∧ orderOf s₂ = 2 ∧ orderOf s₃ = 2 := by
  exact ⟨orderOf_eq_prime (by decide) (by decide),
    orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide)⟩

/-- The two neighboring products have orders three and four. The distant product has order two. -/
theorem coxeter_orders :
    orderOf (s₁*s₂) = 3 ∧ orderOf (s₂*s₃) = 4 ∧ orderOf (s₁*s₃) = 2 := by
  refine ⟨orderOf_eq_prime (by decide) (by decide), ?_, orderOf_eq_prime (by decide) (by decide)⟩
  apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  refine ⟨by decide, ?_⟩
  intro m hm hn
  have h : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases h with rfl | rfl | rfl <;> decide

/-- List the six permutation words in the two swaps. -/
private theorem perm_choices (π : Equiv.Perm (Fin 3)) :
    permute π = 1 ∨ permute π = s₁ ∨ permute π = s₂ ∨ permute π = s₁*s₂ ∨
    permute π = s₂*s₁ ∨ permute π = s₁*s₂*s₁ := by
  revert π
  decide

/-- Move the last-coordinate sign change into each requested position by conjugation. -/
private theorem toggle_word (b : Fin 3 → Bool) :
    toggle b =
    (if b 0 then (s₁*s₂*s₃*s₂*s₁) else 1) *
    (if b 1 then (s₂*s₃*s₂) else 1) *
    (if b 2 then s₃ else 1) := by
  revert b
  decide

/-- These three generators suffice for all 48 group elements. -/
theorem generators : Subgroup.closure ({s₁,s₂,s₃} : Set Signed) = ⊤ := by
  let G := Subgroup.closure ({s₁,s₂,s₃} : Set Signed)
  have h₁ : s₁ ∈ G := Subgroup.subset_closure (by simp)
  have h₂ : s₂ ∈ G := Subgroup.subset_closure (by simp)
  have h₃ : s₃ ∈ G := Subgroup.subset_closure (by simp)
  apply G.eq_top_iff'.mpr
  intro g
  -- Use the six permutation words to handle the unsigned part.
  have hp : permute g.pick ∈ G := by
    rcases perm_choices g.pick with h|h|h|h|h|h <;> rw [h]
    · exact G.one_mem
    · exact h₁
    · exact h₂
    · exact G.mul_mem h₁ h₂
    · exact G.mul_mem h₂ h₁
    · exact G.mul_mem (G.mul_mem h₁ h₂) h₁
  -- The sign choices are products of conjugated generators.
  have ht : toggle g.flip ∈ G := by
    rw [toggle_word]
    refine G.mul_mem (G.mul_mem ?_ ?_) ?_
    · split
      · exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem h₁ h₂) h₃) h₂) h₁
      · exact G.one_mem
    · split
      · exact G.mul_mem (G.mul_mem h₂ h₃) h₂
      · exact G.one_mem
    · split <;> first | exact h₃ | exact G.one_mem
  have h : toggle g.flip * permute g.pick = g := by
    exact Signed.ext (Equiv.refl_trans _) (funext fun i => Bool.xor_false _)
  exact h ▸ G.mul_mem ht hp

/-- Read the selected coordinate and apply its output sign. -/
def act {R : Type} [Neg R] (g : Signed) (p : Fin 3 → R) (i : Fin 3) : R :=
  if g.flip i then -p (g.pick i) else p (g.pick i)

/-- The identity leaves the vector unchanged. -/
theorem act_one {R : Type} [Neg R] (p : Fin 3 → R) : act 1 p = p := rfl

/-- The group product acts by applying the right factor first. -/
theorem act_mul {R : Type} [AddGroup R] (g h : Signed) (p : Fin 3 → R) :
    act (g*h) p = act g (act h p) := by
  funext i
  change (if g.flip i ^^ h.flip (g.pick i) then -p (h.pick (g.pick i))
      else p (h.pick (g.pick i))) = _
  simp only [act]
  cases g.flip i <;> cases h.flip (g.pick i) <;> simp

/-- The inverse action recovers the original vector. -/
theorem act_inv {R : Type} [AddGroup R] (g : Signed) (p : Fin 3 → R) :
    act g⁻¹ (act g p) = p := by rw [← act_mul, inv_mul_cancel, act_one]

/-- Radial squared length in the raw coordinates used by edgeSq. -/
def norm2 (p : Point) : ℝ := ∑ i, p i ^ 2

/-- The real unit sphere in the three coordinate model. -/
def sphere : Set Point := {p | norm2 p = 1}

/-- Signed permutations preserve the sum of squares. -/
theorem norm2_act (g : Signed) (p : Point) : norm2 (act g p) = norm2 p := by
  unfold norm2
  rw [← Equiv.sum_comp g.pick (fun i => p i ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  unfold act
  split <;> simp

/-- Membership in the unit sphere is invariant. -/
theorem act_sphere (g : Signed) (p : Point) : act g p ∈ sphere ↔ p ∈ sphere := by
  change norm2 (act g p) = 1 ↔ norm2 p = 1
  rw [norm2_act]

instance : MulAction Signed sphere where
  smul g p := ⟨act g p.1, (act_sphere g p).mpr p.2⟩
  one_smul _ := rfl
  mul_smul g h p := Subtype.ext (act_mul g h p.1)

/-- The action preserves the scaled squared edge length. -/
theorem act_distance (g : Signed) (p q : Point) :
    edgeSq (act g p) (act g q) = edgeSq p q := by
  -- Apply the sum-of-squares identity to the difference vector.
  have d : act g q - act g p = act g (q-p) := by
    funext i
    simp only [Pi.sub_apply,act]
    split <;> ring
  have e := norm2_act g (q-p)
  rw [← d] at e
  simp only [norm2, Fin.sum_univ_three, Pi.sub_apply] at e
  exact congrArg (fun r : ℝ => r/2) e

/-- The fixed sets are the two adjacent coordinate equalities and the zero last coordinate. -/
theorem simple_mirrors (p : Point) :
    (act s₁ p = p ↔ p 0 = p 1) ∧
    (act s₂ p = p ↔ p 1 = p 2) ∧
    (act s₃ p = p ↔ p 2 = 0) := by
  -- The first swap fixes a vector precisely on its coordinate equality.
  constructor
  · constructor
    · intro h
      exact congrFun h 1
    · intro h
      funext i
      fin_cases i
      · exact h.symm
      · exact h
      · rfl
  -- Repeat for the second swap, then test the last sign change.
  constructor
  · constructor
    · intro h
      exact congrFun h 2
    · intro h
      funext i
      fin_cases i
      · rfl
      · exact h.symm
      · exact h
  · constructor
    · intro h
      have e : -p 2 = p 2 := congrFun h 2
      linarith
    · intro h
      funext i
      fin_cases i
      · rfl
      · rfl
      · change -p 2 = p 2
        rw [h, neg_zero]

section

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Coordinates are nonnegative and weakly decreasing. -/
def Closed (p : Fin 3 → R) : Prop := Antitone p ∧ ∀ i, 0 ≤ p i
/-- Coordinates are positive and strictly decreasing. -/
def Strict (p : Fin 3 → R) : Prop := StrictAnti p ∧ ∀ i, 0 < p i
/-- Each coordinate is nonzero and the absolute values are pairwise distinct. -/
def Regular (p : Fin 3 → R) : Prop := Function.Injective (fun i => |p i|) ∧ ∀ i, p i ≠ 0

omit [IsOrderedAddMonoid R] in
/-- Strict inequalities imply the weak chamber inequalities. -/
theorem Strict.closed {p : Fin 3 → R} (h : Strict p) : Closed p :=
  ⟨h.1.antitone, fun i => (h.2 i).le⟩

/-- Strict order and positivity keep the point off all mirrors. -/
theorem Strict.regular {p : Fin 3 → R} (h : Strict p) : Regular p := by
  constructor
  · intro i j he
    simp only [abs_of_pos (h.2 i), abs_of_pos (h.2 j)] at he
    exact h.1.injective he
  · exact fun i => (h.2 i).ne'

omit [IsOrderedAddMonoid R] in
/-- Taking absolute values removes the chosen signs. -/
theorem abs_act (g : Signed) (p : Fin 3 → R) (i : Fin 3) :
    |act g p i| = |p (g.pick i)| := by
  unfold act
  split <;> simp

omit [IsOrderedAddMonoid R] in
/-- Nonzero and distinct magnitudes survive the action. -/
theorem regular_act (g : Signed) {p : Fin 3 → R} (h : Regular p) : Regular (act g p) := by
  constructor
  · intro i j e
    simp only [abs_act] at e
    exact g.pick.injective (h.1 e)
  · intro i
    unfold act
    split <;> simp [h.2]

/-- Every vector has a signed permutation in the closed chamber. -/
theorem chamber_exists (p : Fin 3 → R) : ∃ g, Closed (act g p) := by
  -- Sort absolute values in the reverse order and choose signs to make them nonnegative.
  let f : Fin 3 → Rᵒᵈ := fun i => OrderDual.toDual |p i|
  let π := Tuple.sort f
  let g : Signed := ⟨π, fun i => decide (p (π i) < 0)⟩
  have eq : act g p = (fun i => |p i|) ∘ π := by
    funext i
    change (if decide (p (π i) < 0) then -p (π i) else p (π i)) = |p (π i)|
    by_cases h : p (π i) < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (le_of_not_gt h)]
  refine ⟨g, ?_⟩
  rw [eq]
  exact ⟨fun _ _ h => Tuple.monotone_sort f h, fun _ => abs_nonneg _⟩

/-- Two closed-chamber representatives of the same orbit coincide. -/
theorem chamber_unique {p : Fin 3 → R} {g h : Signed}
    (a : Closed (act g p)) (b : Closed (act h p)) : act g p = act h p := by
  -- Both representatives arrange the same absolute values in decreasing order.
  have form (u : Signed) (c : Closed (act u p)) :
      act u p = (fun i => |p i|) ∘ u.pick := by
    funext i
    exact (abs_of_nonneg (c.2 i)).symm.trans (abs_act u p i)
  have eq₁ := form g a
  have eq₂ := form h b
  rw [eq₁] at a ⊢
  rw [eq₂] at b ⊢
  exact Tuple.unique_antitone a.1 b.1

/-- The closed chamber meets each orbit in exactly one point. -/
theorem fundamental (p : Fin 3 → R) :
    ∃! q, Closed q ∧ ∃ g, act g p = q := by
  obtain ⟨g,hg⟩ := chamber_exists p
  refine ⟨act g p, ⟨hg,g,rfl⟩, ?_⟩
  rintro _ ⟨h₁,h,rfl⟩
  exact chamber_unique h₁ hg

/-- The image of a regular vector determines the acting group element. -/
theorem sign_free {p : Fin 3 → R} (hp : Regular p) :
    Function.Injective (fun g => act g p) := by
  intro g h e
  -- Distinct absolute values recover the index permutation.
  have pick : g.pick = h.pick := by
    apply Equiv.ext
    intro i
    apply hp.1
    exact (abs_act g p i).symm.trans ((congrArg abs (congrFun e i)).trans (abs_act h p i))
  -- A nonzero coordinate distinguishes its two possible signs.
  refine Signed.ext pick ?_
  funext i
  have ne := hp.2 (h.pick i)
  have a := congrFun e i
  change act g p i = act h p i at a
  simp only [act, pick] at a
  cases hg : g.flip i <;> cases hh : h.flip i <;> simp [hg, hh] at a ⊢
  · rcases lt_or_gt_of_ne ne with lt | gt
    · exact (lt_trans lt (neg_pos.mpr lt)).ne a
    · exact (lt_trans (neg_neg_of_pos gt) gt).ne a.symm
  · rcases lt_or_gt_of_ne ne with lt | gt
    · exact (lt_trans lt (neg_pos.mpr lt)).ne a.symm
    · exact (lt_trans (neg_neg_of_pos gt) gt).ne a

/-- A regular vector has exactly one signed permutation carrying it into the strict chamber. -/
theorem unique_sector {p : Fin 3 → R} (hp : Regular p) : ∃! g, Strict (act g p) := by
  obtain ⟨g,hg⟩ := chamber_exists p
  have a := regular_act g hp
  have hi : Function.Injective (act g p) := fun _ _ he => a.1 (congrArg abs he)
  refine ⟨g, ⟨hg.1.strictAnti_of_injective hi, fun i => lt_of_le_of_ne (hg.2 i) (a.2 i).symm⟩, ?_⟩
  exact fun h e => sign_free hp (chamber_unique e.closed hg)

end

/-- List the six possible images of the three coordinate indices. -/
private theorem indices (π : Equiv.Perm (Fin 3)) :
    (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨ (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1) ∨
    (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2) ∨ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
    (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) ∨ (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0) := by
  revert π
  decide

/-- The integer sorted representative in the graph proofs is the point
in the closed B₃ chamber. -/
theorem chamber_key (p : FCC.Point) (g : Signed) (h : Closed (act g (FCC.site p))) :
    act g (FCC.site p) = FCC.site (FCC.point (FCC.key p)) := by
  -- Read the inequalities and recover the selected absolute values.
  let q := act g (FCC.site p)
  have ab : q 1 ≤ q 0 := h.1 (by decide : (0 : Fin 3) ≤ 1)
  have bc : q 2 ≤ q 1 := h.1 (by decide : (1 : Fin 3) ≤ 2)
  have e (i : Fin 3) : q i = |FCC.site p (g.pick i)| :=
    (abs_of_nonneg (h.2 i)).symm.trans (abs_act g (FCC.site p) i)
  have a := e 0
  have b := e 1
  have c := e 2
  change q = _
  have f₀ (r : FCC.Point) : FCC.site r 0 = r.1 := rfl
  have f₁ (r : FCC.Point) : FCC.site r 1 = r.2.1 := rfl
  have f₂ (r : FCC.Point) : FCC.site r 2 = r.2.2 := rfl
  -- In each index order identify the extreme magnitudes and the remaining coordinate.
  apply Lattice.site_ext
  all_goals
    rcases indices g.pick with ⟨u,w,t⟩ | ⟨u,w,t⟩ | ⟨u,w,t⟩ | ⟨u,w,t⟩ | ⟨u,w,t⟩ | ⟨u,w,t⟩ <;>
      simp only [u,w,t,f₀,f₁,f₂,FCC.point,FCC.key,FCC.peak,FCC.mass,FCC.low,
        Int.abs_eq_natAbs] at a b c ⊢ <;>
      omega

/-- Two integer sites have equal keys exactly when a signed permutation maps one to the other. -/
theorem key_iff_signed (p q : FCC.Point) :
    FCC.key p = FCC.key q ↔ ∃ g, act g (FCC.site p) = FCC.site q := by
  -- Compare the two representatives in the closed chamber.
  obtain ⟨g,hg⟩ := chamber_exists (FCC.site p)
  obtain ⟨h,hh⟩ := chamber_exists (FCC.site q)
  constructor
  · intro e
    refine ⟨h⁻¹*g, ?_⟩
    rw [act_mul,chamber_key p g hg,e,← chamber_key q h hh,act_inv]
  · rintro ⟨u,hu⟩
    have he : Closed (act (h*u) (FCC.site p)) := by rw [act_mul,hu]; exact hh
    have eq := chamber_unique hg he
    rw [act_mul,hu,chamber_key p g hg,chamber_key q h hh] at eq
    have ep := FCC.site_injective eq
    simp only [FCC.point,Prod.mk.injEq,Int.natCast_inj] at ep
    exact Prod.ext ep.1 (Prod.ext ep.2.1 ep.2.2)

/-- At positive scale the graph orbits agree with the signed permutation orbits on sites.
This includes sites with repeated coordinates or a zero coordinate. -/
theorem graph_iff_signed {m : ℕ} (hm : 0 < m) {p q : FCC.Point}
    (hp : FCC.Inside m p) (hq : FCC.Inside m q) :
    FCC.SameOrbit m p q ↔ ∃ g, act g (FCC.site p) = FCC.site q :=
  (FCC.orbit_iff_key_all hm hp hq).trans (key_iff_signed p q)

end Synergetics.Coxeter
