import Synergetics.KissingDesign
import Synergetics.Kissing

/-!
# A worked application of the packing proofs to graph symmetry

An arbitrary optimal kissing arrangement in eight dimensions is transitive
on its outer spheres. Ordered pairs are equivalent precisely when their
separations agree. The symmetry preserves all mutual distances. This
uses the fourth moment and reflection closure. It does not use uniqueness
of the optimal code, a group order, or a classification of root systems.

For E8, Proposition 6 of [WinterVanLuijk2021] gives the ordered pair orbits for distinct roots.
Their roots have squared length two, so their dot products are twice the unit values here. Lemma
1 covers repeated pairs. Theorem 8 of [BannaiSloane1981] gives uniqueness for the optimal
unit code up to isometry.

The proof of `optimal_pair_orbits` works directly with the code. A mixed fourth moment supplies
a direction pairing nontrivially with both given directions. On a fixed level about an anchor,
two distinct directions meeting at an acute angle have a difference that is itself a code
direction. Its reflection swaps the two while fixing the anchor [ZhouEtAl2019]. In the equator,
two sets of 60 exceptional points cannot cover the 126 directions. Compare Lemma 16 in
[WinterVanLuijk2021].

For positive radius, `optimal_contact_pairs` transfers this action to the outer centers. The
resulting permutations preserve every distance. The 56 contacts per center in
`optimal_contact_graph` give the 6720 edges in `outer_edge_count`. Compare [BannaiSloane1981],
equation (6), and [WinterVanLuijk2021], Remark 6.

References
[BannaiSloane1981] E. Bannai and N. J. A. Sloane, Uniqueness of Certain Spherical Codes,
Canadian Journal of Mathematics 33, 437-449, 1981, doi:10.4153/CJM-1981-038-7.
[WinterVanLuijk2021] R. Winter and R. van Luijk, The Action of the Weyl Group on the E8 Root
System, Graphs and Combinatorics 37, 1965-2064, 2021, doi:10.1007/s00373-021-02315-8.
[ZhouEtAl2019] Z. Zhou, F. Dupuis and H. Macbeth,
Mathlib.Analysis.InnerProductSpace.Projection.Reflection, Mathlib, file copyright year, 2019.
-/

set_option autoImplicit false
namespace Synergetics.RationalTrig.Kissing
noncomputable section
variable {I : Type*} [Fintype I]

/-- Two labels have the same orbit under the permutations preserving the Gram matrix. -/
def EquivalentSite (p : I → Fin 8 → ℝ) (i j : I) : Prop :=
  ∃ f : Equiv.Perm I, f i = j ∧ ∀ a b, p (f a) ⬝ᵥ p (f b) = p a ⬝ᵥ p b

omit [Fintype I] in
/-- Compose two permutations preserving every dot product to move between the end labels. -/
private theorem chain {p : I → Fin 8 → ℝ} {i j k : I}
    (a : EquivalentSite p i j) (b : EquivalentSite p j k) : EquivalentSite p i k := by
  obtain ⟨f,hf,sf⟩ := a
  obtain ⟨g,hg,sg⟩ := b
  exact ⟨f.trans g, by simp [hf,hg], fun x y => (sg _ _).trans (sf x y)⟩

/-- Reflection across the hyperplane perpendicular to a unit vector preserves every dot product. -/
private theorem reflection_preserves (u x y : Fin 8 → ℝ) (hu : q u = 1) :
    rootReflection u x ⬝ᵥ rootReflection u y = x ⬝ᵥ y := by
  change u ⬝ᵥ u = 1 at hu
  rw [rootReflection,rootReflection,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,hu,dotProduct_comm x u]
  ring

variable (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
include h sep size

omit size [Fintype I] in
/-- Separation distinguishes labels because coincident unit vectors have dot product one. -/
private theorem distinct_sites : Function.Injective p := by
  intro a b eq
  by_contra ne
  have r := sep a b ne
  rw [eq,show p b ⬝ᵥ p b = 1 from h b] at r
  norm_num at r

/-- Reflection in a code normal acts on the finite label set by a permutation preserving all
pairings. -/
private theorem reflection_perm (k : I) :
    ∃ f : Equiv.Perm I, (∀ a, rootReflection (p k) (p a) = p (f a)) ∧
      ∀ a b, p (f a) ⬝ᵥ p (f b) = p a ⬝ᵥ p b := by
  choose f hf using optimal_reflection p h sep size k
  have gram (a b : I) : p (f a) ⬝ᵥ p (f b) = p a ⬝ᵥ p b := by
    rw [← hf,← hf,reflection_preserves _ _ _ (h k)]
  -- A collision after reflection would contradict separation before reflection.
  have fi : Function.Injective f := by
    intro a b eq
    by_contra ne
    have r := sep a b ne
    rw [← gram,eq,show p (f b) ⬝ᵥ p (f b) = 1 from h _] at r
    norm_num at r
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,hf,gram⟩

/-- A reflection taking one direction to another witnesses that their labels share an orbit. -/
private theorem reflect_step {i j k : I} (e : rootReflection (p k) (p i) = p j) :
    EquivalentSite p i j := by
  obtain ⟨f,hf,gram⟩ := reflection_perm p h sep size k
  exact ⟨f, distinct_sites p h sep ((hf i).symm.trans e),gram⟩

/-- A pair with nonzero dot product can be joined by at most two code reflections. -/
private theorem nonorthogonal (i j : I) (nz : p i ⬝ᵥ p j ≠ 0) : EquivalentSite p i j := by
  by_cases ne : i = j
  · exact ⟨Equiv.refl I,ne,fun _ _ => rfl⟩
  have self (k : I) : p k ⬝ᵥ p k = 1 := h k
  have swap : p j ⬝ᵥ p i = p i ⬝ᵥ p j := dotProduct_comm _ _
  have flip (k : I) : rootReflection (p k) (p k) = -p k := by
    rw [rootReflection,self,mul_one,two_smul,sub_add_eq_sub_sub,sub_self,zero_sub]
  rcases optimal_angles p h sep size i j ne with d | d | d | d
  · apply reflect_step p h sep size (k := i)
    rw [flip]
    have s : p i + p j = 0 := by
      apply (q_zero _).mp
      rw [q,add_dotProduct,dotProduct_add,dotProduct_add,self,self,swap,d]
      norm_num
    exact (neg_eq_of_add_eq_zero_right s)
  · obtain ⟨k,hk⟩ := optimal_reflection p h sep size j i
    refine chain (reflect_step p h sep size hk) (reflect_step p h sep size (k := i) ?_)
    rw [← hk,rootReflection,rootReflection,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,self,swap,d]
    ext a
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · exact (nz d).elim
  -- For positive pairing between distinct directions, their difference is itself a code
  -- direction.
  · obtain ⟨k,hk⟩ := optimal_reflection p h sep size j i
    apply reflect_step p h sep size (k := k)
    rw [← hk,rootReflection,rootReflection,sub_dotProduct,smul_dotProduct,
      smul_eq_mul,self,swap,d]
    ext a
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- In an optimal code some root has nonzero pairing with both given roots. -/
private theorem bridge (i j : I) :
    ∃ k, p i ⬝ᵥ p k ≠ 0 ∧ p j ⬝ᵥ p k ≠ 0 := by
  by_contra! no
  -- With two unit test directions the mixed fourth moment is at least three.
  have m := optimal_mixed_fourth p h sep size (p i) (p j)
  have z (k : I) : (p i ⬝ᵥ p k)^2 * (p j ⬝ᵥ p k)^2 = 0 := by
    by_cases e : p i ⬝ᵥ p k = 0
    · simp [e]
    · simp [no k e]
  simp only [z,Finset.sum_const_zero,h] at m
  nlinarith [sq_nonneg (p i ⬝ᵥ p j)]

/-- Every label can move to every other by a permutation preserving the Gram matrix. -/
theorem optimal_transitive (i j : I) : EquivalentSite p i j := by
  obtain ⟨k,a,b⟩ := bridge p h sep size i j
  rw [dotProduct_comm] at b
  exact chain (nonorthogonal p h sep size i k a) (nonorthogonal p h sep size k j b)

/-- Orbit under Gram-preserving permutations that fix the chosen anchor label. -/
def FixedOrbit (p : I → Fin 8 → ℝ) (a i j : I) : Prop :=
  ∃ f : Equiv.Perm I, f a = a ∧ f i = j ∧ ∀ x y, p (f x) ⬝ᵥ p (f y) = p x ⬝ᵥ p y

omit h sep size [Fintype I] in
/-- Compose two pairing-preserving permutations that each fix the same anchor. -/
private theorem join_fixed {a i j k : I} (l : FixedOrbit p a i j) (r : FixedOrbit p a j k) :
    FixedOrbit p a i k := by
  obtain ⟨f,fa,fi,fs⟩ := l
  obtain ⟨g,ga,gj,gs⟩ := r
  exact ⟨f.trans g,by simp [fa,ga],by simp [fi,gj],fun x y => (gs _ _).trans (fs x y)⟩

/-- Reflection with normal equal to the difference interchanges adjacent
roots, and fixes every third root that pairs equally with them. -/
private theorem acute_step (a i j : I) (level : p a ⬝ᵥ p i = p a ⬝ᵥ p j)
    (pos : 0 < p i ⬝ᵥ p j) : FixedOrbit p a i j := by
  by_cases ne : i = j
  · exact ⟨Equiv.refl I,rfl,ne,fun _ _ => rfl⟩
  have d : p i ⬝ᵥ p j = 1/2 := by
    rcases optimal_angles p h sep size i j ne with e | e | e | e <;> linarith
  -- The difference is perpendicular to the anchor because the two levels agree.
  obtain ⟨k,hk⟩ := optimal_reflection p h sep size j i
  have diff : p k = p i - p j := by
    rw [← hk,rootReflection,dotProduct_comm,d]
    norm_num
  obtain ⟨f,hf,sf⟩ := reflection_perm p h sep size k
  have inj := distinct_sites p h sep
  refine ⟨f,inj ?_,inj ?_,sf⟩
  · rw [← hf,rootReflection,diff,sub_dotProduct,dotProduct_comm (p i),
      dotProduct_comm (p j),level,sub_self,mul_zero,zero_smul,sub_zero]
  · rw [← hf,rootReflection,diff,sub_dotProduct,show p i ⬝ᵥ p i = 1 from h i,
      dotProduct_comm (p j),d]
    norm_num

/-- Negated reflection fixes the anchor and reverses its perpendicular
section. This also pairs the neighbors in each nonzero half-angle layer. -/
private theorem axial (a : I) :
    ∃ f : Equiv.Perm I, f a = a ∧ (∀ i, p (f i) = -rootReflection (p a) (p i)) ∧
      ∀ i j, p (f i) ⬝ᵥ p (f j) = p i ⬝ᵥ p j := by
  obtain ⟨g,hg,sg⟩ := reflection_perm p h sep size a
  choose t ht using optimal_antipodal p h sep size
  have e (i : I) : p (t (g i)) = -rootReflection (p a) (p i) := by rw [← ht,← hg]
  have st : Function.Injective t := by
    intro i j eq
    apply distinct_sites p h sep
    apply neg_injective
    rw [ht,ht,eq]
  refine ⟨g.trans (Equiv.ofBijective t ⟨st,Finite.surjective_of_injective st⟩),?_,e,?_⟩
  · apply distinct_sites p h sep
    change p (t (g a)) = p a
    rw [e,rootReflection,show p a ⬝ᵥ p a = 1 from h a,mul_one,two_smul,sub_add_eq_sub_sub,
      sub_self,zero_sub,neg_neg]
  · intro i j
    change p (t (g i)) ⬝ᵥ p (t (g j)) = _
    rw [← ht,← ht,neg_dotProduct,dotProduct_neg,neg_neg,sg]

/-- On a common level about an anchor, a direct step or an axial reversal followed by a step
suffices unless both pairings vanish. -/
private theorem fixed_step (a i j : I) (level : p a ⬝ᵥ p i = p a ⬝ᵥ p j)
    (nz : p i ⬝ᵥ p j ≠ 0 ∨ p a ⬝ᵥ p i ≠ 0) : FixedOrbit p a i j := by
  by_cases pos : 0 < p i ⬝ᵥ p j
  · exact acute_step p h sep size a i j level pos
  -- Reversing the perpendicular component keeps the same level and makes the new pairing
  -- positive.
  obtain ⟨f,fa,hf,sf⟩ := axial p h sep size a
  refine join_fixed p (j := f i) ⟨f,fa,rfl,sf⟩ (acute_step p h sep size a (f i) j ?_ ?_)
  · exact (show p a ⬝ᵥ p (f i) = p a ⬝ᵥ p i by simpa only [fa] using sf a i).trans level
  · rw [hf,neg_dotProduct,rootReflection,sub_dotProduct,smul_dotProduct,smul_eq_mul,← level]
    rcases nz with r | r
    · nlinarith [sq_nonneg (p a ⬝ᵥ p i),lt_of_le_of_ne (le_of_not_gt pos) r]
    · nlinarith [sq_pos_of_ne_zero r]

/-- In the 126-element equator, at most 60 + 60 points are excluded. -/
private theorem equator_bridge (a i j : I) (hi : p a ⬝ᵥ p i = 0) (hj : p a ⬝ᵥ p j = 0) :
    ∃ k, p a ⬝ᵥ p k = 0 ∧ p i ⬝ᵥ p k ≠ 0 ∧ p j ⬝ᵥ p k ≠ 0 := by
  classical
  let e := Finset.univ.filter fun k => p a ⬝ᵥ p k = 0
  let b (t : I) := Finset.univ.filter fun k => p a ⬝ᵥ p k = 0 ∧ p t ⬝ᵥ p k = 0
  have ce : e.card = 126 := (optimal_distribution p h sep size a).2.2.1
  have cb (t : I) (ht : p a ⬝ᵥ p t = 0) : (b t).card = 60 := by
    have w := optimal_common p h sep size a t
    norm_num [ht] at w
    change commonOrthogonal p a t = 60
    exact_mod_cast w
  by_contra! no
  -- If no intermediate point works, the two forbidden sets must cover the equator.
  have cover : e ⊆ b i ∪ b j := by
    intro k hk
    have a0 := (Finset.mem_filter.mp hk).2
    by_cases r : p i ⬝ᵥ p k = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a0,r⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a0,no k a0 r⟩)
  have d := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [ce,cb i hi,cb j hj] at d
  omega

/-- For an optimal code, Gram-preserving permutations fixing a label act transitively
on each level of the dot product with its direction. -/
theorem optimal_stabilizer (a i j : I) (level : p a ⬝ᵥ p i = p a ⬝ᵥ p j) :
    FixedOrbit p a i j := by
  by_cases ha : p a ⬝ᵥ p i = 0
  · have hb := level.symm.trans ha
    obtain ⟨k,hk,ik,jk⟩ := equator_bridge p h sep size a i j ha hb
    rw [dotProduct_comm] at jk
    exact join_fixed p (fixed_step p h sep size a i k (ha.trans hk.symm) (.inl ik))
      (fixed_step p h sep size a k j (hk.trans hb.symm) (.inl jk))
  · exact fixed_step p h sep size a i j level (.inr ha)

/-- A single dot product classifies all ordered pairs, including repeated labels. -/
theorem optimal_pair_orbits (a i b j : I) :
    p a ⬝ᵥ p i = p b ⬝ᵥ p j ↔ ∃ f : Equiv.Perm I, f a = b ∧ f i = j ∧
      ∀ x y, p (f x) ⬝ᵥ p (f y) = p x ⬝ᵥ p y := by
  constructor
  · intro pair
    -- First align the initial labels. Then keep the new first label fixed while aligning the
    -- second.
    obtain ⟨f,fa,sf⟩ := optimal_transitive p h sep size a b
    have level := (sf a i).trans pair
    rw [fa] at level
    obtain ⟨g,gb,gi,sg⟩ := optimal_stabilizer p h sep size b (f i) j level
    exact ⟨f.trans g,by simp [fa,gb],gi,fun x y => (sg _ _).trans (sf x y)⟩
  · rintro ⟨f,rfl,rfl,sf⟩
    exact (sf _ _).symm

end
end Synergetics.RationalTrig.Kissing

namespace Synergetics.Packing
open RationalTrig RationalTrig.Kissing
noncomputable section

/-- Labels at distance twice the radius from the given center. In a kissing arrangement
of positive radius these labels are its outer contact neighbors. -/
def contacts {n : ℕ} (u : Fin n → Space8) (r : ℝ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => dist (u i) (u j) = 2*r

/-- Subtract the central point and divide by the diameter to obtain a unit code and a
squared-distance formula. -/
private theorem normalized_data {c : Space8} {r : ℝ} (hr : 0 < r)
    {u : Fin 240 → Space8} (hh : Kisses c r u) :
    ∃ p : Fin 240 → Fin 8 → ℝ, (∀ i, q (p i) = 1) ∧
      (∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) ∧
      ∀ a b, dist (u a) (u b)^2 = (2*r)^2*(1+1-2*(p a ⬝ᵥ p b)) := by
  let p : Fin 240 → Fin 8 → ℝ := fun i j => (u i j-c j)/(2*r)
  have e : (fun i => fromCode c r (p i)) = u := by
    funext i
    ext j
    change c j+2*r*((u i j-c j)/(2*r)) = u i j
    rw [mul_div_cancel₀ _ (by positivity : 2*r ≠ 0)]
    ring
  obtain ⟨norm,sep⟩ := (fromCode_iff (c := c) hr p).mp (e.symm ▸ hh)
  have ds (a b : Fin 240) :
      dist (u a) (u b)^2 = (2*r)^2*(1+1-2*(p a ⬝ᵥ p b)) := by
    have z := fromCode_sq c r (p a) (p b)
    rw [show fromCode c r (p a) = u a from congrFun e a,
      show fromCode c r (p b) = u b from congrFun e b,norm,norm] at z
    exact z
  exact ⟨p,norm,sep,ds⟩

/-- For every optimal kissing configuration, the distance between two outer
centers is a complete invariant of ordered pairs under distance-preserving
permutations of the outer centers. -/
theorem optimal_contact_pairs {c : Space8} {r : ℝ} (hr : 0 < r)
    {u : Fin 240 → Space8} (hh : Kisses c r u) (a i b j : Fin 240) :
    dist (u a) (u i) = dist (u b) (u j) ↔
      ∃ f : Equiv.Perm (Fin 240), f a = b ∧ f i = j ∧
        ∀ x y, dist (u (f x)) (u (f y)) = dist (u x) (u y) := by
  obtain ⟨p,norm,sep,ds⟩ := normalized_data hr hh
  constructor
  · intro eq
    have sq := congrArg (fun z : ℝ => z^2) eq
    change dist (u a) (u i)^2 = dist (u b) (u j)^2 at sq
    rw [ds,ds] at sq
    have inner := mul_left_cancel₀ (by positivity : (2*r)^2 ≠ 0) sq
    obtain ⟨f,fa,fi,sf⟩ :=
      (optimal_pair_orbits p norm sep (Fintype.card_fin _) a i b j).mp (by linarith)
    refine ⟨f,fa,fi,fun x y => ?_⟩
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,ds,ds,sf]
  · rintro ⟨f,rfl,rfl,sf⟩
    exact (sf a i).symm

/-- The linear programming optimum forces a vertex-transitive contact graph.
The symmetry respects all distances, including those between non-neighbors.
Every outer ball touches 56 other outer balls. -/
theorem optimal_contact_graph {c : Space8} {r : ℝ} (hr : 0 < r)
    {u : Fin 240 → Space8} (hh : Kisses c r u) :
    (∀ i j, ∃ f : Equiv.Perm (Fin 240), f i = j ∧
       ∀ a b, dist (u (f a)) (u (f b)) = dist (u a) (u b)) ∧
    (∀ i, (contacts u r i).card = 56) := by
  obtain ⟨p,norm,sep,ds⟩ := normalized_data hr hh
  constructor
  · intro i j
    obtain ⟨f,hf,sf⟩ := optimal_transitive p norm sep (Fintype.card_fin _) i j
    refine ⟨f,hf,fun a b => ?_⟩
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,ds,ds,sf]
  · intro i
    -- At positive radius a contact between outer spheres corresponds to a normalized dot product
    -- of one half.
    have test (j : Fin 240) : dist (u i) (u j) = 2*r ↔ p i ⬝ᵥ p j = 1/2 := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ 2*r),ds]
      constructor
      · intro eq
        have v := mul_left_cancel₀ (by positivity : (2*r)^2 ≠ 0)
          (eq.trans (mul_one ((2*r)^2)).symm)
        linarith
      · intro eq
        rw [eq]
        ring
    simpa only [contacts,test,Kissing.multiplicity] using
      (optimal_distribution p norm sep (Fintype.card_fin _) i).2.2.2

/-- Sum of the degrees of the outer contact graph divided by two. -/
theorem outer_edge_count {c : Space8} {r : ℝ} (hr : 0 < r)
    {u : Fin 240 → Space8} (hh : Kisses c r u) :
    (∑ i, (contacts u r i).card) / 2 = 6720 := by
  simp [(optimal_contact_graph hr hh).2]

end
end Synergetics.Packing
