import Synergetics.Packing
import Mathlib.Data.Nat.Choose.Sum

/-!
# The E₈ packing in doubled integer coordinates

All eight coordinates have the same parity and their sum is a multiple
of four. Halving gives the usual integer and half-integer cosets of E₈.
The two families of minimal vectors are counted by their supports and
the subsets of coordinates carrying minus signs.

The factor of two serves only to store integer coordinates.
The map `location` divides by two, so `minimum` gives the square
root of two for the distance bound in [Viazovska2017], section 1.
Here the radius is half that distance.

For one family choose two positions and either sign at each. For
the other, choose an even set of minus signs among eight positions.
See [Cohn2010], p. 2426. The converse in `root_iff` checks that
these exhaust the minimal displacements. Translating the list to
each center gives `contacts`. The result counts neighbors in this
packing. Optimality among other packings is a separate question.

References
[Viazovska2017] Maryna Viazovska.
The sphere packing problem in dimension 8.
Annals of Mathematics 185, 991-1015, 2017. doi:10.4007/annals.2017.185.3.7

[Cohn2010] Henry Cohn.
Order and disorder in energy minimization.
Proceedings of the International Congress of Mathematicians, Hyderabad IV, 2416-2443, 2010.
doi:10.1142/9789814324359_0152
-/

set_option autoImplicit false
namespace Synergetics.Packing.E8

open Finset
noncomputable section

/-- Eight integer coordinates, each stored at twice its geometric value. -/
abbrev V := Fin 8 → ℤ
/-- A finite subset of the eight coordinate indices. -/
abbrev Positions := Finset (Fin 8)

/-- All coordinates have a common parity and their sum is divisible by four. -/
def member (p : V) : Prop :=
  (∀ i, p i % 2 = p 0 % 2) ∧ 4 ∣ ∑ i, p i

/-- Adding two members preserves both congruences. -/
theorem member_add {p q : V} (hp : member p) (hq : member q) : member (p+q) := by
  constructor
  · intro i
    have a := hp.1 i
    have b := hq.1 i
    simp only [Pi.add_apply]
    omega
  -- The sum condition follows from divisibility of the two original sums.
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add hp.2 hq.2

/-- Differences of members satisfy the same congruences. -/
theorem member_sub {p q : V} (hp : member p) (hq : member q) : member (p-q) := by
  constructor
  · intro i
    have a := hp.1 i
    have b := hq.1 i
    simp only [Pi.sub_apply]
    omega
  -- Subtract the sums after checking the coordinate parities.
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact dvd_sub hp.2 hq.2

/-- Multiply all entries of an integer vector by two. -/
def twice (x : V) : V := fun i => 2 * x i

/-- A doubled vector belongs precisely when the original sum is even. -/
theorem member_twice (x : V) : member (twice x) ↔ 2 ∣ ∑ i, x i := by
  simp only [member,twice, ← Finset.mul_sum]
  constructor
  · intro h
    omega
  · intro h
    exact ⟨fun i => by omega, by omega⟩

/-- Doubling all coordinates quadruples squared length. -/
theorem norm_twice (x : V) : sqNorm (twice x) = 4 * sqNorm x := by
  unfold sqNorm twice
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Each member doubles an even-sum vector or has eight odd coordinates. -/
theorem member_cases {p : V} (hp : member p) :
    (∃ x, p = twice x ∧ 2 ∣ ∑ i, x i) ∨ (∀ i, p i % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one (p 0) with h | h
  -- In the even case division by two recovers all coordinates exactly.
  · let x : V := fun i => p i / 2
    have e : p = twice x := by
      ext i
      have := hp.1 i
      simp only [twice, x]
      omega
    exact Or.inl ⟨x,e,(member_twice _).mp (e ▸ hp)⟩
  · exact Or.inr (fun i => (hp.1 i).trans h)

/-- An odd integer contributes at least one to squared length. -/
private theorem odd_sq {a : ℤ} (ha : a % 2 = 1) : 1 ≤ a^2 := by
  have hn : a ≠ 0 := by omega
  have h := sq_pos_of_ne_zero hn
  omega

/-- Eight odd coordinates contribute at least eight, with equality requiring eight signs. -/
private theorem odd_sum {p : V} (hp : ∀ i, p i % 2 = 1) :
    8 ≤ sqNorm p ∧ (sqNorm p = 8 → ∀ i, p i = -1 ∨ p i = 1) := by
  have hs : (∑ _i : Fin 8, (1:ℤ)) = 8 := by simp
  have le := Finset.sum_le_sum (s := (univ : Positions))
    (f := fun _ => (1:ℤ)) (g := fun i => (p i)^2) (fun i _ => odd_sq (hp i))
  rw [hs] at le
  refine ⟨le,?_⟩
  intro he i
  -- Each square's excess over one is bounded by the total excess, which is zero.
  have hi : (p i)^2 - 1 ≤ ∑ j, ((p j)^2 - 1) :=
    Finset.single_le_sum (f := fun j => (p j)^2-1)
      (fun j _ => sub_nonneg.mpr (odd_sq (hp j))) (mem_univ i)
  rw [Finset.sum_sub_distrib, hs] at hi
  unfold sqNorm at he
  have hv : (p i)^2 = 1 := by have := odd_sq (hp i); omega
  exact (sq_eq_one_iff.mp hv).symm

/-- In the stored coordinates every nonzero member has squared length at least eight. -/
theorem norm_minimum {p : V} (hp : member p) (hne : p ≠ 0) : 8 ≤ sqNorm p := by
  rcases member_cases hp with ⟨x,rfl,hx⟩ | ho
  · have hn : x ≠ 0 := by
      intro h
      apply hne
      ext i
      simp [twice,h]
    -- Apply the even-sum bound before restoring the factor four.
    have h := even_sum_minimum x hx hn
    rw [norm_twice]
    omega
  · exact (odd_sum ho).1

/-- Subtract twice the indicator of t from the indicator of s. When t is contained in s
this reverses signs at the positions in t. -/
def signed (s t : Positions) : V := fun i =>
  (if i ∈ s then 1 else 0) - 2*(if i ∈ t then 1 else 0)

/-- The set of nonzero positions. -/
def used (p : V) : Positions := univ.filter (fun i => p i ≠ 0)
/-- The set of positions with negative values. -/
def minus (p : V) : Positions := univ.filter (fun i => p i < 0)

/-- The sum of the indicator equals the size of its support. -/
private theorem ones (s : Positions) :
    (∑ i, if i ∈ s then (1:ℤ) else 0) = (s.card:ℤ) := by
  rw [sum_boole]
  simp

/-- The signed sum subtracts twice the number of selected minus signs from the initial total. -/
theorem signed_sum (s t : Positions) :
    (∑ i, signed s t i) = (s.card:ℤ) - 2*(t.card:ℤ) := by
  simp only [signed,Finset.sum_sub_distrib,← Finset.mul_sum,ones]

/-- Reversing signs within the support keeps squared length equal to its size. -/
theorem signed_norm {s t : Positions} (h : t ⊆ s) : sqNorm (signed s t) = (s.card:ℤ) := by
  rw [sqNorm, ← ones]
  apply Finset.sum_congr rfl
  intro i _
  -- At a minus sign the support indicator must equal one.
  by_cases ht : i ∈ t
  · norm_num [signed,ht,h ht]
  · by_cases hs : i ∈ s <;> norm_num [signed,hs,ht]

/-- If all sign changes lie inside the support, the nonzero entries recover that support. -/
theorem recover_used {s t : Positions} (h : t ⊆ s) : used (signed s t) = s := by
  ext i
  by_cases ht : i ∈ t
  · norm_num [used,signed,ht,h ht]
  · by_cases hs : i ∈ s <;> norm_num [used,signed,hs,ht]

/-- The negative positions recover the second label even without containment. -/
theorem recover_minus (s t : Positions) : minus (signed s t) = t := by
  ext i
  by_cases ht : i ∈ t <;> by_cases hs : i ∈ s <;> norm_num [minus,signed,ht,hs]

/-- Entries in the range from minus one to one are recovered from support and signs. -/
private theorem small_signed {p : V} (hp : ∀ i, p i = -1 ∨ p i = 0 ∨ p i = 1) :
    signed (used p) (minus p) = p := by
  ext i
  rcases hp i with hi|hi|hi <;> norm_num [signed,used,minus,hi]

/-- A negative entry is nonzero. -/
private theorem minus_subset (p : V) : minus p ⊆ used p := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, ne_of_lt (mem_filter.mp hi).2⟩

/-- An integer vector of squared length two is signed on exactly two positions. -/
private theorem small_even {p : V} (hp : sqNorm p = 2) :
    signed (used p) (minus p) = p ∧ (used p).card = 2 := by
  have he : signed (used p) (minus p) = p := by
    apply small_signed
    intro i
    -- A coordinate with absolute value at least two would exceed the entire squared length.
    have hi := coordinate_le p i
    rw [hp] at hi
    have lo : -1 ≤ p i := by
      by_contra! h
      have : p i ≤ -2 := by omega
      nlinarith
    have up : p i ≤ 1 := by
      by_contra! h
      have : 2 ≤ p i := by omega
      nlinarith
    omega
  -- The support size now follows by computing the squared length again.
  have hs := signed_norm (minus_subset p)
  rw [he,hp] at hs
  exact ⟨he,by omega⟩

/-- For eight signs, a sum divisible by four forces an even number of negative positions. -/
private theorem small_odd {p : V} (hp : ∀ i, p i = -1 ∨ p i = 1)
    (hs : 4 ∣ ∑ i, p i) :
    signed univ (minus p) = p ∧ 2 ∣ (minus p).card := by
  have he : signed univ (minus p) = p := by
    ext i
    rcases hp i with h|h <;> norm_num [signed,minus,h]
  -- Eight minus twice the negative count is divisible by four.
  have ht := signed_sum univ (minus p)
  rw [he] at ht
  simp only [card_univ,Fintype.card_fin] at ht
  exact ⟨he,by omega⟩

/-- A pair of position sets for support and minus signs. The size and containment
conditions are imposed in `evenLabels`. -/
abbrev Label := (_ : Positions) × Positions

/-- Choose two positions and any subset of those positions to negate. -/
def evenLabels : Finset Label := (univ.powersetCard 2).sigma fun s : Positions => s.powerset

/-- Double the signed vector specified by the two label sets. -/
def evenVector (u : Label) : V := twice (signed u.1 u.2)

/-- The integral family in doubled coordinates. -/
def evenRoots : Finset V := evenLabels.image evenVector

/-- Sets of negative positions of even cardinality. -/
def oddLabels : Finset Positions := (univ : Positions).powerset.filter fun s => 2 ∣ s.card

/-- The half-integral family in doubled coordinates. -/
def oddRoots : Finset V := oddLabels.image (signed univ)

/-- Collect all candidates for shortest nonzero displacement. -/
def roots : Finset V := evenRoots ∪ oddRoots

/-- A valid even label gives a support of size two and minus signs within that support. -/
private theorem label_iff (u : Label) :
    u ∈ evenLabels ↔ u.1.card = 2 ∧ u.2 ⊆ u.1 := by
  simp [evenLabels,mem_powersetCard]

/-- The doubled vector determines every original coordinate. -/
private theorem twice_inj : Function.Injective twice := by
  intro p q he
  ext i
  have h := congrFun he i
  simp only [twice] at h
  omega

/-- There are binomial(8,2) ways to choose a support and four sign choices. -/
theorem even_count : evenRoots.card = 112 := by
  have hinj : Set.InjOn evenVector (↑evenLabels : Set Label) := by
    intro u hu v hv he
    have h : signed u.1 u.2 = signed v.1 v.2 := twice_inj he
    -- Recover both label sets from the common vector before counting labels.
    have ha := congrArg used h
    have hb := congrArg minus h
    rw [recover_used ((label_iff u).mp hu).2,recover_used ((label_iff v).mp hv).2] at ha
    rw [recover_minus,recover_minus] at hb
    exact Sigma.ext ha (heq_of_eq hb)
  -- Each support of size two admits four choices of signs.
  rw [evenRoots, card_image_of_injOn hinj, evenLabels, card_sigma]
  rw [sum_const_nat (m := 4) (fun s hs => by
    rw [card_powerset,(mem_powersetCard.mp hs).2]; decide)]
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  decide

/-- The count is the sum of binomial coefficients with even lower index.
Only nine terms are evaluated in the final arithmetic step. -/
theorem odd_count : oddRoots.card = 128 := by
  have hinj : Function.Injective (signed univ) := by
    intro s t h
    have e := congrArg minus h
    rwa [recover_minus,recover_minus] at e
  -- Sum binomial coefficients over even subset sizes.
  rw [oddRoots, card_image_of_injective _ hinj, oddLabels, card_filter]
  rw [sum_powerset_apply_card (fun j => if 2 ∣ j then (1:ℕ) else 0),
    card_univ, Fintype.card_fin]
  decide

/-- Every vector in the first family is a member of squared length eight with even first entry. -/
theorem even_valid {p : V} (h : p ∈ evenRoots) :
    member p ∧ sqNorm p = 8 ∧ p 0 % 2 = 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨hs,ht⟩ := (label_iff u).mp hu
  unfold evenVector
  -- The two chosen positions account for the whole squared length.
  rw [member_twice,signed_sum,norm_twice,signed_norm ht,hs]
  unfold twice
  omega

/-- Every vector in the second family is a member of squared length eight with odd first entry. -/
theorem odd_valid {p : V} (h : p ∈ oddRoots) :
    member p ∧ sqNorm p = 8 ∧ p 0 % 2 = 1 := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  have hd := (mem_filter.mp hs).2
  have ho (i : Fin 8) : signed univ s i % 2 = 1 := by
    by_cases h : i ∈ s <;> norm_num [signed,h]
  refine ⟨⟨fun i => (ho i).trans (ho 0).symm,?_⟩,?_,ho 0⟩
  -- The parity of the number of sign changes supplies divisibility by four.
  · rw [signed_sum,card_univ,Fintype.card_fin]
    omega
  · rw [signed_norm (subset_univ s), card_univ, Fintype.card_fin]
    norm_num

/-- The two families exhaust exactly the members at squared length eight. -/
theorem root_iff (p : V) : p ∈ roots ↔ member p ∧ sqNorm p = 8 := by
  rw [roots,mem_union]
  constructor
  · rintro (he|ho)
    · exact ⟨(even_valid he).1,(even_valid he).2.1⟩
    · exact ⟨(odd_valid ho).1,(odd_valid ho).2.1⟩
  rintro ⟨hm,hp⟩
  -- Conversely recover the support and signs in each parity class.
  rcases member_cases hm with ⟨x,rfl,_⟩ | ho
  · left
    rw [norm_twice] at hp
    obtain ⟨he,hc⟩ := small_even (p := x) (by omega)
    let u : Label := ⟨used x,minus x⟩
    exact mem_image.mpr ⟨u,(label_iff u).mpr ⟨hc,minus_subset x⟩,congrArg twice he⟩
  · right
    obtain ⟨he,hc⟩ := small_odd ((odd_sum ho).2 hp) hm.2
    exact mem_image.mpr ⟨minus p,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hc⟩,he⟩

/-- The two disjoint lists give 240 shortest displacement vectors. -/
theorem roots_count : roots.card = 240 := by
  -- Inspect the first coordinate to rule out a common root.
  have hd : Disjoint evenRoots oddRoots := by
    rw [Finset.disjoint_left]
    intro p he ho
    have h := (even_valid he).2.2
    have g := (odd_valid ho).2.2
    omega
  rw [roots, card_union_of_disjoint hd, even_count, odd_count]

/-- Count the full set defined by the membership and length conditions. -/
theorem minimal_count : {p : V | member p ∧ sqNorm p = 8}.ncard = 240 := by
  have h : {p : V | member p ∧ sqNorm p = 8} = (↑roots : Set V) :=
    Set.ext fun p => (root_iff p).symm
  rw [h,Set.ncard_coe_finset,roots_count]

/-- Return to the usual, undoubled E₈ coordinates. -/
def location (p : V) : EuclideanSpace ℝ (Fin 8) := (1/2 : ℝ) • center p

/-- Geometric distance is half the length of the stored coordinate difference. -/
theorem location_dist (p q : V) :
    dist (location p) (location q) = Real.sqrt (sqNorm (q-p) : ℝ) / 2 := by
  rw [location,location,dist_smul₀,center_dist,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  ring

/-- Distinct members are separated by at least the square root of two after rescaling. -/
theorem minimum {p q : V} (hp : member p) (hq : member q) (hne : p ≠ q) :
    Real.sqrt 2 ≤ dist (location p) (location q) := by
  have h : (8:ℝ) ≤ (sqNorm (q-p) : ℝ) := by
    exact_mod_cast norm_minimum (member_sub hq hp) (sub_ne_zero.mpr (Ne.symm hne))
  -- Compare squared nonnegative lengths after accounting for the factor two.
  rw [location_dist, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    Real.le_sqrt (by positivity) (by linarith)]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

/-- Open balls about distinct centers with half the minimum distance as radius are disjoint. -/
theorem packing {p q : V} (hp : member p) (hq : member q) (hne : p ≠ q) :
    Disjoint (Metric.ball (location p) radius) (Metric.ball (location q) radius) := by
  apply Metric.ball_disjoint_ball
  rw [radius, add_halves]
  exact minimum hp hq hne

/-- From a member, reaching a member at touching distance is equivalent to taking a root step. -/
theorem contact_iff {p : V} (hp : member p) (q : V) :
    member q ∧ dist (location p) (location q) = 2*radius ↔ q-p ∈ roots := by
  have hs : Real.sqrt 8 / 2 = 2*radius := by
    rw [radius, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  -- Convert the distance back into a statement about the stored squared length.
  rw [location_dist,← hs,div_left_inj' (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_inj (by exact_mod_cast sqNorm_nonneg (q-p)) (by norm_num), root_iff]
  norm_cast
  exact and_congr_left fun _ => ⟨fun h => member_sub h hp,
    fun h => by simpa using member_add h hp⟩

/-- Exactly 240 contacts at every occupied E₈ site. -/
theorem contacts {p : V} (hp : member p) :
    {q : V | member q ∧ dist (location p) (location q) = 2*radius}.ncard = 240 := by
  -- Express the contact set as the image of the entire root list under translation.
  have h : {q : V | member q ∧ dist (location p) (location q) = 2*radius} =
      (fun z => z + p) '' (↑roots : Set V) := by
    ext q
    rw [Set.mem_setOf_eq,contact_iff hp q]
    constructor
    · exact fun hq => ⟨q-p,hq,sub_add_cancel _ _⟩
    rintro ⟨z,hz,rfl⟩
    simpa using hz
  rw [h,Set.ncard_image_of_injective _ (fun _ _ he => add_right_cancel he),
    Set.ncard_coe_finset,roots_count]

end
end Synergetics.Packing.E8
