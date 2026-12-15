import Synergetics.Packing
import Mathlib.Data.Nat.Choose.Sum

/-!
# The E₈ packing in doubled integer coordinates

All eight coordinates have the same parity and their sum is a multiple
of four. Halving gives the usual integer and half-integer cosets of E₈.
The two families of minimal vectors are counted by their supports and
the subsets of coordinates carrying minus signs.
-/

set_option autoImplicit false
namespace Synergetics.Packing.E8

open Finset
noncomputable section

abbrev V := Fin 8 → ℤ
abbrev Positions := Finset (Fin 8)

def member (p : V) : Prop :=
  (∀ i, p i % 2 = p 0 % 2) ∧ 4 ∣ ∑ i, p i

theorem member_add {p q : V} (hp : member p) (hq : member q) : member (p+q) := by
  constructor
  · intro i
    have a := hp.1 i
    have b := hq.1 i
    simp only [Pi.add_apply]
    omega
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add hp.2 hq.2

theorem member_sub {p q : V} (hp : member p) (hq : member q) : member (p-q) := by
  constructor
  · intro i
    have a := hp.1 i
    have b := hq.1 i
    simp only [Pi.sub_apply]
    omega
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact dvd_sub hp.2 hq.2

def twice (x : V) : V := fun i => 2 * x i

theorem member_twice (x : V) : member (twice x) ↔ 2 ∣ ∑ i, x i := by
  simp only [member,twice, ← Finset.mul_sum]
  constructor
  · intro h
    omega
  · intro h
    exact ⟨fun i => by omega, by omega⟩

theorem norm_twice (x : V) : sqNorm (twice x) = 4 * sqNorm x := by
  unfold sqNorm twice
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem member_cases {p : V} (hp : member p) :
    (∃ x, p = twice x ∧ 2 ∣ ∑ i, x i) ∨ (∀ i, p i % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one (p 0) with h | h
  · let x : V := fun i => p i / 2
    have e : p = twice x := by
      ext i
      have := hp.1 i
      simp only [twice, x]
      omega
    exact Or.inl ⟨x,e,(member_twice _).mp (e ▸ hp)⟩
  · exact Or.inr (fun i => (hp.1 i).trans h)

private theorem odd_sq {a : ℤ} (ha : a % 2 = 1) : 1 ≤ a^2 := by
  have hn : a ≠ 0 := by omega
  have h := sq_pos_of_ne_zero hn
  omega

private theorem odd_sum {p : V} (hp : ∀ i, p i % 2 = 1) :
    8 ≤ sqNorm p ∧ (sqNorm p = 8 → ∀ i, p i = -1 ∨ p i = 1) := by
  have hs : (∑ _i : Fin 8, (1:ℤ)) = 8 := by simp
  have le := Finset.sum_le_sum (s := (univ : Positions))
    (f := fun _ => (1:ℤ)) (g := fun i => (p i)^2) (fun i _ => odd_sq (hp i))
  rw [hs] at le
  refine ⟨le,?_⟩
  intro he i
  have hi : (p i)^2 - 1 ≤ ∑ j, ((p j)^2 - 1) :=
    Finset.single_le_sum (f := fun j => (p j)^2-1)
      (fun j _ => sub_nonneg.mpr (odd_sq (hp j))) (mem_univ i)
  rw [Finset.sum_sub_distrib, hs] at hi
  unfold sqNorm at he
  have hv : (p i)^2 = 1 := by have := odd_sq (hp i); omega
  exact (sq_eq_one_iff.mp hv).symm

/-- A doubled vector has squared length at least eight. -/
theorem norm_minimum {p : V} (hp : member p) (hne : p ≠ 0) : 8 ≤ sqNorm p := by
  rcases member_cases hp with ⟨x,rfl,hx⟩ | ho
  · have hn : x ≠ 0 := by
      intro h
      apply hne
      ext i
      simp [twice,h]
    have h := even_sum_minimum x hx hn
    rw [norm_twice]
    omega
  · exact (odd_sum ho).1

/-- A positive sign at each position in s, reversed on the subset t. -/
def signed (s t : Positions) : V := fun i =>
  (if i ∈ s then 1 else 0) - 2*(if i ∈ t then 1 else 0)

def used (p : V) : Positions := univ.filter (fun i => p i ≠ 0)
def minus (p : V) : Positions := univ.filter (fun i => p i < 0)

private theorem ones (s : Positions) :
    (∑ i, if i ∈ s then (1:ℤ) else 0) = (s.card:ℤ) := by
  rw [sum_boole]
  simp

theorem signed_sum (s t : Positions) :
    (∑ i, signed s t i) = (s.card:ℤ) - 2*(t.card:ℤ) := by
  simp only [signed,Finset.sum_sub_distrib,← Finset.mul_sum,ones]

theorem signed_norm {s t : Positions} (h : t ⊆ s) : sqNorm (signed s t) = (s.card:ℤ) := by
  rw [sqNorm, ← ones]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : i ∈ t
  · norm_num [signed,ht,h ht]
  · by_cases hs : i ∈ s <;> norm_num [signed,hs,ht]

theorem recover_used {s t : Positions} (h : t ⊆ s) : used (signed s t) = s := by
  ext i
  by_cases ht : i ∈ t
  · norm_num [used,signed,ht,h ht]
  · by_cases hs : i ∈ s <;> norm_num [used,signed,hs,ht]

theorem recover_minus (s t : Positions) : minus (signed s t) = t := by
  ext i
  by_cases ht : i ∈ t <;> by_cases hs : i ∈ s <;> norm_num [minus,signed,ht,hs]

private theorem small_signed {p : V} (hp : ∀ i, p i = -1 ∨ p i = 0 ∨ p i = 1) :
    signed (used p) (minus p) = p := by
  ext i
  rcases hp i with hi|hi|hi <;> norm_num [signed,used,minus,hi]

private theorem minus_subset (p : V) : minus p ⊆ used p := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, ne_of_lt (mem_filter.mp hi).2⟩

private theorem small_even {p : V} (hp : sqNorm p = 2) :
    signed (used p) (minus p) = p ∧ (used p).card = 2 := by
  have he : signed (used p) (minus p) = p := by
    apply small_signed
    intro i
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
  have hs := signed_norm (minus_subset p)
  rw [he,hp] at hs
  exact ⟨he,by omega⟩

private theorem small_odd {p : V} (hp : ∀ i, p i = -1 ∨ p i = 1)
    (hs : 4 ∣ ∑ i, p i) :
    signed univ (minus p) = p ∧ 2 ∣ (minus p).card := by
  have he : signed univ (minus p) = p := by
    ext i
    rcases hp i with h|h <;> norm_num [signed,minus,h]
  have ht := signed_sum univ (minus p)
  rw [he] at ht
  simp only [card_univ,Fintype.card_fin] at ht
  exact ⟨he,by omega⟩

/-- Choose two active positions and then a subset of them to negate. -/
abbrev Label := (_ : Positions) × Positions

def evenLabels : Finset Label := (univ.powersetCard 2).sigma fun s : Positions => s.powerset

def evenVector (u : Label) : V := twice (signed u.1 u.2)

def evenRoots : Finset V := evenLabels.image evenVector

/-- Half-integral vectors after rescaling. The negative signs have even count. -/
def oddLabels : Finset Positions := (univ : Positions).powerset.filter fun s => 2 ∣ s.card

def oddRoots : Finset V := oddLabels.image (signed univ)

def roots : Finset V := evenRoots ∪ oddRoots

private theorem label_iff (u : Label) :
    u ∈ evenLabels ↔ u.1.card = 2 ∧ u.2 ⊆ u.1 := by
  simp [evenLabels,mem_powersetCard]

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
    have ha := congrArg used h
    have hb := congrArg minus h
    rw [recover_used ((label_iff u).mp hu).2,recover_used ((label_iff v).mp hv).2] at ha
    rw [recover_minus,recover_minus] at hb
    exact Sigma.ext ha (heq_of_eq hb)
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
  rw [oddRoots, card_image_of_injective _ hinj, oddLabels, card_filter]
  rw [sum_powerset_apply_card (fun j => if 2 ∣ j then (1:ℕ) else 0),
    card_univ, Fintype.card_fin]
  decide

theorem even_valid {p : V} (h : p ∈ evenRoots) :
    member p ∧ sqNorm p = 8 ∧ p 0 % 2 = 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨hs,ht⟩ := (label_iff u).mp hu
  unfold evenVector
  rw [member_twice,signed_sum,norm_twice,signed_norm ht,hs]
  unfold twice
  omega

theorem odd_valid {p : V} (h : p ∈ oddRoots) :
    member p ∧ sqNorm p = 8 ∧ p 0 % 2 = 1 := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  have hd := (mem_filter.mp hs).2
  have ho (i : Fin 8) : signed univ s i % 2 = 1 := by
    by_cases h : i ∈ s <;> norm_num [signed,h]
  refine ⟨⟨fun i => (ho i).trans (ho 0).symm,?_⟩,?_,ho 0⟩
  · rw [signed_sum,card_univ,Fintype.card_fin]
    omega
  · rw [signed_norm (subset_univ s), card_univ, Fintype.card_fin]
    norm_num

theorem root_iff (p : V) : p ∈ roots ↔ member p ∧ sqNorm p = 8 := by
  rw [roots,mem_union]
  constructor
  · rintro (he|ho)
    · exact ⟨(even_valid he).1,(even_valid he).2.1⟩
    · exact ⟨(odd_valid ho).1,(odd_valid ho).2.1⟩
  rintro ⟨hm,hp⟩
  rcases member_cases hm with ⟨x,rfl,_⟩ | ho
  · left
    rw [norm_twice] at hp
    obtain ⟨he,hc⟩ := small_even (p := x) (by omega)
    let u : Label := ⟨used x,minus x⟩
    exact mem_image.mpr ⟨u,(label_iff u).mpr ⟨hc,minus_subset x⟩,congrArg twice he⟩
  · right
    obtain ⟨he,hc⟩ := small_odd ((odd_sum ho).2 hp) hm.2
    exact mem_image.mpr ⟨minus p,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hc⟩,he⟩

theorem roots_count : roots.card = 240 := by
  have hd : Disjoint evenRoots oddRoots := by
    rw [Finset.disjoint_left]
    intro p he ho
    have h := (even_valid he).2.2
    have g := (odd_valid ho).2.2
    omega
  rw [roots, card_union_of_disjoint hd, even_count, odd_count]

theorem minimal_count : {p : V | member p ∧ sqNorm p = 8}.ncard = 240 := by
  have h : {p : V | member p ∧ sqNorm p = 8} = (↑roots : Set V) :=
    Set.ext fun p => (root_iff p).symm
  rw [h,Set.ncard_coe_finset,roots_count]

/-- Return to the usual, undoubled E₈ coordinates. -/
def location (p : V) : EuclideanSpace ℝ (Fin 8) := (1/2 : ℝ) • center p

theorem location_dist (p q : V) :
    dist (location p) (location q) = Real.sqrt (sqNorm (q-p) : ℝ) / 2 := by
  rw [location,location,dist_smul₀,center_dist,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  ring

theorem minimum {p q : V} (hp : member p) (hq : member q) (hne : p ≠ q) :
    Real.sqrt 2 ≤ dist (location p) (location q) := by
  have h : (8:ℝ) ≤ (sqNorm (q-p) : ℝ) := by
    exact_mod_cast norm_minimum (member_sub hq hp) (sub_ne_zero.mpr (Ne.symm hne))
  rw [location_dist, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    Real.le_sqrt (by positivity) (by linarith)]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem packing {p q : V} (hp : member p) (hq : member q) (hne : p ≠ q) :
    Disjoint (Metric.ball (location p) radius) (Metric.ball (location q) radius) := by
  apply Metric.ball_disjoint_ball
  rw [radius, add_halves]
  exact minimum hp hq hne

theorem contact_iff {p : V} (hp : member p) (q : V) :
    member q ∧ dist (location p) (location q) = 2*radius ↔ q-p ∈ roots := by
  have hs : Real.sqrt 8 / 2 = 2*radius := by
    rw [radius, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [location_dist,← hs,div_left_inj' (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_inj (by exact_mod_cast sqNorm_nonneg (q-p)) (by norm_num), root_iff]
  norm_cast
  exact and_congr_left fun _ => ⟨fun h => member_sub h hp,
    fun h => by simpa using member_add h hp⟩

/-- Exactly 240 contacts at every occupied E₈ site. -/
theorem contacts {p : V} (hp : member p) :
    {q : V | member q ∧ dist (location p) (location q) = 2*radius}.ncard = 240 := by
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
