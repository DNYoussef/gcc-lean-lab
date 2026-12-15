import GrossmanKatz
import Mathlib.Analysis.Real.Hyperreal

/-!
# Robinson's infinitesimal calculus in generated coordinates

Mathlib's `Hyperreal` is the ultrapower over a fixed free ultrafilter on the
natural numbers. Limits at real points can be characterized by this model
because the domain filters have countable bases. We prove both directions
of the limit and derivative tests. The standard-part predicate carries a
finiteness witness. Asking only for a value of the total function `st`
would incorrectly admit infinite quotients when the candidate slope is zero.

All arithmetic on hyperreals below is ordinary field arithmetic on decoded
coordinates. In geometric coordinates an increment h shifts a point by a
multiplicative factor exp(h). The integral results work for every infinite
hypernatural resolution, represented here by a sequence of natural numbers.
-/

noncomputable section
open Filter Topology Set Hyperreal

namespace GK.Nonstandard

/-- Natural extension of a function to the fixed ultrapower. -/
def extend (f : ℝ → ℝ) (x : ℝ*) : ℝ* := Germ.map f x

@[simp] theorem extend_seq (f : ℝ → ℝ) (u : ℕ → ℝ) :
    extend f (ofSeq u) = ofSeq (fun n => f (u n)) := rfl

@[simp] theorem extend_real (f : ℝ → ℝ) (x : ℝ) :
    extend f x = (f x : ℝ*) := rfl

theorem extend_comp (f g : ℝ → ℝ) (x : ℝ*) :
    extend (g ∘ f) x = extend g (extend f x) := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective x
  rfl

theorem seq_ne_iff (u : ℕ → ℝ) (x : ℝ) :
    ofSeq u ≠ (x : ℝ*) ↔ ∀ᶠ n in hyperfilter ℕ, u n ≠ x := by
  have he : ofSeq u = (x : ℝ*) ↔ ∀ᶠ n in hyperfilter ℕ, u n = x :=
    Germ.coe_eq (g := fun _ => x)
  rw [← Ultrafilter.frequently_iff_eventually, Ne, he, Filter.Frequently]
  simp only [not_not]

/-- Sequential ultrapower detection of failure of convergence. -/
theorem tendsto_iff_ultra {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ} {b : ℝ} :
    Tendsto f l (𝓝 b) ↔
      ∀ u : ℕ → ι, Tendsto u (hyperfilter ℕ) l → IsSt (ofSeq (f ∘ u)) b := by
  constructor
  · exact fun h _ hu => isSt_ofSeq_iff_tendsto.mpr (h.comp hu)
  · intro h
    by_contra h'
    obtain ⟨s,hs,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h'
    obtain ⟨u,hu,hn⟩ := exists_seq_forall_of_frequently hfreq
    have ht := isSt_ofSeq_iff_tendsto.mp (h u (hu.mono_left Nat.hyperfilter_le_atTop))
    obtain ⟨n,hm⟩ := (ht.eventually (eventually_mem_set.mpr hs)).exists
    exact hn n hm

theorem continuousAt_iff {f : ℝ → ℝ} {x : ℝ} :
    ContinuousAt f x ↔ ∀ y : ℝ*, IsSt y x → IsSt (extend f y) (f x) := by
  rw [ContinuousAt, tendsto_iff_ultra]
  constructor
  · intro h y hy
    obtain ⟨u,rfl⟩ := ofSeq_surjective y
    exact h u (isSt_ofSeq_iff_tendsto.mp hy)
  · exact fun h u hu => h (ofSeq u) (isSt_ofSeq_iff_tendsto.mpr hu)

/-- A punctured limit tests all distinct points infinitely close to x. -/
theorem punctured_iff {f : ℝ → ℝ} {x b : ℝ} :
    Tendsto f (𝓝[≠] x) (𝓝 b) ↔
      ∀ y : ℝ*, IsSt y x → y ≠ ↑x → IsSt (extend f y) b := by
  rw [tendsto_iff_ultra]
  constructor
  · intro h y hy hne
    obtain ⟨u,rfl⟩ := ofSeq_surjective y
    exact h u (tendsto_nhdsWithin_iff.mpr ⟨isSt_ofSeq_iff_tendsto.mp hy,
      (seq_ne_iff u x).mp hne⟩)
  · intro h u hu
    obtain ⟨hx,hn⟩ := tendsto_nhdsWithin_iff.mp hu
    exact h (ofSeq u) (isSt_ofSeq_iff_tendsto.mpr hx) ((seq_ne_iff u x).mpr hn)

/-- Ordinary difference quotient evaluated in the hyperreal field. -/
def quotient (f : ℝ → ℝ) (x : ℝ) (h : ℝ*) : ℝ* :=
  (extend f ((x : ℝ*) + h) - (f x : ℝ*)) / h

theorem quotient_eq_extend (f : ℝ → ℝ) (x : ℝ) (h : ℝ*) :
    quotient f x h = extend (fun t => (f (x+t) - f x) / t) h := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective h
  rfl

theorem hasDerivAt_iff {f : ℝ → ℝ} {x d : ℝ} :
    HasDerivAt f d x ↔ ∀ h : ℝ*, Infinitesimal h → h ≠ 0 → IsSt (quotient f x h) d := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  rw [punctured_iff]
  simp only [quotient_eq_extend, Infinitesimal, Hyperreal.coe_zero]

theorem square_quotient (x : ℝ) {h : ℝ*} (hne : h ≠ 0) :
    quotient (fun t => t^2) x h = 2 * (x : ℝ*) + h := by
  have hsq (z : ℝ*) : extend (fun t => t^2) z = z^2 := by
    obtain ⟨u,rfl⟩ := ofSeq_surjective z
    simp only [sq]
    rfl
  rw [quotient, hsq, sq x, Hyperreal.coe_mul, div_eq_iff hne]
  ring

/-- An actual differentiation proof using algebra in the ultrapower. -/
theorem square_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
  apply hasDerivAt_iff.mpr
  intro h hi hn
  rw [square_quotient x hn]
  have hh := (isSt_refl_real (2*x)).add (show IsSt h 0 from hi)
  simpa using hh

variable {A B C : Type*} {α : Scale A} {β : Scale B} {γ : Scale C}
  {f : A → B} {a b : A} {d : B}

theorem contAt_iff : ContAt α β f a ↔
    ∀ y : ℝ*, IsSt y (α.symm a) → IsSt (extend (coord α β f) y) (β.symm (f a)) := by
  rw [ContAt, continuousAt_iff, coord_symm]

theorem tendsTo_iff : TendsTo α β f a d ↔
    ∀ y : ℝ*, IsSt y (α.symm a) → y ≠ ↑(α.symm a) →
      IsSt (extend (coord α β f) y) (β.symm d) := punctured_iff

/-- The increment and the slope both live in real coordinates. -/
def HasSlope (α : Scale A) (β : Scale B) (f : A → B) (d : B) (a : A) : Prop :=
  ∀ h : ℝ*, Infinitesimal h → h ≠ 0 →
    IsSt (quotient (coord α β f) (α.symm a) h) (β.symm d)

theorem hasD_iff : GK.HasD α β f d a ↔ HasSlope α β f d a := hasDerivAt_iff

theorem HasSlope.comp {g : B → C} {e : C} (hg : HasSlope β γ g e (f a))
    (hf : HasSlope α β f d a) :
    HasSlope α γ (g ∘ f) (GK.mul γ e (GK.convert β γ d)) a :=
  hasD_iff.mp ((hasD_iff.mpr hg).comp (hasD_iff.mpr hf))

theorem HasSlope.value (hf : HasSlope α β f d a) {h : ℝ*}
    (hi : Infinitesimal h) (hn : h ≠ 0) :
    β (st (quotient (coord α β f) (α.symm a) h)) = d := by
  rw [(hf h hi hn).st_eq, Equiv.apply_symm_apply]

theorem D_at_epsilon (hf : DiffAt α β f a) :
    β (st (quotient (coord α β f) (α.symm a) Hyperreal.epsilon)) = D α β f a :=
  (hasD_iff.mp hf.hasD).value infinitesimal_epsilon epsilon_ne_zero

theorem bigeometric_slope {F : ℝ → GK.Pos} {x : GK.Pos} {s : ℝ}
    (hf : HasDerivAt (fun t => (F t).val) s x.val)
    {h : ℝ*} (hi : Infinitesimal h) (hn : h ≠ 0) :
    IsSt (quotient (coord geometric geometric (onPos F)) (Real.log x.val) h)
      (x.val * s / (F x.val).val) := by
  have hq := hasD_iff.mp (hasD_bigeometric hf) h hi hn
  rwa [Equiv.symm_apply_apply] at hq

/-- A hypernatural index N is infinite if it exceeds every standard natural number. -/
def InfiniteIndex (N : ℕ → ℕ) : Prop := Tendsto N (hyperfilter ℕ) atTop

theorem infiniteIndex_id : InfiniteIndex id :=
  tendsto_id.mono_left Nat.hyperfilter_le_atTop

theorem infiniteIndex_iff {N : ℕ → ℕ} :
    InfiniteIndex N ↔ InfinitePos (ofSeq (fun n => (N n : ℝ))) := by
  constructor
  · intro h r
    obtain ⟨k,hk⟩ := exists_nat_gt r
    apply ofSeq_lt_ofSeq.mpr
    exact (h.eventually (eventually_ge_atTop k)).mono fun n hn =>
      hk.trans_le (Nat.cast_le.mpr hn)
  · intro h
    apply tendsto_atTop.mpr
    intro k
    have ht : ∀ᶠ n in hyperfilter ℕ, (k:ℝ) < N n := ofSeq_lt_ofSeq.mp (h k)
    exact ht.mono fun n hn => (Nat.cast_lt.mp hn).le

theorem hyperfinite_integral (hab : GK.lt α a b)
    (hc : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    {N : ℕ → ℕ} (hN : InfiniteIndex N) :
    IsSt (ofSeq (fun i => β.symm (Partitions.starSum α β f a b (N i))))
      (β.symm (integral α β f a b)) :=
  isSt_ofSeq_iff_tendsto.mpr ((Partitions.tendsto_integral α β f a b hab hc).comp hN)

theorem hyperfinite_average (hab : GK.lt α a b)
    (hc : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    {N : ℕ → ℕ} (hN : InfiniteIndex N) :
    IsSt (ofSeq (fun i => β.symm (Partitions.starMean α β f a b (N i))))
      (β.symm (average α β f a b)) :=
  isSt_ofSeq_iff_tendsto.mpr ((Partitions.tendsto_average α β f a b hab hc).comp hN)

theorem hyperfinite_metaChange (v : Weight) {x y : ℝ} (hxy : x < y) {F : ℝ → ℝ}
    (hd : ∀ t ∈ Icc x y, DifferentiableAt ℝ F t) (hc : ContinuousOn (deriv F) (Icc x y))
    {N : ℕ → ℕ} (hN : InfiniteIndex N) :
    IsSt (ofSeq (fun j => ∑ i ∈ Finset.range (N j),
      v (Partitions.node x y (N j) i) *
        (F (Partitions.node x y (N j) (i+1)) - F (Partitions.node x y (N j) i))))
      (Meta.change v F x y) :=
  isSt_ofSeq_iff_tendsto.mpr ((Partitions.tendsto_metaChange v hxy hd hc).comp hN)

end GK.Nonstandard
