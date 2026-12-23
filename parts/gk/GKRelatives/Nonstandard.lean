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

Think of a hyperreal as a sequence, with two sequences identified when
they agree on a large set of indices. The ultrafilter specifies which
sets are large. It contains all cofinite sets and picks exactly one of
each set and its complement. The relation `IsSt` says that the hyperreal
lies within every positive real tolerance of a specified real number.

For the slope, punctured limit and continuity tests see [Keisler2022],
Definition 2.1, Section 3A and Definition 3.7. Here the bridge to ordinary
limits is a sequence of counterexamples. If convergence fails, the images
can miss one fixed neighborhood at every index. Even the ultrafilter cannot
discard all those misses. This is where a countable base matters.

Definitions 4.2 and 4.3 of [Keisler2022] extend left sums in the step size,
allowing a shorter last interval. Here the number of equal steps varies.
We use established convergence of real partition formulas to identify the
standard parts, including those of sample means and weighted increments.

## References
[Keisler2022] H. Jerome Keisler, "Foundations of Infinitesimal Calculus",
University of Wisconsin, online text dated June 19, 2022.
-/

noncomputable section
open Filter Topology Set Hyperreal

namespace GK.Nonstandard

/-- Natural extension of a function to the fixed ultrapower. -/
def extend (f : ℝ → ℝ) (x : ℝ*) : ℝ* := Germ.map f x

/-- Applying the extension to a sequence means applying the real function term by term. -/
@[simp] theorem extend_seq (f : ℝ → ℝ) (u : ℕ → ℝ) :
    extend f (ofSeq u) = ofSeq (fun n => f (u n)) := rfl

/-- A real input is a constant sequence, so its image is the constant sequence at the ordinary value. -/
@[simp] theorem extend_real (f : ℝ → ℝ) (x : ℝ) :
    extend f x = (f x : ℝ*) := rfl

/-- Extension respects composition because the two instructions agree at each index of a representative.
-/
theorem extend_comp (f g : ℝ → ℝ) (x : ℝ*) :
    extend (g ∘ f) x = extend g (extend f x) := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective x
  rfl

/-- A sequence represents a hyperreal distinct from x exactly when it differs from x on an
ultrafilter-large set. -/
theorem seq_ne_iff (u : ℕ → ℝ) (x : ℝ) :
    ofSeq u ≠ (x : ℝ*) ↔ ∀ᶠ n in hyperfilter ℕ, u n ≠ x := by
  -- Equality of classes means agreement on a large set.
  have he : ofSeq u = (x : ℝ*) ↔ ∀ᶠ n in hyperfilter ℕ, u n = x :=
    Germ.coe_eq (g := fun _ => x)
  -- An ultrafilter chooses one side, so failure of large-set equality means large-set inequality.
  rw [← Ultrafilter.frequently_iff_eventually, Ne, he, Filter.Frequently]
  simp only [not_not]

/-- Sequential ultrapower detection of failure of convergence. -/
theorem tendsto_iff_ultra {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ} {b : ℝ} :
    Tendsto f l (𝓝 b) ↔
      ∀ u : ℕ → ι, Tendsto u (hyperfilter ℕ) l → IsSt (ofSeq (f ∘ u)) b := by
  -- Forward, compose the two limits and read ultrafilter convergence as a standard part.
  constructor
  · exact fun h _ hu => isSt_ofSeq_iff_tendsto.mpr (h.comp hu)
  · intro h
    by_contra h'
    -- Failure gives a neighborhood of b missed frequently. A countable base for the source filter
    -- lets us choose a sequence approaching that filter whose image under f misses the neighborhood
    -- at every index.
    obtain ⟨s,hs,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h'
    obtain ⟨u,hu,hn⟩ := exists_seq_forall_of_frequently hfreq
    -- Ordinary convergence implies convergence along the free ultrafilter. The test now forces a hit
    -- in that same neighborhood.
    have ht := isSt_ofSeq_iff_tendsto.mp (h u (hu.mono_left Nat.hyperfilter_le_atTop))
    obtain ⟨n,hm⟩ := (ht.eventually (eventually_mem_set.mpr hs)).exists
    exact hn n hm

/-- Continuity at x means the extension sends every hyperreal infinitely close to x to one infinitely
close to the value at x. -/
theorem continuousAt_iff {f : ℝ → ℝ} {x : ℝ} :
    ContinuousAt f x ↔ ∀ y : ℝ*, IsSt y x → IsSt (extend f y) (f x) := by
  -- Test the neighborhood filter at x by sequences.
  rw [ContinuousAt, tendsto_iff_ultra]
  constructor
  · intro h y hy
    -- Represent the arbitrary hyperreal by a sequence. Conversely any test sequence defines such a
    -- point.
    obtain ⟨u,rfl⟩ := ofSeq_surjective y
    exact h u (isSt_ofSeq_iff_tendsto.mp hy)
  · exact fun h u hu => h (ofSeq u) (isSt_ofSeq_iff_tendsto.mpr hu)

/-- A punctured limit tests all distinct points infinitely close to x. -/
theorem punctured_iff {f : ℝ → ℝ} {x b : ℝ} :
    Tendsto f (𝓝[≠] x) (𝓝 b) ↔
      ∀ y : ℝ*, IsSt y x → y ≠ ↑x → IsSt (extend f y) b := by
  -- The punctured filter requires both closeness and avoidance of x.
  rw [tendsto_iff_ultra]
  constructor
  · intro h y hy hne
    -- Translate the two hypotheses about y into those two conditions on its representative.
    obtain ⟨u,rfl⟩ := ofSeq_surjective y
    exact h u (tendsto_nhdsWithin_iff.mpr ⟨isSt_ofSeq_iff_tendsto.mp hy,
      (seq_ne_iff u x).mp hne⟩)
  · intro h u hu
    -- Split those conditions back apart to apply the hyperreal test.
    obtain ⟨hx,hn⟩ := tendsto_nhdsWithin_iff.mp hu
    exact h (ofSeq u) (isSt_ofSeq_iff_tendsto.mpr hx) ((seq_ne_iff u x).mpr hn)

/-- Ordinary difference quotient evaluated in the hyperreal field. -/
def quotient (f : ℝ → ℝ) (x : ℝ) (h : ℝ*) : ℝ* :=
  (extend f ((x : ℝ*) + h) - (f x : ℝ*)) / h

/-- The hyperreal quotient agrees with extending the real quotient function of the increment. All
operations act term by term. -/
theorem quotient_eq_extend (f : ℝ → ℝ) (x : ℝ) (h : ℝ*) :
    quotient f x h = extend (fun t => (f (x+t) - f x) / t) h := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective h
  rfl

/-- The real derivative at x is d exactly when every nonzero infinitesimal increment gives a quotient
infinitely close to d. -/
theorem hasDerivAt_iff {f : ℝ → ℝ} {x d : ℝ} :
    HasDerivAt f d x ↔ ∀ h : ℝ*, Infinitesimal h → h ≠ 0 → IsSt (quotient f x h) d := by
  -- Express differentiability as convergence of ordinary slopes for increments tending to zero.
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  -- Puncturing at zero excludes zero itself. The extension of the slope is the hyperreal quotient.
  rw [punctured_iff]
  simp only [quotient_eq_extend, Infinitesimal, Hyperreal.coe_zero]

/-- For any nonzero hyperreal h the quotient for squaring is exactly twice x plus h. No smallness is
needed to cancel h. -/
theorem square_quotient (x : ℝ) {h : ℝ*} (hne : h ≠ 0) :
    quotient (fun t => t^2) x h = 2 * (x : ℝ*) + h := by
  -- Multiplication on representatives shows that extending the square still squares the input.
  have hsq (z : ℝ*) : extend (fun t => t^2) z = z^2 := by
    obtain ⟨u,rfl⟩ := ofSeq_surjective z
    simp only [sq]
    rfl
  -- Clear the nonzero denominator. Expanding the square leaves 2*x*h plus h squared.
  rw [quotient, hsq, sq x, Hyperreal.coe_mul, div_eq_iff hne]
  ring

/-- An actual differentiation proof using algebra in the ultrapower. -/
theorem square_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
  -- Test every nonzero infinitesimal, so the exact quotient formula applies.
  apply hasDerivAt_iff.mpr
  intro h hi hn
  rw [square_quotient x hn]
  -- Adding an infinitesimal to the real number 2*x leaves its standard part unchanged.
  have hh := (isSt_refl_real (2*x)).add (show IsSt h 0 from hi)
  simpa using hh

variable {A B C : Type*} {α : Scale A} {β : Scale B} {γ : Scale C}
  {f : A → B} {a b : A} {d : B}

/-- Generated continuity tests the extended coordinate function at all points infinitely close to the
decoded input. -/
theorem contAt_iff : ContAt α β f a ↔
    ∀ y : ℝ*, IsSt y (α.symm a) → IsSt (extend (coord α β f) y) (β.symm (f a)) := by
  rw [ContAt, continuousAt_iff, coord_symm]

/-- A generated limit holds exactly when the extended coordinate function sends every hyperreal
infinitely close to the decoded base point, but distinct from it, to a value infinitely close to the
decoded target. -/
theorem tendsTo_iff : TendsTo α β f a d ↔
    ∀ y : ℝ*, IsSt y (α.symm a) → y ≠ ↑(α.symm a) →
      IsSt (extend (coord α β f) y) (β.symm d) := punctured_iff

/-- The increment and the slope both live in real coordinates. -/
def HasSlope (α : Scale A) (β : Scale B) (f : A → B) (d : B) (a : A) : Prop :=
  ∀ h : ℝ*, Infinitesimal h → h ≠ 0 →
    IsSt (quotient (coord α β f) (α.symm a) h) (β.symm d)

/-- The generated derivative test is precisely the ordinary infinitesimal test applied in coordinates.
-/
theorem hasD_iff : GK.HasD α β f d a ↔ HasSlope α β f d a := hasDerivAt_iff

/-- Given both slopes at the corresponding points, use the generated chain rule. Convert the inner slope
to the final scale before multiplying there. -/
theorem HasSlope.comp {g : B → C} {e : C} (hg : HasSlope β γ g e (f a))
    (hf : HasSlope α β f d a) :
    HasSlope α γ (g ∘ f) (GK.mul γ e (GK.convert β γ d)) a :=
  hasD_iff.mp ((hasD_iff.mpr hg).comp (hasD_iff.mpr hf))

/-- If the slope test holds, any nonzero infinitesimal suffices to recover the slope by encoding the
quotient's standard part. -/
theorem HasSlope.value (hf : HasSlope α β f d a) {h : ℝ*}
    (hi : Infinitesimal h) (hn : h ≠ 0) :
    β (st (quotient (coord α β f) (α.symm a) h)) = d := by
  rw [(hf h hi hn).st_eq, Equiv.apply_symm_apply]

/-- Given differentiability, the fixed nonzero infinitesimal epsilon recovers the generated derivative.
Testing only this increment would not prove differentiability. -/
theorem D_at_epsilon (hf : DiffAt α β f a) :
    β (st (quotient (coord α β f) (α.symm a) Hyperreal.epsilon)) = D α β f a :=
  (hasD_iff.mp hf.hasD).value infinitesimal_epsilon epsilon_ne_zero

/-- If positive-valued F has ordinary derivative s at positive x, every nonzero infinitesimal log
increment gives a log-coordinate quotient infinitely close to x times s divided by F(x). Decode the
generated derivative to get that real value. -/
theorem bigeometric_slope {F : ℝ → GK.Pos} {x : GK.Pos} {s : ℝ}
    (hf : HasDerivAt (fun t => (F t).val) s x.val)
    {h : ℝ*} (hi : Infinitesimal h) (hn : h ≠ 0) :
    IsSt (quotient (coord geometric geometric (onPos F)) (Real.log x.val) h)
      (x.val * s / (F x.val).val) := by
  have hq := hasD_iff.mp (hasD_bigeometric hf) h hi hn
  rwa [Equiv.symm_apply_apply] at hq

/-- A hypernatural index N is infinite if it exceeds every standard natural number. -/
def InfiniteIndex (N : ℕ → ℕ) : Prop := Tendsto N (hyperfilter ℕ) atTop

/-- The index sequence itself is infinite because every tail belongs to the free ultrafilter. -/
theorem infiniteIndex_id : InfiniteIndex id :=
  tendsto_id.mono_left Nat.hyperfilter_le_atTop

/-- A natural sequence escapes every fixed bound along the ultrafilter exactly when its real embedding
exceeds every real constant in the ultrapower. -/
theorem infiniteIndex_iff {N : ℕ → ℕ} :
    InfiniteIndex N ↔ InfinitePos (ofSeq (fun n => (N n : ℝ))) := by
  constructor
  · intro h r
    -- Choose a natural above the proposed real bound. The sequence eventually reaches that natural
    -- along the ultrafilter.
    obtain ⟨k,hk⟩ := exists_nat_gt r
    apply ofSeq_lt_ofSeq.mpr
    exact (h.eventually (eventually_ge_atTop k)).mono fun n hn =>
      hk.trans_le (Nat.cast_le.mpr hn)
  · intro h
    -- Conversely, test the hyperreal against each natural threshold and translate back to indices.
    apply tendsto_atTop.mpr
    intro k
    have ht : ∀ᶠ n in hyperfilter ℕ, (k:ℝ) < N n := ofSeq_lt_ofSeq.mp (h k)
    exact ht.mono fun n hn => (Nat.cast_lt.mp hn).le

/-- For increasing decoded endpoints and continuity on the closed coordinate interval, the decoded left
sums at any infinite resolution have the decoded integral as standard part. Compose ordinary convergence
with the index sequence. -/
theorem hyperfinite_integral (hab : GK.lt α a b)
    (hc : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    {N : ℕ → ℕ} (hN : InfiniteIndex N) :
    IsSt (ofSeq (fun i => β.symm (Partitions.starSum α β f a b (N i))))
      (β.symm (integral α β f a b)) :=
  isSt_ofSeq_iff_tendsto.mpr ((Partitions.tendsto_integral α β f a b hab hc).comp hN)

/-- For increasing decoded endpoints and continuity on the closed coordinate interval, the decoded
sample mean at any infinite resolution has the decoded average as standard part. The step count is
positive on an ultrafilter-large set. There the mean includes both endpoints and has one more sample
than steps. -/
theorem hyperfinite_average (hab : GK.lt α a b)
    (hc : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    {N : ℕ → ℕ} (hN : InfiniteIndex N) :
    IsSt (ofSeq (fun i => β.symm (Partitions.starMean α β f a b (N i))))
      (β.symm (average α β f a b)) :=
  isSt_ofSeq_iff_tendsto.mpr ((Partitions.tendsto_average α β f a b hab hc).comp hN)

/-- For x < y, suppose F has an ordinary two-sided derivative at each point of the closed interval,
including both endpoints, and the derivative is continuous on the interval. Multiply each increment by
the positive continuous weight v at the left node. Composing the partition limit with any infinite index
gives the weighted change as standard part. -/
theorem hyperfinite_metaChange (v : Weight) {x y : ℝ} (hxy : x < y) {F : ℝ → ℝ}
    (hd : ∀ t ∈ Icc x y, DifferentiableAt ℝ F t) (hc : ContinuousOn (deriv F) (Icc x y))
    {N : ℕ → ℕ} (hN : InfiniteIndex N) :
    IsSt (ofSeq (fun j => ∑ i ∈ Finset.range (N j),
      v (Partitions.node x y (N j) i) *
        (F (Partitions.node x y (N j) (i+1)) - F (Partitions.node x y (N j) i))))
      (Meta.change v F x y) :=
  isSt_ofSeq_iff_tendsto.mpr ((Partitions.tendsto_metaChange v hxy hd hc).comp hN)

end GK.Nonstandard
