import GrossmanKatz

/-!
# Kolmogorov–Nagumo means

A representation theorem for families of means of arbitrary finite nonempty samples.
The behavioral assumptions use rectangular decomposition. A matrix can be averaged
all at once, or by taking the mean of the equally long rows and then averaging
the results. Full substitution of unequal blocks follows from the representation.

On a compact linearly ordered space, use the endpoint samples to calibrate a
normalized generator. The graph of this calibration is obtained by closing a
set of finite sample statistics. Its order and density are proved from the
axioms. Averaging a minimizing sample with a permutation proves the formula
in every arity. On arbitrary real intervals the compact generators agree after
normalization at two fixed points, yielding a single global representation.

* `kolmogorov_nagumo` uses arbitrary block substitution and `representation_iff`
  uses only equal rows. Neither requires a generator as input.
* `real_interval` specializes the characterization to intervals in the real line.
* `affine_unique` and `KN.normalized_unique` describe uniqueness.
* `ofScale_generates` relates the coordinate equation to `GK.Means.mean`.

Why use a rectangular sample? For three data points a binary mean
applied twice generally gives the last point twice the weight of
either earlier point. The row law only collapses equal lengths.
After a coordinate has been constructed, a block of any length can
be replaced if all its positions are kept. See `Generates.substitutes`.

[Marichal2000], Theorem 2.2, states the classical real interval result.
Here relabeling includes symmetry. The version without symmetry in
Theorem 2.3 assumes strong decomposability. We do not use that version.
[BuraiEtAl2021], Theorem 8, starts with a binary operation on a closed
real interval and builds a scale at dyadic fractions without assuming
continuity. Here the whole family is continuous from the start. Its
endpoint samples give all finite frequencies, and we read the scale
in the opposite direction, from the mean back to the frequency.

References
* [Marichal2000] Jean-Luc Marichal, "On an axiomatization of the quasi-arithmetic mean values without
  the symmetry axiom", Aequationes Mathematicae, 2000, doi:10.1007/PL00000129.
* [BuraiEtAl2021] Pal Burai, Gergely Kiss and Patricia Szokol, "Characterization of quasi-arithmetic
  means without regularity condition", arXiv, 2021, arXiv:2107.07391.
-/

noncomputable section
open Set Finset Topology
namespace GK.QuasiArithmetic

/-- A family on all finite nonempty sample types. No empty mean is required. -/
structure Family (A : Type) where
  eval : ∀ {ι : Type} [Fintype ι] [Nonempty ι], (ι → A) → A

variable {A ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Ordinary equal-weight mean. -/
def avg (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- A constant sample averages to its common value because the sample size is positive. -/
@[simp] theorem avg_const (a : ℝ) : avg (fun _ : ι => a) = a := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

omit [Nonempty ι] [Nonempty κ] in
/-- Averaging equal-length rows first divides by the product of the two sizes, just as flattening does.
-/
theorem avg_rows (x : ι × κ → ℝ) : avg x = avg (fun i => avg (fun j => x (i,j))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div,
    div_div]
  rw [mul_comm (Fintype.card ι : ℝ)]

omit [Nonempty ι] [Nonempty κ] in
/-- A bijection preserves both the total and the size used to divide it. -/
theorem avg_equiv (e : ι ≃ κ) (x : κ → ℝ) : avg (fun i => x (e i)) = avg x := by
  rw [avg, avg, e.sum_comp, Fintype.card_congr e]

/-- The coordinate equation avoids any choice of an inverse outside the range. -/
def Generates (M : Family A) (g : A → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → A), g (M.eval x) = avg (g ∘ x)

/-- An affine change preserves the coordinate equation, even when the new function is constant. -/
theorem Generates.affine {M : Family A} {g : A → ℝ} (hg : Generates M g) (r s : ℝ) :
    Generates M (fun a => r * g a + s) := by
  intro ι _ _ x
  -- Expand the affine sum. The constant part occurs once for each index.
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [Function.comp_def, hg x, avg, sum_add_distrib, ← Finset.mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  -- The nonzero sample size cancels, leaving the same shift after averaging.
  field_simp <;> ring

variable [LinearOrder A] [TopologicalSpace A]

/-- Each sample map is continuous and strictly increasing in the product order.
A change of labels leaves the mean fixed. -/
structure Axioms (M : Family A) : Prop where
  cont : ∀ (ι : Type) [Fintype ι] [Nonempty ι], Continuous (M.eval (ι := ι))
  strict : ∀ (ι : Type) [Fintype ι] [Nonempty ι], StrictMono (M.eval (ι := ι))
  const : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a : A), M.eval (fun _ : ι => a) = a
  relabel : ∀ {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (e : ι ≃ κ) (x : κ → A), M.eval (fun i => x (e i)) = M.eval x
  rows : ∀ {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι × κ → A), M.eval x = M.eval (fun i => M.eval (fun j => x (i,j)))

variable {M : Family A}

/-- Index the two inputs by truth values to use the family at size two. -/
def pair (M : Family A) (x y : A) := M.eval (fun t : Bool => if t then x else y)

/-- Continuity of the binary mean follows from continuity at the two-element sample type. -/
theorem Axioms.pair_cont (H : Axioms M) : Continuous (fun z : A × A => pair M z.1 z.2) := by
  -- Compose the sample map with the two projections, each of which is continuous.
  apply (H.cont Bool).comp (f := fun z : A × A => fun t : Bool => if t then z.1 else z.2)
  apply continuous_pi
  intro t
  cases t <;> simp [continuous_fst, continuous_snd]

/-- A pair of different entries has mean strictly between them. -/
theorem Axioms.pair_inside (H : Axioms M) {x y : A} (h : x < y) : pair M x y ∈ Ioo x y := by
  constructor
  -- Compare to the lower constant pair. The second entry gives a strict improvement.
  · exact (H.const Bool x).symm.trans_lt (H.strict Bool (Pi.lt_def.mpr
      ⟨fun i => by cases i <;> simp [h.le], false, h⟩))
  -- Compare to the upper constant pair, using the first entry for strictness.
  · exact (H.strict Bool (Pi.lt_def.mpr
      ⟨fun i => by cases i <;> simp [h.le], true, h⟩)).trans_eq (H.const Bool y)

/-- Row and column averaging agree by relabeling the flattened sample. -/
theorem Axioms.swap (H : Axioms M) (x : ι × κ → A) :
    M.eval (fun i => M.eval (fun j => x (i,j))) =
    M.eval (fun j => M.eval (fun i => x (i,j))) := by
  rw [← H.rows x, ← H.relabel (Equiv.prodComm κ ι) x, H.rows]
  rfl

/-- Averaging corresponding pairs commutes with taking the two sample means. -/
theorem Axioms.blend (H : Axioms M) (x y : ι → A) :
    M.eval (fun i => pair M (x i) (y i)) = pair M (M.eval x) (M.eval y) := by
  -- Use a two-column array and change the order of averaging.
  rw [show M.eval (fun i => pair M (x i) (y i)) = _ from
    H.swap (fun z : ι × Bool => if z.2 then x z.1 else y z.1)]
  unfold pair
  congr 1
  -- The two columns recover the two original samples.
  funext t
  cases t <;> rfl

section Calibration
variable [BoundedOrder A] [Nontrivial A]

/-- Represent a bit by the bottom or top endpoint. -/
private def endpoint (b : Bool) : A := if b then ⊤ else ⊥
/-- Record the fraction of bits at the upper endpoint. -/
private def freq (x : ι → Bool) : ℝ := avg (fun i => if x i then 1 else 0)
/-- Evaluate the proposed mean on the corresponding endpoint sample. -/
private def out (M : Family A) (x : ι → Bool) : A := M.eval (fun i => endpoint (x i))
/-- Keep the output and frequency together as one candidate point on the graph. -/
private def sample (M : Family A) (x : ι → Bool) : A × ℝ := (out M x, freq x)

/-- Collect all such points across every finite nonempty sample type. -/
private def cloud (M : Family A) : Set (A × ℝ) :=
  {z | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (x : ι → Bool), z = sample M x}

omit [Nonempty ι] in
/-- The sum of indicator values counts exactly the upper entries. -/
private theorem freq_eq (x : ι → Bool) :
    freq x = ((Finset.univ.filter fun i => x i = true).card : ℝ) / Fintype.card ι := by
  simp only [freq, avg, sum_boole]

/-- For equal sample sizes the output respects both weak and strict frequency comparisons. -/
private theorem same_size (H : Axioms M) (x y : ι → Bool) (h : freq x ≤ freq y) :
    out M x ≤ out M y ∧ (freq x < freq y → out M x < out M y) := by
  classical
  -- Mark the positions of the upper endpoints in each sample.
  let S := univ.filter (fun i => x i = true)
  let T := univ.filter (fun i => y i = true)
  have hc : S.card ≤ T.card := by
    -- Clear the common positive denominator to compare counts.
    rw [freq_eq, freq_eq, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)] at h
    exact_mod_cast h
  -- Match the smaller marked set to a subset of the larger one and extend the matching to a
  -- permutation.
  obtain ⟨U, hut, hu⟩ := Finset.exists_subset_card_eq hc
  let e : {i // i ∈ S} ≃ {i // i ∈ U} :=
    Fintype.equivOfCardEq (by simp [hu])
  let σ := e.extendSubtype
  -- The rearranged second sample dominates the first at each position.
  have hxy : (fun i => endpoint (x i) : ι → A) ≤ fun i => endpoint (y (σ i)) := by
    intro i
    by_cases hh : x i = true
    · have hi : i ∈ S := by simp [S, hh]
      -- Upper entries are paired with upper entries. A lower entry imposes no further restriction.
      have hi' : σ i ∈ T := hut (e.extendSubtype_mem i hi)
      have hy : y (σ i) = true := (mem_filter.mp hi').2
      simp [hh, hy]
    · simp [endpoint, hh]
  -- Relabeling preserves the second output, so monotonicity now applies.
  have he : M.eval (fun i => endpoint (y (σ i))) = out M y :=
    H.relabel σ (fun i => endpoint (y i))
  unfold out at he ⊢
  rw [← he]
  refine ⟨(H.strict ι).monotone hxy, fun hlt => H.strict ι (lt_of_le_of_ne hxy ?_)⟩
  intro heq
  -- For a strict frequency gap, equality of the aligned samples would force identical bits.
  have hbits : x = (fun i => y (σ i)) := by
    funext i
    have hi : (endpoint (x i) : A) = endpoint (y (σ i)) := congrFun heq i
    cases ha : x i <;> cases hb : y (σ i) <;> simp [ha, hb, endpoint, bot_ne_top, top_ne_bot] at hi ⊢
  -- The permutation preserves frequency, contradicting the gap.
  apply hlt.ne
  rw [hbits]
  exact avg_equiv σ (fun i => if y i then 1 else 0)

omit [Nontrivial A] in
/-- Repeating every observation equally often leaves both its sample statistic and its frequency
    unchanged. -/
private theorem sample_left (H : Axioms M) (x : ι → Bool) :
    sample M (fun z : ι × κ => x z.1) = sample M x := by
  unfold sample out freq
  -- Average the constant rows first.
  rw [H.rows, avg_rows]
  simp only [H.const]
  refine Prod.ext ?_ ?_
  · rfl
  -- Apply the same argument to the ordinary indicator average.
  exact congrArg (fun f : ι → ℝ => avg f) (funext fun i =>
    avg_const (ι := κ) (if x i then 1 else 0))

omit [Nontrivial A] in
/-- A rectangular array of identical rows has the same statistics as one row. -/
private theorem sample_right (H : Axioms M) (y : κ → Bool) :
    sample M (fun z : ι × κ => y z.2) = sample M y := by
  unfold sample out freq
  -- Collapsing each row gives a constant sample.
  rw [H.rows, avg_rows]
  simp only [H.const]
  refine Prod.ext ?_ ?_
  · rfl
  exact avg_const (ι := ι) (avg (fun j => if y j then 1 else 0))

/-- Even across different sample sizes, strict output order agrees with strict frequency order. -/
private theorem cloud_order (H : Axioms M) {u v : A × ℝ}
    (hu : u ∈ cloud M) (hv : v ∈ cloud M) : u.1 < v.1 ↔ u.2 < v.2 := by
  obtain ⟨ι, f, n, x, rfl⟩ := hu
  obtain ⟨κ, g, m, y, rfl⟩ := hv
  -- Replicate both samples on the product of their index types to compare equal sizes.
  rw [← sample_left (κ := κ) H x, ← sample_right (ι := ι) H y]
  let p := fun z : ι × κ => x z.1
  let q := fun z : ι × κ => y z.2
  change out M p < out M q ↔ freq p < freq q
  -- A reversed weak frequency inequality would contradict strict output order. The converse is direct.
  exact ⟨fun hl => lt_of_not_ge fun e => not_le_of_gt hl (same_size H q p e).1,
    fun h => (same_size H p q h.le).2 h⟩

omit [Nontrivial A] in
/-- The binary mean of outputs pairs with the midpoint of their frequencies in an actual finite sample.
-/
private theorem cloud_pair (H : Axioms M) {u v : A × ℝ}
    (hu : u ∈ cloud M) (hv : v ∈ cloud M) : (pair M u.1 v.1, (u.2+v.2)/2) ∈ cloud M := by
  obtain ⟨ι, f, n, x, rfl⟩ := hu
  obtain ⟨κ, g, m, y, rfl⟩ := hv
  -- First replicate to equal sizes.
  rw [← sample_left (κ := κ) H x, ← sample_right (ι := ι) H y]
  let p := fun z : ι × κ => x z.1
  let q := fun z : ι × κ => y z.2
  -- Take the two samples as rows of one array.
  refine ⟨Bool × (ι × κ), inferInstance, inferInstance,
    fun z => if z.1 then p z.2 else q z.2, ?_⟩
  change (pair M (out M p) (out M q), (freq p+freq q)/2) = _
  unfold sample out freq
  -- The row law computes its output by a binary mean.
  rw [H.rows (ι := Bool), avg_rows (ι := Bool)]
  apply Prod.ext
  · dsimp only [pair]
    congr 1
    funext t
    cases t <;> rfl
  · dsimp only
    -- The ordinary average of the two row frequencies is their midpoint.
    simp only [avg, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
    simp

omit [Nontrivial A] in
/-- A singleton lower endpoint realizes frequency zero. -/
private theorem cloud_bot (H : Axioms M) : (⊥, 0) ∈ cloud M := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => false, ?_⟩
  simp [sample, out, endpoint, H.const, freq, avg]

omit [Nontrivial A] in
/-- A singleton upper endpoint realizes frequency one. -/
private theorem cloud_top (H : Axioms M) : (⊤, 1) ∈ cloud M := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => true, ?_⟩
  simp [sample, out, endpoint, H.const, freq, avg]

omit [Nontrivial A] in
/-- Pairing outputs and averaging frequencies still works on the closed set of limiting sample points.
-/
private theorem cloud_close_pair (H : Axioms M) {u v : A × ℝ}
    (hu : u ∈ closure (cloud M)) (hv : v ∈ closure (cloud M)) :
    (pair M u.1 v.1, (u.2+v.2)/2) ∈ closure (cloud M) := by
  -- Put the two continuous operations into one map on pairs.
  let f := fun z : (A × ℝ) × (A × ℝ) =>
    (pair M z.1.1 z.2.1, (z.1.2 + z.2.2)/2)
  have hc : Continuous f :=
    (H.pair_cont.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      ((continuous_fst.snd.add continuous_snd.snd).div_const 2)
  -- The map preserves the original sample set.
  have h : cloud M ×ˢ cloud M ⊆ f ⁻¹' cloud M :=
    fun _ h => cloud_pair H h.1 h.2
  -- Continuity sends pairs of its limit points into its closure.
  have hsub := (closure_mono h).trans (hc.closure_preimage_subset (cloud M))
  rw [closure_prod_eq] at hsub
  exact hsub (show (u,v) ∈ closure (cloud M) ×ˢ closure (cloud M) from ⟨hu,hv⟩)

end Calibration

section Graph

variable {X U V : Type} [TopologicalSpace X] [LinearOrder U] [TopologicalSpace U]
  [OrderClosedTopology U] [LinearOrder V] [TopologicalSpace V] [OrderClosedTopology V]
  {f : X → U} {g : X → V} {s : Set X}

/-- Strict order transfers to a closure when intermediate first-coordinate values can still be found
    there. -/
private theorem ordered_closure (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x < f y → g x < g y)
    (hb : ∀ x ∈ closure s, ∀ y ∈ closure s, f x < f y →
      ∃ z ∈ closure s, f z ∈ Ioo (f x) (f y))
    {x y : X} (hx : x ∈ closure s) (hy : y ∈ closure s) (hxy : f x < f y) :
    g x < g y := by
  -- First extend only the weak conclusion by a closed-set argument.
  have weak {a b : X} (ha : a ∈ closure s) (hb' : b ∈ closure s)
      (hab : f a < f b) : g a ≤ g b := by
    -- Either the inputs are reversed or the outputs obey the required weak order.
    have hs : s ×ˢ s ⊆ {z : X × X | f z.2 ≤ f z.1} ∪ {z : X × X | g z.1 ≤ g z.2} := by
      intro z hz
      rcases le_or_gt (f z.2) (f z.1) with ht | ht
      · exact Or.inl ht
      · exact Or.inr (h _ hz.1 _ hz.2 ht).le
    -- This union of closed relations contains the closure of all pairs.
    have hcl := closure_minimal hs
      ((isClosed_le (hf.comp continuous_snd) (hf.comp continuous_fst)).union
       (isClosed_le (hg.comp continuous_fst) (hg.comp continuous_snd)))
    rw [closure_prod_eq] at hcl
    exact (hcl (show (a,b) ∈ closure s ×ˢ closure s from ⟨ha,hb'⟩)).resolve_left
      (not_le_of_gt hab)
  -- An open interval containing a limiting value also contains an actual sample value.
  have between {a b : X} (ha : a ∈ closure s) (hb' : b ∈ closure s) (hab : f a < f b) :
      ∃ z ∈ s, f z ∈ Ioo (f a) (f b) := by
    obtain ⟨z, hz, hmid⟩ := hb _ ha _ hb' hab
    obtain ⟨w, hw₁, hw₂⟩ := mem_closure_iff.mp hz (f ⁻¹' Ioo (f a) (f b))
      (isOpen_Ioo.preimage hf) hmid
    exact ⟨w,hw₂,hw₁⟩
  -- Choose two actual values strictly inside the gap. Their strict comparison separates the outer weak
  -- bounds.
  obtain ⟨u, hu, hxu, huy⟩ := between hx hy hxy
  obtain ⟨v, hv, huv, hvy⟩ := between (subset_closure hu) hy huy
  exact ((weak hx (subset_closure hu) hxu).trans_lt (h _ hu _ hv huv)).trans_le
    (weak (subset_closure hv) hy hvy)

/-- A compact image with an intermediate value between any two of its values contains every bracketed
    point. -/
private theorem no_gap (hf : Continuous f) (hs : IsCompact s)
    (hb : ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∃ z ∈ s, f z ∈ Ioo (f x) (f y))
    (a : U) (hl : ∃ x ∈ s, f x ≤ a) (hu : ∃ x ∈ s, a ≤ f x) :
    ∃ z ∈ s, f z = a := by
  -- Choose the least value above or at the target and the greatest below or at it.
  obtain ⟨u,hu',hmin⟩ :=
    (hs.inter_right (isClosed_le continuous_const hf)).exists_isMinOn hu hf.continuousOn
  obtain ⟨l,hl',hmax⟩ :=
    (hs.inter_right (isClosed_le hf continuous_const)).exists_isMaxOn hl hf.continuousOn
  -- Either endpoint gives a witness if it equals the target.
  rcases (show f l ≤ a from hl'.2).eq_or_lt with h | h
  · exact ⟨l,hl'.1,h⟩
  rcases (show a ≤ f u from hu'.2).eq_or_lt with e | e
  · exact ⟨u,hu'.1,e.symm⟩
  -- A strict gap would contain an intermediate value contradicting one of the two extrema.
  obtain ⟨w,hw,hlw,hwu⟩ := hb _ hl'.1 _ hu'.1 (h.trans e)
  rcases le_total (f w) a with h' | h'
  · exact (not_le_of_gt hlw (hmax ⟨hw,h'⟩)).elim
  · exact (not_le_of_gt hwu (hmin ⟨hw,h'⟩)).elim

end Graph

section Compact
variable [OrderClosedTopology A] [BoundedOrder A] [CompactSpace A] [Nontrivial A]

/-- A continuous, strictly increasing scale is constructed from finite endpoint
samples. The hypotheses impose no differentiability, weights, or candidate scale. -/
private theorem calibration (H : Axioms M) :
    ∃ g : A → ℝ, Continuous g ∧ StrictMono g ∧ g ⊥ = 0 ∧ g ⊤ = 1 ∧
      (∀ x y, g (pair M x y) = (g x + g y) / 2) ∧
      (∀ x, (x, g x) ∈ closure (cloud M)) := by
  have hbot := subset_closure (cloud_bot H)
  have htop := subset_closure (cloud_top H)
  -- All observed frequencies lie between zero and one, placing the graph closure inside a compact
  -- product.
  have hcompact : IsCompact (closure (cloud M)) := by
    apply (isCompact_univ.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).closure_of_subset
    rintro _ ⟨ι, f, n, x, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    change freq x ∈ Icc (0:ℝ) 1
    -- The number of upper entries never exceeds the sample size.
    rw [freq_eq]
    exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2 (by
      rw [one_mul]
      exact_mod_cast Finset.card_le_univ _)⟩
  -- Binary means supply intermediate outputs, even after closure.
  have between (u : A × ℝ) (hu : u ∈ closure (cloud M)) (v : A × ℝ)
      (hv : v ∈ closure (cloud M)) (h : u.1 < v.1) :
      ∃ z ∈ closure (cloud M), z.1 ∈ Ioo u.1 v.1 :=
    ⟨_, cloud_close_pair H hu hv, H.pair_inside h⟩
  -- Transfer strict output order to strict frequency order.
  have forward := @ordered_closure (A × ℝ) A ℝ _ _ _ _ _ _ _ Prod.fst Prod.snd (cloud M)
    continuous_fst continuous_snd (fun _ ha _ hb => (cloud_order H ha hb).mp) between
  -- In the other direction arithmetic midpoints separate distinct frequencies.
  have backward := @ordered_closure (A × ℝ) ℝ A _ _ _ _ _ _ _ Prod.snd Prod.fst (cloud M)
    continuous_snd continuous_fst (fun _ ha _ hb => (cloud_order H ha hb).mpr)
    (fun u hu v hv h => ⟨_,cloud_close_pair H hu hv, show (u.2 + v.2)/2 ∈ Ioo u.2 v.2 from
      ⟨by linarith, by linarith⟩⟩)
  -- The endpoint samples bracket every possible input. Compactness and the intermediate outputs leave
  -- no gaps.
  have get (x : A) : ∃ t, (x,t) ∈ closure (cloud M) := by
    obtain ⟨⟨y,t⟩, hy, (e : y = x)⟩ := no_gap continuous_fst hcompact between x
      ⟨_,hbot,bot_le⟩ ⟨_,htop,le_top⟩
    subst y
    exact ⟨t,hy⟩
  choose g hg using get
  -- Two different frequencies above the same output would strictly order that output against itself.
  have val {x : A} {p : ℝ} (h : (x,p) ∈ closure (cloud M)) : g x = p := by
    rcases lt_trichotomy (g x) p with h' | e | h'
    · exact (lt_irrefl x (backward (hg x) h h')).elim
    · exact e
    · exact (lt_irrefl x (backward h (hg x) h')).elim
  -- The graph therefore defines a strictly increasing function that preserves midpoints and the
  -- endpoints.
  refine ⟨g, ?_, fun x y h => forward (hg x) (hg y) h, val hbot, val htop,
    fun x y => val (cloud_close_pair H (hg x) (hg y)), hg⟩
  apply continuous_iff_isClosed.mpr
  intro s hs
  -- A closed set of frequencies selects a compact piece of the graph. Its first projection is the
  -- preimage.
  have hs' : g ⁻¹' s = Prod.fst '' (closure (cloud M) ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · exact fun hx => ⟨(x,g x),⟨hg x,hx⟩,rfl⟩
    · rintro ⟨⟨y,p⟩, ⟨hy,hp⟩, (e : y = x)⟩
      subst y
      change g x ∈ s
      -- The reverse inclusion uses the fact that the frequency above each output was determined.
      rw [val hy]
      exact hp
  rw [hs']
  -- A compact projection is closed in the ordered target, giving continuity.
  exact ((hcompact.inter_right (hs.preimage continuous_snd)).image continuous_fst).isClosed

end Compact

section Upgrade
variable [OrderClosedTopology A] [CompactSpace A]

/-- Symmetry upgrades a representation of the binary operation to all arities.
Minimize the sum of squares of decoded observations with the mean and the
decoded sum fixed. Any unequal pair would admit a strict improvement. -/
theorem Axioms.of_pair (H : Axioms M) {g : A → ℝ} (hc : Continuous g)
    (hs : StrictMono g) (hb : ∀ u v, g (pair M u v) = (g u + g v)/2) :
    Generates M g := by
  classical
  intro ι _ _ x
  -- Track the sum and the sum of squares of the transformed observations.
  let C (y : ι → A) := ∑ i, g (y i)
  let E (y : ι → A) := ∑ i, g (y i)^2
  have hC : Continuous C := continuous_finset_sum _ fun i _ => hc.comp (continuous_apply i)
  have hE : Continuous E := continuous_finset_sum _ fun i _ => (hc.comp (continuous_apply i)).pow 2
  -- Fix both the original mean and the transformed sum. The constraints are closed and the original
  -- sample satisfies them.
  let K := {y : ι → A | M.eval y = M.eval x} ∩ {y | C y = C x}
  have hK : IsCompact K :=
    ((isClosed_eq (H.cont ι) continuous_const).inter (isClosed_eq hC continuous_const)).isCompact
  -- Compactness supplies a sample with least sum of squares subject to these constraints.
  obtain ⟨y, hy, he⟩ := hK.exists_isMinOn ⟨x, rfl, rfl⟩ hE.continuousOn
  have flat (i j : ι) : y i = y j := by
    by_contra hn
    -- Swap two unequal entries and take binary means with the unswapped sample.
    let σ := Equiv.swap i j
    let z := fun k => pair M (y k) (y (σ k))
    have hmean : M.eval z = M.eval x := by
      unfold z
      -- The pairing and relabeling laws preserve the original mean.
      rw [H.blend, H.relabel σ y]
      simpa only [pair, ite_self, H.const] using (show M.eval y = M.eval x from hy.1)
    have hsum : C z = C x := by
      -- In the new coordinates each pair averages, so the total sum is preserved too.
      have hσ : (∑ k, g (y (σ k))) = ∑ k, g (y k) := Equiv.sum_comp σ (fun k => g (y k))
      refine Eq.trans ?_ (show C y = C x from hy.2)
      simp only [C, z, hb, ← Finset.sum_div, sum_add_distrib, hσ]
      ring
    have he' : E y ≤ E z := he (show z ∈ K from ⟨hmean,hsum⟩)
    -- The square of an average is at most the average of the squares. The difference is a squared gap
    -- divided by four.
    have hlt : (∑ k, g (z k)^2) < ∑ k, (g (y k)^2 + g (y (σ k))^2)/2 := by
      apply Finset.sum_lt_sum
      · intro k _
        unfold z
        rw [hb]
        nlinarith [sq_nonneg (g (y k) - g (y (σ k)))]
      -- At a swapped entry strict increase makes the transformed gap nonzero, so the inequality is
      -- strict.
      · refine ⟨i, mem_univ _, ?_⟩
        unfold z σ
        rw [hb, Equiv.swap_apply_left]
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (hs.injective.ne hn))]
    -- Permuting leaves the total of the squares unchanged. The strict decrease contradicts minimality.
    have hσ : (∑ k, g (y (σ k))^2) = ∑ k, g (y k)^2 := Equiv.sum_comp σ (fun k => g (y k)^2)
    rw [← Finset.sum_div, sum_add_distrib, hσ] at hlt
    unfold E at he'
    linarith
  -- The minimizing sample is constant. Both fixed statistics now come from this one value.
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hmean : M.eval y = M.eval x := hy.1
  have heq : y = fun _ => y i := funext fun j => flat j i
  have hout : g (M.eval x) = avg (g ∘ y) := by
    rw [← hmean, heq, H.const]
    exact (avg_const (ι := ι) (g (y i))).symm
  -- Transfer its transformed sum back to the original sample to get the full mean formula.
  exact hout.trans (congrArg (fun t : ℝ => t / Fintype.card ι) (show C y = C x from hy.2))

end Upgrade

section Converse
variable [OrderTopology A]

/-- Every continuous strictly increasing generator gives a family satisfying
the behavioral laws whenever its coordinate formula holds. -/
theorem Generates.axioms {g : A → ℝ} (h : Generates M g) (hc : Continuous g) (hs : StrictMono g) :
    Axioms M := by
  constructor
  · intro ι _ _
    -- In transformed coordinates the mean is continuous as a finite average.
    have he : g ∘ (M.eval (ι := ι)) = fun x => avg (g ∘ x) := funext fun x => h x
    have he' : Continuous (g ∘ (M.eval (ι := ι))) := by
      rw [he]
      exact (continuous_finset_sum _ fun i _ => hc.comp (continuous_apply i)).div_const _
    -- Strict increase reflects both upper and lower neighborhood tests back to the original order.
    refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_,?_⟩
    · intro t ht
      exact (he'.continuousAt.tendsto.eventually (lt_mem_nhds (hs ht))).mono
        fun _ h' => hs.lt_iff_lt.mp h'
    · intro t ht
      exact (he'.continuousAt.tendsto.eventually (gt_mem_nhds (hs ht))).mono
        fun _ h' => hs.lt_iff_lt.mp h'
  · intro ι _ _ x y hxy
    -- The larger sample has no smaller transformed entries and at least one strictly larger one.
    apply hs.lt_iff_lt.mp
    rw [h x, h y, avg, avg, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)]
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hxy
    exact sum_lt_sum (fun j _ => hs.monotone (hle j)) ⟨i,mem_univ _,hs hi⟩
  · intro ι _ _ x
    -- Injectivity reflects the constant-sample identity.
    apply hs.injective
    rw [h]
    exact avg_const (ι := ι) _
  · intro ι κ _ _ _ _ e x
    -- The transformed sum is invariant under bijections of indices.
    apply hs.injective
    rw [h, h]
    exact avg_equiv e (g ∘ x)
  · intro ι κ _ _ _ _ x
    -- Ordinary averaging can be done by rows. The coordinate formula identifies each of those rows.
    apply hs.injective
    rw [h, h, avg_rows]
    exact congrArg (fun f : ι → ℝ => avg f) (funext fun i => (h (fun j => x (i,j))).symm)

end Converse

section Compact
variable [OrderTopology A] [BoundedOrder A] [CompactSpace A] [Nontrivial A]

/-- Kolmogorov–Nagumo characterization on compact ordered spaces. In particular
take any nondegenerate compact real interval. The generator is normalized. -/
theorem compact_representation_iff : Axioms M ↔
    ∃ g : A → ℝ, Continuous g ∧ StrictMono g ∧ g ⊥ = 0 ∧ g ⊤ = 1 ∧ Generates M g := by
  constructor
  · intro H
    -- Construct the normalized binary representation and use the minimizing argument at every size.
    obtain ⟨g, hc, hs, h0, h1, hb, _⟩ := calibration H
    exact ⟨g, hc, hs, h0, h1, H.of_pair hc hs hb⟩
  -- Conversely the coordinate equation supplies all five laws.
  · rintro ⟨_, hc, hs, _, _, hg⟩
    exact hg.axioms hc hs

/-- Two continuous coordinate solutions matching at the endpoints agree on every input. -/
private theorem endpoint_unique (H : Axioms M) {g h : A → ℝ}
    (gc : Continuous g) (hc : Continuous h) (gg : Generates M g) (hg : Generates M h)
    (h0 : g ⊥ = h ⊥) (h1 : g ⊤ = h ⊤) : g = h := by
  -- Use the closed calibration graph, which projects onto the entire domain.
  obtain ⟨u, _, _, _, _, _, hcal⟩ := calibration H
  have hsub : cloud M ⊆ {z | g z.1 = h z.1} := by
    rintro _ ⟨ι, f, n, x, rfl⟩
    change g (out M x) = h (out M x)
    unfold out
    -- On finite endpoint samples both solutions average the same endpoint values.
    rw [gg, hg]
    apply congrArg (fun t : ι → ℝ => avg t)
    funext i
    cases h' : x i <;> simp [endpoint, h', h0, h1]
  -- The equality set is closed, so agreement extends to the graph closure.
  have hs := closure_minimal hsub (isClosed_eq (gc.comp continuous_fst) (hc.comp continuous_fst))
  exact funext fun x => hs (hcal x)

/-- Two continuous increasing generators on the compact space differ by a positive affine
    transformation. -/
theorem compact_affine_unique (H : Axioms M) {g h : A → ℝ}
    (gc : Continuous g) (hc : Continuous h) (gs : StrictMono g) (hs : StrictMono h)
    (gg : Generates M g) (hg : Generates M h) :
    ∃ r s : ℝ, 0 < r ∧ ∀ x, h x = r * g x + s := by
  -- Match the two endpoint values by choosing a slope and an intercept.
  let r := (h ⊤ - h ⊥) / (g ⊤ - g ⊥)
  let s := h ⊥ - r * g ⊥
  have hd := sub_pos.mpr (gs bot_lt_top)
  -- Strict increase makes both differences positive.
  have hr : 0 < r := div_pos (sub_pos.mpr (hs bot_lt_top)) hd
  refine ⟨r,s,hr,?_⟩
  -- Invoke endpoint uniqueness after this change of scale.
  have he := endpoint_unique H hc ((continuous_const.mul gc).add continuous_const)
    hg (gg.affine r s) (by dsimp [s]; ring) (by
      -- The slope times the original span equals the desired span, which verifies the upper endpoint.
      have hh : r * (g ⊤ - g ⊥) = h ⊤ - h ⊥ := div_mul_cancel₀ _ hd.ne'
      show h ⊤ = r * g ⊤ + s
      dsimp only [s]
      linarith)
  exact congrFun he

end Compact

section Restrict

/-- Every coordinatewise increasing reflexive family is internal. -/
theorem Axioms.internal (H : Axioms M) {a b : A} (x : ι → A) (hx : ∀ i, x i ∈ Icc a b) :
    M.eval x ∈ Icc a b := by
  -- Bound the sample between two constant samples and use reflexivity on each.
  constructor
  · exact (H.const ι a).symm.trans_le ((H.strict ι).monotone fun i => (hx i).1)
  · exact ((H.strict ι).monotone (show x ≤ fun _ => b from fun i => (hx i).2)).trans_eq
      (H.const ι b)

/-- The family restricts to each closed interval. -/
def Axioms.restrict (H : Axioms M) (a b : A) : Family (Icc a b) where
  eval x := ⟨M.eval (fun i => (x i).val), H.internal _ (fun i => (x i).property)⟩

/-- All five laws pass to closed intervals, with values now carrying interval membership. -/
theorem Axioms.restrict_laws (H : Axioms M) (a b : A) : Axioms (H.restrict a b) := by
  constructor
  -- Continuity passes through the inclusion of the sample space and restriction of the result.
  · intro ι _ _
    have hc : Continuous (fun x : ι → Icc a b => fun i => (x i).val) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    exact ((H.cont ι).comp hc).subtype_mk _
  · intro ι _ _ x y hxy
    -- A strict coordinate remains strict when interval membership proofs are forgotten.
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hxy
    exact H.strict ι (show (fun j => (x j).val) < fun j => (y j).val from
      Pi.lt_def.mpr ⟨fun j => hle j,i,hi⟩)
  · intro ι _ _ x
    -- The three equations can be checked on the underlying values.
    exact Subtype.ext (H.const ι x.val)
  · intro ι κ _ _ _ _ e x
    exact Subtype.ext (H.relabel e (fun i => (x i).val))
  · intro ι κ _ _ _ _ x
    exact Subtype.ext (H.rows (fun z => (x z).val))

/-- An ambient function with the generator laws required only on samples in a given set. -/
private structure LocalGen (M : Family A) (s : Set A) (g : A → ℝ) : Prop where
  cont : ContinuousOn g s
  strict : StrictMonoOn g s
  gen : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → A), (∀ i, x i ∈ s) →
    g (M.eval x) = avg (g ∘ x)

/-- Restrict the three local properties to any smaller set. -/
private theorem LocalGen.mono {g : A → ℝ} {s t : Set A} (h : LocalGen M s g) (ht : t ⊆ s) :
    LocalGen M t g :=
  ⟨h.cont.mono ht, fun _ hx _ hy hxy => h.strict (ht hx) (ht hy) hxy,
    fun x hx => h.gen x fun i => ht (hx i)⟩

/-- Local generation on an interval supplies the equation on its subtype. -/
private theorem LocalGen.restrict {g : A → ℝ} {a b : A} (H : Axioms M)
    (h : LocalGen M (Icc a b) g) :
    Generates (H.restrict a b) ((Icc a b).restrict g) := by
  intro ι _ _ x
  exact h.gen (fun i => (x i).val) (fun i => (x i).property)

/-- Convert back by supplying an interval membership proof at each sample entry. -/
private theorem LocalGen.of_restrict {g : A → ℝ} {a b : A} (H : Axioms M)
    (hc : Continuous ((Icc a b).restrict g)) (hs : StrictMono ((Icc a b).restrict g))
    (hg : Generates (H.restrict a b) ((Icc a b).restrict g)) :
    LocalGen M (Icc a b) g := by
  -- Convert continuity by restriction and strict increase by the subtype order.
  refine ⟨continuousOn_iff_continuous_restrict.mpr hc, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hs (show (⟨x,hx⟩ : Icc a b) < ⟨y,hy⟩ from hxy)
  · intro ι _ _ x hx
    -- Repackage each entry to use the interval equation.
    exact hg (fun i => ⟨x i,hx i⟩)

end Restrict

section Extension
variable [OrderTopology A] [CompactIccSpace A]

omit [TopologicalSpace A] [OrderTopology A] [CompactIccSpace A] in
/-- Distinct anchors prevent the interval from being a singleton. -/
private theorem icc_nontrivial {p q a b : A} (hpq : p < q)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) : Nontrivial (Icc a b) :=
  ⟨⟨⟨p,hp⟩,⟨q,hq⟩,fun h => hpq.ne (congrArg Subtype.val h)⟩⟩

/-- Build a coordinate on one interval, with the two specified anchors sent to zero and one. -/
private theorem local_exists (H : Axioms M) {p q a b : A} (hpq : p < q)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    ∃ g : A → ℝ, LocalGen M (Icc a b) g ∧ g p = 0 ∧ g q = 1 := by
  classical
  -- The anchors ensure that the compact representation applies.
  letI : Fact (a ≤ b) := ⟨hp.1.trans hp.2⟩
  letI := icc_nontrivial hpq hp hq
  let P : Icc a b := ⟨p,hp⟩
  let Q : Icc a b := ⟨q,hq⟩
  -- Start with its endpoint calibration, which may use different anchors.
  obtain ⟨f,fc,fs,_,_,fg⟩ := compact_representation_iff.mp (H.restrict_laws a b)
  let r := (f Q - f P)⁻¹
  -- The difference between our two new readings is positive and can be inverted.
  have hd : 0 < f Q - f P := sub_pos.mpr (fs (show P < Q from hpq))
  have hr : 0 < r := inv_pos.mpr hd
  -- Values outside the interval are arbitrary. All three properties are local.
  let g := fun t => if h : t ∈ Icc a b then r * f ⟨t,h⟩ - r * f P else 0
  have he : (Icc a b).restrict g = fun t => r * f t + (-(r * f P)) := by
    funext x
    change g x.val = _
    unfold g
    rw [dif_pos x.property, sub_eq_add_neg]
  refine ⟨g, LocalGen.of_restrict H ?_ ?_ ?_, ?_, ?_⟩
  -- Affine rescaling preserves continuity and strict increase because the slope is positive.
  · rw [he]
    exact (continuous_const.mul fc).add continuous_const
  · rw [he]
    exact fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left (fs h) hr) _
  · rw [he]
    -- The coordinate equation is affine invariant.
    exact fg.affine _ _
  · simp [g,hp,P]
  -- At the second anchor the remaining difference cancels the chosen denominator.
  · simp only [g,dif_pos hq]
    change r * f Q - r * f P = 1
    rw [← mul_sub, inv_mul_cancel₀ hd.ne']

/-- On one interval any two local generators agree up to increasing affine rescaling. -/
private theorem affine_local (H : Axioms M) {p q a b : A} (hpq : p < q)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) {g h : A → ℝ}
    (G : LocalGen M (Icc a b) g) (J : LocalGen M (Icc a b) h) :
    ∃ r s : ℝ, 0 < r ∧ ∀ x ∈ Icc a b, h x = r * g x + s := by
  letI : Fact (a ≤ b) := ⟨hp.1.trans hp.2⟩
  letI := icc_nontrivial hpq hp hq
  -- Use compact uniqueness on the restricted functions.
  obtain ⟨r,s,hr,he⟩ := compact_affine_unique (H.restrict_laws a b)
    G.cont.restrict J.cont.restrict
    (fun x y hxy => G.strict x.property y.property hxy)
    (fun x y hxy => J.strict x.property y.property hxy)
    (G.restrict H) (J.restrict H)
  -- Return to ambient points by supplying their membership proofs.
  exact ⟨r,s,hr,fun x hx => he ⟨x,hx⟩⟩

/-- Two shared anchor values determine the entire local generator. -/
private theorem agree_local (H : Axioms M) {p q a b : A} (hpq : p < q)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) {g h : A → ℝ}
    (G : LocalGen M (Icc a b) g) (J : LocalGen M (Icc a b) h)
    (e₀ : h p = g p) (e₁ : h q = g q) :
    Set.EqOn h g (Icc a b) := by
  -- A positive affine transformation relates the functions.
  obtain ⟨r,s,_,he⟩ := affine_local H hpq hp hq G J
  have hr : r = 1 := by
    -- The separation of the anchor values forces unit slope.
    apply mul_right_cancel₀ (sub_pos.mpr (G.strict hp hq hpq)).ne'
    linarith [he p hp, he q hq]
  intro x hx
  subst r
  -- Agreement at just one anchor now forces zero shift.
  linarith [he p hp, he x hx]

/-- Glue compact-interval representations by fixing two common anchor values.
This handles half-open, open and unbounded intervals without endpoint limits. -/
theorem normalized_exists (H : Axioms M) {p q : A} (hpq : p < q) :
    ∃ g : A → ℝ, Continuous g ∧ StrictMono g ∧ g p = 0 ∧ g q = 1 ∧ Generates M g := by
  -- For each input take the smallest closed interval containing it and both anchors.
  let a := fun x => min x p
  let b := fun x => max x q
  have hp (x) : p ∈ Icc (a x) (b x) := ⟨min_le_right _ _,hpq.le.trans (le_max_right _ _)⟩
  have hq (x) : q ∈ Icc (a x) (b x) := ⟨(min_le_right _ _).trans hpq.le,le_max_right _ _⟩
  -- Choose one normalized coordinate per interval. Use its value at the input that selected it.
  choose f hf hf₀ hf₁ using fun x => local_exists H hpq (hp x) (hq x)
  let g := fun x => f x x
  have onIntervals (l u : A) : LocalGen M (Icc l u) g := by
    -- Compare all these choices on a test interval by expanding that interval to contain the anchors.
    obtain ⟨h,hs,h0,h1⟩ := local_exists H hpq
      (show p ∈ Icc (a l) (b u) from ⟨(hp l).1, (hp u).2⟩) ⟨(hq l).1,(hq u).2⟩
    have he : EqOn g h (Icc l u) := by
      intro x hx
      -- Each smaller interval lies in the expanded one.
      have hsub : Icc (a x) (b x) ⊆ Icc (a l) (b u) :=
        Icc_subset_Icc (min_le_min_right _ hx.1) (max_le_max_right _ hx.2)
      -- Agreement at both anchors forces equality at the input.
      exact agree_local H hpq (hp x) (hq x) (hs.mono hsub) (hf x)
        ((hf₀ x).trans h0.symm) ((hf₁ x).trans h1.symm) (show x ∈ Icc (a x) (b x) from
          ⟨min_le_left _ _,le_max_left _ _⟩)
    have hloc := hs.mono (Icc_subset_Icc (min_le_left l p) (le_max_left u q))
    -- Transfer the three local properties from the larger interval.
    refine ⟨hloc.cont.congr he, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [he hx, he hy]
      exact hloc.strict hx hy hxy
    · intro ι _ _ x hx
      -- Internality keeps the output in range as well as the sample.
      rw [he (H.internal x hx), hloc.gen x hx]
      exact congrArg (fun z : ι → ℝ => avg z) (funext fun i => (he (hx i)).symm)
  refine ⟨g, ?_, ?_, hf₀ p, hf₁ q, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    -- A closed interval neighborhood supplies continuity at an arbitrary point.
    obtain ⟨l,u,hx,hm,_⟩ := exists_Icc_mem_subset_of_mem_nhds (Filter.univ_mem (f := 𝓝 x))
    exact ((onIntervals l u).cont x hx).continuousAt hm
  · intro x y hxy
    -- For strict increase the two compared points themselves suffice as endpoints.
    exact (onIntervals x y).strict (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  · intro ι _ _ x
    -- Every finite nonempty sample fits between its least and greatest entries.
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image x univ_nonempty
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image x univ_nonempty
    exact (onIntervals (x i) (x j)).gen x fun k => ⟨hi k (mem_univ _),hj k (mem_univ _)⟩

variable [Nontrivial A]

/-- Kolmogorov–Nagumo characterization for arbitrary arities on an ordered space
with compact closed intervals. This includes the real line and real intervals. -/
theorem representation_iff : Axioms M ↔
    ∃ g : A → ℝ, Continuous g ∧ StrictMono g ∧ Generates M g := by
  constructor
  · intro H
    -- Two distinct points supply anchors in the required order.
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    obtain ⟨g,gc,gs,_,_,gg⟩ := normalized_exists H (min_lt_max.mpr hxy)
    exact ⟨g,gc,gs,gg⟩
  · rintro ⟨_,hc,hs,hg⟩
    -- A continuous strictly increasing coordinate transfers the averaging laws directly.
    exact hg.axioms hc hs

/-- Two increasing representations of the same family differ by a positive
affine change of coordinates. -/
theorem affine_unique {g h : A → ℝ}
    (gc : Continuous g) (hc : Continuous h) (gs : StrictMono g) (hs : StrictMono h)
    (gg : Generates M g) (hg : Generates M h) :
    ∃ r s : ℝ, 0 < r ∧ ∀ x, h x = r * g x + s := by
  -- Fix the two anchors once so the slope and intercept will be independent of the input.
  obtain ⟨u,v,huv⟩ := exists_pair_ne A
  let p := min u v
  let q := max u v
  have hpq : p < q := min_lt_max.mpr huv
  -- Use the ratio of the anchor spans as the slope.
  let r := (h q - h p) / (g q - g p)
  let s := h p - r * g p
  have hd := sub_pos.mpr (gs hpq)
  have hr : 0 < r := div_pos (sub_pos.mpr (hs hpq)) hd
  -- The adjusted coordinate retains the three generator properties.
  let k := fun x => r * g x + s
  have kc : Continuous k := (continuous_const.mul gc).add continuous_const
  have ks : StrictMono k := fun _ _ h' => add_lt_add_left (mul_lt_mul_of_pos_left (gs h') hr) _
  have kg : Generates M k := gg.affine r s
  refine ⟨r,s,hr,?_⟩
  intro x
  -- For each new input restrict both functions to an interval containing it and both anchors.
  let l := min x p
  let t := max x q
  have H := gg.axioms gc gs
  have hp : p ∈ Icc l t := ⟨min_le_right _ _,hpq.le.trans (le_max_right _ _)⟩
  have hq : q ∈ Icc l t := ⟨(min_le_right _ _).trans hpq.le,le_max_right _ _⟩
  have hK : LocalGen M (Icc l t) k := ⟨kc.continuousOn,ks.strictMonoOn _,fun y _ => kg y⟩
  have hJ : LocalGen M (Icc l t) h := ⟨hc.continuousOn,hs.strictMonoOn _,fun y _ => hg y⟩
  -- Local uniqueness reduces the comparison to checking the two anchor values.
  refine agree_local H hpq hp hq hK hJ ?_ ?_ (show x ∈ Icc l t from
    ⟨min_le_left _ _,le_max_left _ _⟩)
  · dsimp [k,s]
    ring
  -- At the upper anchor cancel the positive denominator of the slope.
  · have hh : r * (g q - g p) = h q - h p := div_mul_cancel₀ _ hd.ne'
    dsimp only [k,s]
    linarith

end Extension

section Blocks

/-- Any nonempty subsample can be replaced by copies of its own mean without
changing the mean of the entire sample. The embedding names the positions. -/
def Substitutes (M : Family A) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (e : κ ↪ ι) (x y : ι → A), (∀ j, y (e j) = M.eval (x ∘ e)) →
      (∀ i, i ∉ Set.range e → y i = x i) → M.eval y = M.eval x

omit [LinearOrder A] [TopologicalSpace A] in
/-- The transformed block sum stays unchanged when every member is replaced by the block mean. -/
theorem Generates.substitutes {g : A → ℝ} (h : Generates M g) (hi : Function.Injective g) :
    Substitutes M := by
  intro ι κ _ _ _ _ e x y hy hx
  -- Injectivity reduces equality to the transformed averages.
  apply hi
  rw [h, h]
  unfold avg
  congr 1
  apply sub_eq_zero.mp
  simp only [Function.comp_apply, ← Finset.sum_sub_distrib]
  -- Outside the block every difference is zero.
  have he : (∑ i ∈ Finset.univ.map e, (g (y i) - g (x i))) =
      ∑ i, (g (y i) - g (x i)) := by
    apply Finset.sum_subset (subset_univ _)
    intro i _ hn
    rw [hx i (by simpa [Finset.mem_map, Set.mem_range] using hn),sub_self]
  -- Reindex the remaining terms by the block itself.
  rw [← he, sum_map]
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [hy, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Repeating the transformed average once per entry restores the original sum.
  rw [h (x ∘ e), avg, mul_div_cancel₀ _ hk]
  exact sub_self _

/-- The classical assumptions with arbitrary block substitution. -/
structure KN (M : Family A) : Prop where
  cont : ∀ (ι : Type) [Fintype ι] [Nonempty ι], Continuous (M.eval (ι := ι))
  strict : ∀ (ι : Type) [Fintype ι] [Nonempty ι], StrictMono (M.eval (ι := ι))
  const : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a : A), M.eval (fun _ : ι => a) = a
  relabel : ∀ {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (e : ι ≃ κ) (x : κ → A), M.eval (fun i => x (e i)) = M.eval x
  blocks : Substitutes M

omit [LinearOrder A] [TopologicalSpace A] in
/-- Apply block substitution to the rows in turn until the entire array consists of row means. -/
private theorem rows_replace (h : Substitutes M) (x : ι × κ → A) :
    M.eval (fun z : ι × κ => M.eval (fun j => x (z.1,j))) = M.eval x := by
  classical
  -- Keep an explicit set of rows already replaced.
  let edit (s : Finset ι) (z : ι × κ) :=
    if z.1 ∈ s then M.eval (fun j => x (z.1,j)) else x z
  have he (s : Finset ι) : M.eval (edit s) = M.eval x := by
    induction s using Finset.induction_on with
    | empty => simp [edit]
    | @insert i s hi ih =>
      -- Embed the next row by fixing the first coordinate.
      let e : κ ↪ ι × κ := ⟨fun j => (i,j),fun _ _ hij => congrArg Prod.snd hij⟩
      refine Eq.trans (h e (edit s) (edit (insert i s)) ?_ ?_) ih
      · intro j
        -- The row is new, so the sample there is still the original row.
        have hz : edit s ∘ e = fun k => x (i,k) := by
          funext k
          simp [edit,e,hi]
        rw [hz]
        simp [edit,e]
      · rintro ⟨k,j⟩ hn
        -- An entry outside this row is unaffected by adding it to the set.
        have hki : k ≠ i := fun hk => hn ⟨j,by simp [e,hk]⟩
        simp [edit,hki]
  -- Finally select every row.
  simpa [edit] using he univ

/-- Replacing all rows, then all columns, proves rectangular decomposition. -/
theorem KN.toAxioms (H : KN M) : Axioms M := by
  refine ⟨H.cont, H.strict, H.const, H.relabel, ?_⟩
  intro ι κ _ _ _ _ x
  let r := fun i => M.eval (fun j => x (i,j))
  -- Replace rows, then transpose. Each row of the new array lists the same row means.
  have he : M.eval (fun t : ι × κ => r t.1) = M.eval x := rows_replace H.blocks x
  rw [← he, ← H.relabel (Equiv.prodComm κ ι) (fun t : ι × κ => r t.1)]
  -- Replacing those rows gives a constant array.
  have hh := rows_replace H.blocks (fun t : κ × ι => r t.2)
  exact hh.symm.trans (H.const (κ × ι) (M.eval r))

/-- With the stated space assumptions and the other four family axioms, equal-row averaging implies arbitrary block substitution. -/
theorem Axioms.toKN [OrderTopology A] [CompactIccSpace A] [Nontrivial A]
    (H : Axioms M) : KN M := by
  -- Obtain an increasing coordinate before using its block sum identity.
  obtain ⟨_,_,hs,hg⟩ := representation_iff.mp H
  exact ⟨H.cont,H.strict,H.const,H.relabel,hg.substitutes hs.injective⟩

/-- A continuous strictly increasing coordinate transfers both the basic laws and full substitution. -/
theorem Generates.kn [OrderTopology A] {g : A → ℝ} (h : Generates M g)
    (hc : Continuous g) (hs : StrictMono g) : KN M := by
  have H := h.axioms hc hs
  exact ⟨H.cont,H.strict,H.const,H.relabel,h.substitutes hs.injective⟩

/-- The classical Kolmogorov–Nagumo theorem with arbitrary block substitution.
Strictly decreasing generators are covered by negating them. -/
theorem kolmogorov_nagumo [OrderTopology A] [CompactIccSpace A] [Nontrivial A] :
    KN M ↔ ∃ g : A → ℝ, Continuous g ∧ StrictMono g ∧ Generates M g := by
  -- Forward use the row law. In reverse use the coordinate to get full block substitution.
  refine ⟨fun H => representation_iff.mp H.toAxioms, ?_⟩
  rintro ⟨_,hc,hs,hg⟩
  exact hg.kn hc hs

/-- Explicit version on any nondegenerate real interval, including open and
unbounded intervals, with its ordinary subspace topology. -/
theorem real_interval (s : Set ℝ) [Set.OrdConnected s] (hnt : s.Nontrivial) (F : Family s) :
    KN F ↔ ∃ g : s → ℝ, Continuous g ∧ StrictMono g ∧ Generates F g := by
  -- Two distinct members give nontriviality of the subtype.
  obtain ⟨x,hx,y,hy,hne⟩ := hnt
  letI : Nontrivial s := ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hne (congrArg Subtype.val h)⟩⟩
  letI : CompactIccSpace s := by
    constructor
    intro a b
    -- The interval between any two of its members maps onto an ordinary compact real interval.
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_subtype_val_Icc]
    exact isCompact_Icc
  exact kolmogorov_nagumo

end Blocks

/-- A continuous strictly decreasing coordinate is admissible too. -/
theorem Generates.kn_of_anti [OrderTopology A] {g : A → ℝ} (hg : Generates M g)
    (hc : Continuous g) (hs : StrictAnti g) : KN M := by
  -- Negation makes the coordinate increasing and preserves its averaging equation.
  have hh : Generates M (fun a => -g a) := by
    intro ι _ _ x
    simpa using hg.affine (-1) 0 x
  exact hh.kn hc.neg (fun _ _ h => neg_lt_neg (hs h))

/-- Fixing the images of two ordered points makes the generator unique. -/
theorem KN.normalized_unique [OrderTopology A] [CompactIccSpace A] [Nontrivial A]
    (H : KN M) {p q : A} (hpq : p < q) :
    ∃! g : A → ℝ, Continuous g ∧ StrictMono g ∧ g p = 0 ∧ g q = 1 ∧ Generates M g := by
  -- Use the glued generator for existence.
  obtain ⟨g,gc,gs,gp,gq,gg⟩ := normalized_exists H.toAxioms hpq
  refine ⟨g, ⟨gc,gs,gp,gq,gg⟩, ?_⟩
  rintro h ⟨hc,hs,hp,hq,hg⟩
  -- Affine uniqueness first leaves two unknowns. The two prescribed values determine each in turn.
  obtain ⟨r,s,_,he⟩ := affine_unique gc hc gs hs gg hg
  have h0 : s = 0 := by simpa [gp,hp] using (he p).symm
  have h1 : r = 1 := by simpa [gq,hq,h0] using (he q).symm
  funext x
  simpa [h0,h1] using he x

section GrossmanKatz

variable {B : Type}

/-- The all-arity equal-weight family already in the Grossman–Katz library. -/
def ofScale (β : GK.Scale B) : Family B where
  eval x := GK.Means.mean β Finset.univ x

/-- In KN terminology the generator is the *decoder* of a GK scale. -/
theorem ofScale_generates (β : GK.Scale B) : Generates (ofScale β) β.symm := by
  intro ι _ _ x
  simp [ofScale, GK.Means.decode_mean, avg]

/-- Block replacement holds algebraically even when decoded order differs from
the ambient order. -/
theorem ofScale_substitutes (β : GK.Scale B) : Substitutes (ofScale β) :=
  Generates.substitutes (ofScale_generates β) β.symm.injective

/-- If the decoder is a continuous increasing coordinate in the ambient order,
the generated family satisfies all the classical conditions. -/
theorem ofScale_kn [LinearOrder B] [TopologicalSpace B] [OrderTopology B]
    (β : GK.Scale B) (hc : Continuous β.symm) (hs : StrictMono β.symm) :
    KN (ofScale β) :=
  Generates.kn (ofScale_generates β) hc hs

/-- The ordinary geometric mean on positive reals satisfies the classical axioms. -/
theorem geometric_kn : KN (ofScale GK.geometric) := by
  -- The positive reals inherit their order topology. The decoder is logarithm there.
  letI : OrderTopology GK.Pos := inferInstanceAs (OrderTopology (Set.Ioi (0:ℝ)))
  apply ofScale_kn
  · exact continuous_iff_continuousAt.mpr fun x =>
      continuous_subtype_val.continuousAt.log x.property.ne'
  · exact fun x _ h => Real.log_lt_log x.property h

/-- If a KN representation has a GK decoder, the entire family agrees with
the library implementation, sample by sample. -/
theorem Generates.eq_mean {F : Family B} (β : GK.Scale B) (h : Generates F β.symm)
    (x : ι → B) : F.eval x = GK.Means.mean β Finset.univ x := by
  exact β.symm.injective ((h x).trans ((ofScale_generates β) x).symm)

end GrossmanKatz
end GK.QuasiArithmetic
