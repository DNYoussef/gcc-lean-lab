import GKResearchBridges
import GKRelatives.Gasket

/-!
# Entropy decay on all finite Sierpiński gasket graphs

For positive normalized densities, the renormalized dissipation dominates
3/2 times the relative entropy, independently of graph level or vertex
probability weights. The proof combines the scalar logarithmic mean estimate
with harmonic defect control at each refinement. It also gives a general
finite-network criterion using an oscillation inequality.

For the time-dependent bound, the input is a positive solution of the weak
graph heat equation, normalized initially. The proof derives conservation
of mass and the entropy identity, then gives decay estimates for entropy
and squared total variation. A level-n edge has conductance (5/3)^n in
renormalized time and 1/(6·3ⁿ) in the physical-time version.
Existence of solutions, optimality of the rate and passage to a continuum
limit are outside the scope of this module.
-/

noncomputable section
open Finset Real GK.Gasket
namespace GK.EntropyMixing

/-- Relative entropy when p is a probability and u a density relative to p. -/
def entropy {ι : Type*} (s : Finset ι) (p : ι → ℝ) (u : ι → Pos) :=
  ∑ i ∈ s, p i * ((u i).val * log (u i).val)

/-- A probability weight and a density with unit mass on a finite set. -/
structure Normalized {ι : Type*} (s : Finset ι) (p : ι → ℝ) (u : ι → Pos) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ p i
  prob : ∑ i ∈ s, p i = 1
  mass : ∑ i ∈ s, p i * (u i).val = 1

/-- Entropy is controlled by the squared oscillation of the square root.
No lower bound on the vertex weights appears in this estimate. -/
theorem entropy_le_osc {ι : Type*} {s : Finset ι} {p : ι → ℝ} {u : ι → Pos}
    (h : Normalized s p u) {C : ℝ}
    (hosc : ∀ i ∈ s, ∀ j ∈ s, (√(u i).val - √(u j).val)^2 ≤ C) :
    entropy s p u ≤ C := by
  have hs : s.Nonempty := by
    by_contra h'
    have he := h.prob
    rw [not_nonempty_iff_eq_empty.mp h', sum_empty] at he
    exact zero_ne_one he
  obtain ⟨m, hm, hmin⟩ := s.exists_min_image (fun i => (u i).val) hs
  obtain ⟨M, hM, hmax⟩ := s.exists_max_image (fun i => (u i).val) hs
  let a := (u m).val
  let b := (u M).val
  calc
    _ ≤ ∑ i ∈ s, (p i * (u i).val * (a+b-1) - p i * (a*b)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (u i).property)
        (u i).property.le
      have hq := mul_nonneg (sub_nonneg.mpr (hmin i hi)) (sub_nonneg.mpr (hmax i hi))
      rw [mul_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (h.nonneg i hi)
      dsimp [a,b]
      linarith
    _ = (a+b-1) - a*b := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, h.mass, h.prob, one_mul, one_mul]
    _ ≤ (√b - √a)^2 := by
      have ha : (√a)^2 = a := sq_sqrt (u m).property.le
      have hb : (√b)^2 = b := sq_sqrt (u M).property.le
      have hab : (√a * √b)^2 = a * b := by rw [mul_pow, ha, hb]
      nlinarith only [ha, hb, hab, sq_nonneg (√a * √b - 1)]
    _ ≤ C := hosc M hM m hm

/-- General network form. A quadratic resistance diameter estimate implies an
entropy-production bound, including unequal edge conductances. -/
theorem network {ι κ : Type*} {s : Finset ι} {p : ι → ℝ} {u : ι → Pos}
    (h : Normalized s p u) (edges : Finset κ) (src dst : κ → ι) (w : κ → ℝ)
    (hw : ∀ e ∈ edges, 0 ≤ w e) {R : ℝ} (hR : 0 ≤ R)
    (hres : ∀ f : ι → ℝ, ∀ i ∈ s, ∀ j ∈ s,
      (f i - f j)^2 ≤ R * ∑ e ∈ edges, w e * (f (dst e) - f (src e))^2) :
    4 * entropy s p u ≤ R * ∑ e ∈ edges, w e * (Research.mobility (u (src e)) (u (dst e)) *
      (log (u (dst e)).val - log (u (src e)).val)^2) := by
  have he := entropy_le_osc h (hres fun i => √(u i).val)
  have hd := Research.network_dissipation edges w (u ∘ src) (u ∘ dst) hw
  dsimp only [Function.comp_apply] at hd
  linarith only [he, mul_le_mul_of_nonneg_left hd hR]

/-- First graph level at which a shared vertex appears. -/
def birth : Vertex → ℕ
  | .outer _ => 0
  | .junction w _ => depth w + 1

private theorem boundary_birth (w : Cell) :
    birth (vertices w).a ≤ depth w ∧ birth (vertices w).b ≤ depth w ∧
    birth (vertices w).c ≤ depth w := by
  induction w with
  | root => simp [vertices, birth, depth]
  | first w ih | second w ih | third w ih =>
    simp only [vertices, birth, depth] at *
    omega

private theorem outer_pair (x : Values) (i j : Corner) :
    (atCorner x i - atCorner x j)^2 ≤ (2/3:ℝ) * energy x := by
  have hx := energy_nonneg x
  unfold energy at *
  cases i <;> cases j <;> simp only [atCorner] <;>
    linarith only [hx, sq_nonneg (x.a+x.b-2*x.c), sq_nonneg (x.b+x.c-2*x.a),
      sq_nonneg (x.c+x.a-2*x.b)]

private theorem initial (x : Values) :
    ∃ c : ℝ, ∀ i : Corner, (atCorner x i - c)^2 ≤ (1/6:ℝ) * energy x := by
  let s : Finset Corner := {.a,.b,.c}
  have hs (i : Corner) : i ∈ s := by cases i <;> simp [s]
  have hne : s.Nonempty := ⟨.a, hs _⟩
  obtain ⟨lo, _, ha⟩ := s.exists_min_image (atCorner x) hne
  obtain ⟨hi, _, hb⟩ := s.exists_max_image (atCorner x) hne
  refine ⟨(atCorner x lo + atCorner x hi) / 2, fun i => ?_⟩
  refine (sq_le_sq' (b := (atCorner x hi - atCorner x lo) / 2)
    (by linarith [ha i (hs i)]) (by linarith [hb i (hs i)])).trans ?_
  linarith [outer_pair x hi lo]

private theorem harmonic_bound {x : Values} {c r : ℝ}
    (ha : |x.a-c| ≤ r) (hb : |x.b-c| ≤ r) (hc : |x.c-c| ≤ r) (i : Corner) :
    |atCorner (Gasket.harmonic x) i - c| ≤ r := by
  rw [abs_le] at *
  cases i <;> dsimp [atCorner, Gasket.harmonic] <;> constructor <;> linarith

private theorem defect_bound (x y : Values) (i : Corner) :
    (atCorner y i - atCorner (Gasket.harmonic x) i)^2 ≤ (1/3:ℝ) * defect x y := by
  let d := diff y (Gasket.harmonic x)
  have hd : ∀ j, atCorner y j - atCorner (Gasket.harmonic x) j = atCorner d j := by
    intro j
    cases j <;> rfl
  rw [hd]
  change (atCorner d i)^2 ≤ (1/3:ℝ) * (energy d + 2 * dot d d)
  unfold energy dot
  cases i <;> simp only [atCorner] <;>
    linarith only [sq_nonneg (d.a-2*d.b), sq_nonneg (d.a-2*d.c), sq_nonneg (d.b-2*d.a),
      sq_nonneg (d.b-2*d.c),sq_nonneg (d.c-2*d.a), sq_nonneg (d.c-2*d.b),
      sq_nonneg (d.a-d.b), sq_nonneg (d.b-d.c), sq_nonneg (d.c-d.a),
      sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]

private theorem weighted_sq {x y A B E D : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : x^2 ≤ A*E) (hy : y^2 ≤ B*D) :
    (x+y)^2 ≤ (A+B)*(E+D) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ B * (A+B) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ A * (A+B) by positivity), sq_nonneg (B*x - A*y)]

private def coeff (n : ℕ) := 2/3 - (1/2:ℝ) * (3/5:ℝ)^n

private theorem coeff_next (n : ℕ) :
    coeff (n+1) = coeff n + (1/3:ℝ)*(3/5:ℝ)^(n+1) := by
  unfold coeff
  rw [pow_succ]
  ring

private theorem coeff_pos (n : ℕ) : 0 < coeff n := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih => rw [coeff_next]; positivity

private theorem energy_nonneg' (u : Data) (n : ℕ) : 0 ≤ graphEnergy u n :=
  mul_nonneg (by positivity) (levelSum_nonneg (fun v => energy_nonneg (boundary u v)) n .root)

private theorem radius_bound (u : Data) (n : ℕ) :
    ∃ c : ℝ, ∀ v : Vertex, birth v ≤ n →
      (u v - c)^2 ≤ coeff n * graphEnergy u n := by
  induction n with
  | zero =>
    obtain ⟨c,hc⟩ := initial (boundary u .root)
    refine ⟨c, ?_⟩
    intro v hv
    rw [graphEnergy_zero, show coeff 0 = 1 / 6 by norm_num [coeff]]
    cases v with
    | outer i => cases i <;> first | exact hc .a | exact hc .b | exact hc .c
    | junction w i => simp [birth] at hv
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c, ?_⟩
    intro v hv
    by_cases h : birth v ≤ n
    · refine (hc v h).trans (mul_le_mul ?_ (graphEnergy_mono u (Nat.le_succ n))
        (energy_nonneg' _ _) (coeff_pos _).le)
      rw [coeff_next]
      exact le_add_of_nonneg_right (by positivity)
    cases v with
    | outer i => simp [birth] at h
    | junction w i =>
      change ¬depth w + 1 ≤ n at h
      change depth w + 1 ≤ n+1 at hv
      have hw : depth w = n := by omega
      subst n
      obtain ⟨ha,hb,hd⟩ := boundary_birth w
      let A := coeff (depth w) * graphEnergy u (depth w)
      have hA : 0 ≤ A := mul_nonneg (coeff_pos _).le (energy_nonneg' _ _)
      let H := atCorner (Gasket.harmonic (boundary u w)) i
      have hh : |H-c| ≤ √A := harmonic_bound (x := boundary u w)
        (abs_le_sqrt (hc _ ha)) (abs_le_sqrt (hc _ hb)) (abs_le_sqrt (hc _ hd)) i
      have hx : (H-c)^2 ≤ A := by
        exact (sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2).trans_eq (sq_sqrt hA)
      have hlocal : defect (boundary u w) (mid u w) ≤ levelDefect u (depth w) := by
        simpa only [levelSum, zero_add, levelDefect] using
          subtree_le (fun v => defect_nonneg (boundary u v) (mid u v)) w 0
      have hy : (u (.junction w i) - H)^2 ≤ (1/3:ℝ)*(3/5:ℝ)^(depth w + 1) *
          ((5/3:ℝ)^(depth w+1) * levelDefect u (depth w)) := by
        rw [show u (.junction w i) = atCorner (mid u w) i by cases i <;> rfl]
        rw [← mul_assoc, mul_assoc (1/3:ℝ), ← mul_pow]
        norm_num
        exact (defect_bound _ _ _).trans (mul_le_mul_of_nonneg_left hlocal (by norm_num))
      rw [coeff_next, graphEnergy_next,
        show u (.junction w i)-c = H-c + (u (.junction w i)-H) by ring]
      exact weighted_sq (coeff_pos _) (by positivity) hx hy

/-- Uniform resistance diameter bound at every finite graph level. -/
theorem gasket_osc (u : Data) (n : ℕ) {v w : Vertex} (hv : birth v ≤ n) (hw : birth w ≤ n) :
    (u v - u w)^2 ≤ (8/3:ℝ) * graphEnergy u n := by
  obtain ⟨c,hc⟩ := radius_bound u n
  have he := energy_nonneg' u n
  have hK : coeff n ≤ 2/3 := sub_le_self _ (by positivity)
  linarith only [hc v hv, hc w hw, sq_nonneg (u v + u w - 2*c),
    mul_le_mul_of_nonneg_right hK he]

/-- Pairing of gradients on a single triangle, weighted by unit conductances. -/
def cross (f g : Data) (w : Cell) : ℝ :=
  let x := boundary f w
  let y := boundary g w
  (x.a-x.b)*(y.a-y.b) + (x.b-x.c)*(y.b-y.c) + (x.c-x.a)*(y.c-y.a)

/-- Renormalized bilinear energy on graph level n. -/
def form (f g : Data) (n : ℕ) := (5/3:ℝ)^n * levelSum (cross f g) n .root

/-- Relative entropy production in reversible diffusion. -/
def dissipation (u : Vertex → Pos) (n : ℕ) :=
  form (fun i => (u i).val) (fun i => log (u i).val) n

private theorem level_lower {f g : Cell → ℝ} (h : ∀ w, 4 * f w ≤ g w) (n : ℕ) (w : Cell) :
    4 * levelSum f n w ≤ levelSum g n w := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih =>
    simp only [levelSum, mul_add]
    exact add_le_add (add_le_add (ih _) (ih _)) (ih _)

/-- The edge estimate survives refinement and renormalization. -/
theorem gasket_dissipation (u : Vertex → Pos) (n : ℕ) :
    4 * graphEnergy (fun v => √(u v).val) n ≤ dissipation u n := by
  unfold dissipation form graphEnergy rawEnergy
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply level_lower
  intro w
  dsimp [cross,energy,boundary]
  linarith only [
    Research.sqrt_dissipation (u (vertices w).b) (u (vertices w).a),
    Research.sqrt_dissipation (u (vertices w).c) (u (vertices w).b),
    Research.sqrt_dissipation (u (vertices w).a) (u (vertices w).c)]

/-- Uniform entropy production bound. The finite set s can contain all
vertices of level n, or any subset carrying the probability weights. -/
theorem gasket_entropy {s : Finset Vertex} {p : Data} {u : Vertex → Pos}
    (h : Normalized s p u) {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) :
    (3/2:ℝ) * entropy s p u ≤ dissipation u n := by
  have he := entropy_le_osc h fun i hi j hj =>
    gasket_osc (fun v => √(u v).val) n (hs i hi) (hs j hj)
  linarith only [he, gasket_dissipation u n]

/-- Weak form of the graph heat equation at time t. The array v gives the
derivatives of the densities, and the test function g is arbitrary. -/
structure HeatAt (s : Finset Vertex) (p : Data) (u : ℝ → Vertex → Pos)
    (v : Data) (n : ℕ) (t : ℝ) : Prop where
  deriv : ∀ i ∈ s, HasDerivAt (fun r => (u r i).val) (v i) t
  weak : ∀ g : Data, (∑ i ∈ s, p i * v i * g i) = -form (fun i => (u t i).val) g n

private theorem logarithmic_derivative (u : ℝ → Pos) {v t : ℝ}
    (h : HasDerivAt (fun r => (u r).val) v t) :
    HasDerivAt (fun r => (u r).val * log (u r).val)
      (v * (log (u t).val + 1)) t := by
  have hp := (u t).property.ne'
  apply (h.mul (h.log hp)).congr_deriv
  dsimp only
  field_simp <;> ring

private theorem form_add_one (f g : Data) (n : ℕ) :
    form f (fun i => g i + 1) n = form f g n := by
  have he : cross f (fun i => g i + 1) = cross f g := by
    funext w
    simp [cross, boundary]
  rw [form, form, he]

/-- The weak diffusion equation gives the exact entropy balance. -/
theorem HeatAt.entropy_deriv {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {v : Data} {n : ℕ} {t : ℝ} (ht : HeatAt s p u v n t) :
    HasDerivAt (fun r => entropy s p (u r)) (-dissipation (u t) n) t := by
  let g : Data := fun i => log (u t i).val
  have he := ht.weak (fun i => g i + 1)
  rw [form_add_one] at he
  unfold entropy
  rw [show -dissipation (u t) n = ∑ i ∈ s, p i * v i * (g i + 1) from he.symm]
  apply HasDerivAt.fun_sum
  intro i hi
  rw [mul_assoc]
  exact (logarithmic_derivative (fun r => u r i) (ht.deriv i hi)).const_mul (p i)

/-- Every positive normalized weak solution satisfies the same exponential
entropy-decay estimate on every finite level, in renormalized time. -/
theorem heat_decay {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ t ∈ Set.Icc a b, Normalized s p (u t))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt s p u v n t) :
    entropy s p (u b) ≤ exp (-(3/2) * (b-a)) * entropy s p (u a) := by
  let H := fun t => entropy s p (u t)
  let F := fun t => exp ((3/2) * t) * H t
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt F (exp ((3/2) * t) * ((3/2) * H t - dissipation (u t) n)) t := by
    obtain ⟨v,hv⟩ := heat t ht
    apply ((((hasDerivAt_id' t).const_mul (3/2)).exp).mul hv.entropy_deriv).congr_deriv
    dsimp [H]
    ring
  have hmono : AntitoneOn F (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr (gasket_entropy (hm t (interior_subset ht)) hs))
  have he := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  apply le_of_mul_le_mul_left _ (exp_pos ((3/2) * b))
  rw [← mul_assoc, ← exp_add, show (3/2)*b + -(3/2)*(b-a) = (3/2)*a by ring]
  exact he

private theorem level_zero (n : ℕ) (w : Cell) : levelSum (fun _ => 0) n w = 0 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [levelSum, ih]

/-- The constant test function in the weak equation forces mass conservation. -/
theorem HeatAt.mass_deriv {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {v : Data} {n : ℕ} {t : ℝ} (ht : HeatAt s p u v n t) :
    HasDerivAt (fun r => ∑ i ∈ s, p i * (u r i).val) 0 t := by
  have he := ht.weak (fun _ => 1)
  have hc : cross (fun i => (u t i).val) (fun _ => 1) = fun _ => 0 := by
    funext w
    simp [cross, boundary]
  simp only [mul_one, form, hc, level_zero, mul_zero, neg_zero] at he
  apply HasDerivAt.congr_deriv _ he
  exact HasDerivAt.fun_sum fun i hi => (ht.deriv i hi).const_mul (p i)

/-- Normalization at the initial time propagates through the interval. -/
theorem mass_conservation {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (ha : Normalized s p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt s p u v n t) :
    ∀ t ∈ Set.Icc a b, Normalized s p (u t) := by
  intro t ht
  rcases ht.1.eq_or_lt with he|hlt
  · rwa [← he]
  let M := fun r => ∑ i ∈ s, p i * (u r i).val
  have hd (r : ℝ) (hr : r ∈ Set.Icc a t) : HasDerivAt M 0 r := by
    obtain ⟨_, hv⟩ := heat r ⟨hr.1,hr.2.trans ht.2⟩
    exact hv.mass_deriv
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) hlt
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Set.Ioo_subset_Icc_self hr))
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  exact ⟨ha.nonneg, ha.prob, heq.trans ha.mass⟩

/-- Cells with a prescribed address length. -/
def cells : ℕ → Finset Cell
  | 0 => {.root}
  | n+1 => (cells n).image Cell.first ∪ (cells n).image Cell.second ∪ (cells n).image Cell.third

theorem mem_cells {w : Cell} {n : ℕ} : w ∈ cells n ↔ depth w = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [cells, depth]
  | succ n ih => cases w <;> simp [cells, depth, ih]

/-- The complete finite vertex set at resolution n. -/
def graphVertices : ℕ → Finset Vertex
  | 0 => {.outer .a,.outer .b,.outer .c}
  | n+1 => graphVertices n ∪
    (cells n).biUnion fun w => {.junction w .a,.junction w .b,.junction w .c}

theorem mem_graphVertices {v : Vertex} {n : ℕ} :
    v ∈ graphVertices n ↔ birth v ≤ n := by
  induction n generalizing v with
  | zero =>
    cases v with
    | outer i => cases i <;> simp [graphVertices,birth]
    | junction w i => simp [graphVertices,birth]
  | succ n ih =>
    cases v with
    | outer i => simp [graphVertices,ih,birth]
    | junction w i =>
      cases i <;> simp [graphVertices,ih,mem_cells,birth] <;> omega

/-- Full graph version. Only initial normalization is required. -/
theorem gasket_heat_decay {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    entropy (graphVertices n) p (u b) ≤
      exp (-(3/2) * (b-a)) * entropy (graphVertices n) p (u a) :=
  heat_decay (fun _ hi => mem_graphVertices.mp hi) hab (mass_conservation ha heat) heat

/-- Total variation from the reference probability p. -/
def variation {ι : Type*} (s : Finset ι) (p : ι → ℝ) (u : ι → Pos) :=
  (∑ i ∈ s, p i * |(u i).val - 1|) / 2

private theorem hellinger_point (x : ℝ) (hx : 0 < x) :
    (√x - 1)^2 ≤ x * log x - x + 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (sqrt_pos.mpr hx))
  rw [Real.log_inv, Real.log_sqrt hx.le] at h
  have he : x * (√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr hx).ne', Real.mul_self_sqrt hx.le]
  linarith only [Real.sq_sqrt hx.le, mul_le_mul_of_nonneg_left h hx.le, he]

/-- A convenient (nonsharp) bound converting entropy to total variation. -/
theorem variation_sq_le {ι : Type*} {s : Finset ι} {p : ι → ℝ} {u : ι → Pos}
    (h : Normalized s p u) : (variation s p u)^2 ≤ entropy s p u := by
  let f := fun i => √(p i) * |√(u i).val - 1|
  let g := fun i => √(p i) * (√(u i).val + 1)
  have hfg : ∑ i ∈ s, f i * g i = ∑ i ∈ s, p i * |(u i).val-1| := by
    refine sum_congr rfl fun i hi => ?_
    have he : |√(u i).val - 1| * (√(u i).val + 1) = |(u i).val - 1| := by
      calc
        _ = |√(u i).val - 1| * |√(u i).val + 1| := by rw [abs_of_pos (by positivity : 0 < √(u i).val + 1)]
        _ = _ := by
          rw [← abs_mul, mul_comm, ← sq_sub_sq, sq_sqrt (u i).property.le, one_pow]
    dsimp [f,g]
    rw [mul_mul_mul_comm, mul_self_sqrt (h.nonneg i hi), he]
  have hf : ∑ i ∈ s, f i ^ 2 ≤ entropy s p u := by
    calc
      _ ≤ ∑ i ∈ s, (p i * ((u i).val * log (u i).val) - p i * (u i).val + p i) := by
        refine sum_le_sum fun i hi => ?_
        dsimp only [f]
        rw [mul_pow,sq_sqrt (h.nonneg i hi), sq_abs]
        linarith only [mul_le_mul_of_nonneg_left (hellinger_point _ (u i).property) (h.nonneg i hi)]
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,h.mass,h.prob,sub_add_cancel]; rfl
  have hg : ∑ i ∈ s, g i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i ∈ s, (2 * (p i * (u i).val) + 2 * p i) := by
        refine sum_le_sum fun i hi => ?_
        dsimp only [g]
        rw [mul_pow,sq_sqrt (h.nonneg i hi)]
        have hl : (√(u i).val + 1)^2 ≤ 2 * (u i).val + 2 := by
          linarith [sq_sqrt (u i).property.le, sq_nonneg (√(u i).val - 1)]
        linarith only [mul_le_mul_of_nonneg_left hl (h.nonneg i hi)]
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.mass,h.prob]; norm_num
  have hc := sum_mul_sq_le_sq_mul_sq s f g
  rw [hfg] at hc
  have h₀ : 0 ≤ ∑ i ∈ s, f i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  unfold variation
  linarith only [hc, mul_le_mul_of_nonneg_left hg h₀, hf]

/-- The same certificate bounds the discrepancy of the evolving probability
from equilibrium in squared total variation. -/
theorem gasket_mixing {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    (variation (graphVertices n) p (u b))^2 ≤
      exp (-(3/2) * (b-a)) * entropy (graphVertices n) p (u a) :=
  (variation_sq_le (mass_conservation ha heat b (Set.right_mem_Icc.mpr hab))).trans
    (gasket_heat_decay hab ha heat)

/-- The physical-time weak equation with conductance 1/(6·3ⁿ) on every edge.
For the degree-proportional reference law this is the unit-rate walk. -/
structure PhysicalAt (p : Data) (u : ℝ → Vertex → Pos)
    (v : Data) (n : ℕ) (t : ℝ) : Prop where
  deriv : ∀ i ∈ graphVertices n, HasDerivAt (fun r => (u r i).val) (v i) t
  weak : ∀ g : Data, (∑ i ∈ graphVertices n, p i * v i * g i) =
    -((2*3*3^n : ℝ)⁻¹ * levelSum (cross (fun i => (u t i).val) g) n .root)

/-- Rescale a physical-time solution to the renormalized clock. -/
theorem PhysicalAt.rescale {p : Data} {u : ℝ → Vertex → Pos}
    {v : Data} {n : ℕ} {t : ℝ} (h : PhysicalAt p u v n ((6*5^n)*t)) :
    HeatAt (graphVertices n) p (fun r => u ((6*5^n)*r)) (fun i => v i * (6*5^n)) n t := by
  constructor
  · intro i hi
    simpa only [Function.comp_def, mul_one] using
      (h.deriv i hi).comp t ((hasDerivAt_id' t).const_mul (6*5^n))
  intro g
  have hs : ∑ i ∈ graphVertices n, p i * (v i * (6*5^n)) * g i =
      (6*5^n) * ∑ i ∈ graphVertices n, p i * v i * g i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs, h.weak, form, div_pow]
  field_simp <;> ring

/-- Physical-time entropy and squared total variation decay with rate
1/(4·5ⁿ). The statement only assumes normalization at the initial time. -/
theorem physical_mixing {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, PhysicalAt p u v n t) :
    let bound := exp (-(b-a)/(4*5^n)) * entropy (graphVertices n) p (u a)
    entropy (graphVertices n) p (u b) ≤ bound ∧
    (variation (graphVertices n) p (u b))^2 ≤ bound := by
  let k : ℝ := 6*5^n
  have hk : 0 < k := by unfold k; positivity
  let U := fun r => u (k*r)
  have hid (x : ℝ) : U (x/k) = u x := by unfold U; rw [mul_div_cancel₀ _ hk.ne']
  have h' : ∀ t ∈ Set.Icc (a/k) (b/k), ∃ v, HeatAt (graphVertices n) p U v n t := by
    intro t ht
    obtain ⟨v,hv⟩ := heat (k*t) ⟨(div_le_iff₀' hk).mp ht.1, (le_div_iff₀' hk).mp ht.2⟩
    exact ⟨_, hv.rescale⟩
  have hab' := div_le_div_of_nonneg_right hab hk.le
  have ha' : Normalized (graphVertices n) p (U (a/k)) := by rw [hid]; exact ha
  have he := gasket_heat_decay hab' ha' h'
  have ht := gasket_mixing hab' ha' h'
  have hrate : -(3/2:ℝ) * (b/k-a/k) = -(b-a)/(4*5^n) := by
    unfold k
    field_simp <;> ring
  rw [hrate,hid,hid] at he ht
  exact ⟨he,ht⟩

end GK.EntropyMixing
