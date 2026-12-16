import Discovery.SharpRate

/-! Checking a proposed resistance table on a finite symmetric network.
An ordered pair receives half its undirected conductance. -/
noncomputable section
namespace Discovery.Green
open Finset Real GK GK.EntropyMixing
open Discovery.Entropy (energy Controls PairControl)

variable {I : Type*} [Fintype I]
omit [Fintype I] in
def weight (A : I → I → ℝ) (e : I × I) : ℝ := A e.1 e.2 / 2
def lap (A : I → I → ℝ) (f : I → ℝ) (k : I) : ℝ :=
  ∑ l, A k l*(f k-f l)

def form (A : I → I → ℝ) (f g : I → ℝ) : ℝ :=
  ∑ e : I × I, weight A e * (f e.1-f e.2) * (g e.1-g e.2)

variable {A : I → I → ℝ}

omit [Fintype I] in
theorem weight_nn (nn : ∀ i j, 0 ≤ A i j) (e : I × I) : 0 ≤ weight A e :=
  div_nonneg (nn _ _) (by norm_num)

theorem parts (sym : ∀ i j, A i j = A j i) (f g : I → ℝ) :
    form A f g = ∑ k, f k * lap A g k := by
  let F := fun i j => f i * (A i j * (g i-g j))
  have point (i j : I) : weight A (i,j) * (f i-f j) * (g i-g j) =
      (F i j + F j i) / 2 := by
    simp only [weight,F]
    rw [sym j i]
    ring
  have swap : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := sum_comm
  have hh : (∑ k, f k * lap A g k) = ∑ i, ∑ j, F i j := by
    simp only [lap,Finset.mul_sum,F]
  rw [form,Fintype.sum_prod_type,hh]
  simp only [point,← sum_div,sum_add_distrib,swap]
  ring

theorem form_sq (nn : ∀ i j, 0 ≤ A i j) (f g : I → ℝ) :
    form A f g ^ 2 ≤ energy Prod.fst Prod.snd (weight A) f *
      energy Prod.fst Prod.snd (weight A) g := by
  let v (z : I → ℝ) (e : I × I) := √(weight A e)*(z e.1-z e.2)
  have vv (z : I → ℝ) : (∑ e, (v z e)^2) = energy Prod.fst Prod.snd (weight A) z := by
    apply sum_congr rfl
    intro e _
    simp only [v,mul_pow,sq_sqrt (weight_nn nn e)]
  have cross : (∑ e, v f e * v g e) = form A f g := by
    apply sum_congr rfl
    intro e _
    unfold v
    rw [mul_mul_mul_comm,← sq,sq_sqrt (weight_nn nn e),mul_assoc]
  rw [← vv,← vv,← cross]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

variable [DecidableEq I]
def delta (i k : I) : ℝ := if i = k then 1 else 0

theorem dual (sym : ∀ i j, A i j = A j i) {i j : I} {g : I → ℝ}
    (eq : ∀ k, lap A g k = delta i k - delta j k) (f : I → ℝ) :
    form A f g = f i - f j := by
  rw [parts sym]
  simp only [eq,delta,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]

/-- A potential solving the unit current equation has drop equal to the
sharp two-vertex resistance. -/
theorem drop_control (sym : ∀ i j, A i j = A j i) (nn : ∀ i j, 0 ≤ A i j)
    {i j : I} {g : I → ℝ} (eq : ∀ k, lap A g k = delta i k - delta j k) :
    PairControl Prod.fst Prod.snd (weight A) i j (g i-g j) ∧
      energy Prod.fst Prod.snd (weight A) g = g i-g j := by
  have eg : energy Prod.fst Prod.snd (weight A) g = g i-g j := by
    rw [← dual sym eq g]
    simp only [energy,form,sq,mul_assoc]
  refine ⟨fun f => ?_,eg⟩
  have h := form_sq nn f g
  rw [dual sym eq,eg,mul_comm] at h
  exact h

def drop (G : I → I → ℝ) (i j : I) := (G i i-G j i)-(G i j-G j j)

omit [DecidableEq I] in
theorem lap_sub (A : I → I → ℝ) (f g : I → ℝ) (k : I) :
    lap A (fun l => f l-g l) k = lap A f k - lap A g k := by
  unfold lap
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem controls_iff (sym : ∀ i j, A i j = A j i) (nn : ∀ i j, 0 ≤ A i j)
    {G : I → I → ℝ} {c R : ℝ} (hG : ∀ i k, lap A (G i) k = delta i k-c)
    (bound : ∀ i j, drop G i j ≤ R) (hit : ∃ i j, drop G i j = R) (pos : 0 < R)
    (r : ℝ) : Controls Prod.fst Prod.snd (weight A) r ↔ R ≤ r := by
  let g := fun i j k => G i k-G j k
  have h (i j k : I) : lap A (g i j) k = delta i k-delta j k := by
    rw [show g i j = (fun l => G i l-G j l) from rfl,lap_sub,hG,hG]
    ring
  constructor
  · obtain ⟨i,j,eq⟩ := hit
    intro cert
    have ht := cert (g i j) i j
    have ee := (drop_control sym nn (h i j)).2
    change g i j i - g i j j = R at eq
    rw [ee,eq,sq] at ht
    exact le_of_mul_le_mul_right ht pos
  · intro hr f i j
    exact ((drop_control sym nn (h i j)).1 f).trans
      (mul_le_mul_of_nonneg_right ((bound i j).trans hr)
        (Discovery.Entropy.energy_nonneg _ _ (weight_nn nn) f))

omit [DecidableEq I] in
theorem rate_of_controls (nn : ∀ i j, 0 ≤ A i j) {R ρ : ℝ} (rp : 0 < R)
    (crit : ∀ r, Controls Prod.fst Prod.snd (weight A) r ↔ R ≤ r)
    {test : (I → ℝ) → (I → Pos) → Prop} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Discovery.Entropy.Near ρ u → test p u) :
    Discovery.Entropy.StrictInf (Discovery.Entropy.rates Prod.fst Prod.snd (weight A) test) (8/R) := by
  unfold Discovery.Entropy.rates
  have hw := weight_nn nn
  refine Discovery.Entropy.rate_lemma rp ?_ ?_ ?_
  · exact fun x => Discovery.Entropy.prod_nonneg _ _ hw x.2
  · intro x m p
    obtain ⟨ub,eq⟩ := Discovery.Entropy.uniform_upper hw rp.le ((crit _).mpr le_rfl) m.1
    exact ub.lt_of_ne fun e => p.ne' (eq e)
  · intro d hd H
    exact (crit d).mp ((Discovery.Entropy.local_positive_iff _ _ hw hd hr).mp fun p u pos norm small =>
      H (p,u) ⟨norm,incl p u pos small⟩)
end Discovery.Green
