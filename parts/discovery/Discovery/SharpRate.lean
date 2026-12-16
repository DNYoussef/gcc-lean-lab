import Discovery.Resistance

/-! The actual infimum, strict non-attainment, and local sharpness.
Every positive contrast radius suffices, however small. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

/-- This predicate records strict lower bound and arbitrarily close witnesses. -/
structure StrictInf (S : Set ℝ) (v : ℝ) : Prop where
  strict : ∀ r ∈ S, v < r
  approach : ∀ r, v < r → ∃ q ∈ S, q < r

theorem StrictInf.infimum {S : Set ℝ} {v : ℝ} (h : StrictInf S v) : sInf S = v := by
  have ne : S.Nonempty := by
    obtain ⟨r,m,_⟩ := h.approach (v+1) (by linarith)
    exact ⟨r,m⟩
  have low : v ∈ lowerBounds S := fun _ m => (h.strict _ m).le
  refine le_antisymm ?_ (le_csInf ne low)
  by_contra! large
  obtain ⟨r,m,bad⟩ := h.approach _ large
  exact not_le.mpr bad (csInf_le ⟨v,low⟩ m)

def Quotients {X : Type*} (use : X → Prop) (H D : X → ℝ) : Set ℝ :=
  {q | ∃ x : X, use x ∧ 0 < H x ∧ q = D x / H x}

theorem rate_lemma {X : Type*} {use : X → Prop} {H D : X → ℝ} {R : ℝ}
    (rp : 0 < R) (dp : ∀ x, 0 ≤ D x)
    (lower : ∀ x, use x → 0 < H x → 8*H x < R*D x)
    (necessary : ∀ C, 0 ≤ C → (∀ x, use x → 8*H x ≤ C*D x) → R ≤ C) :
    StrictInf (Quotients use H D) (8 / R) := by
  constructor
  · rintro _ ⟨x,h,p,rfl⟩
    rw [div_lt_div_iff₀ rp p,mul_comm (D x)]
    exact lower x h p
  · intro r hr
    have rpos := (div_pos (by norm_num : (0:ℝ)<8) rp).trans hr
    by_contra! hn
    have contradict := necessary (8/r) (by positivity) (by
      intro x hx
      by_cases p : 0 < H x
      · have g := hn (D x / H x) (show D x / H x ∈ Quotients use H D from ⟨x,hx,p,rfl⟩)
        have ge := (le_div_iff₀ p).mp g
        rw [div_mul_eq_mul_div,le_div_iff₀ rpos]
        linarith only [mul_le_mul_of_nonneg_left ge (show (0:ℝ) ≤ 8 by norm_num)]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt p))
          (mul_nonneg (by positivity) (dp x)))
    have a := (le_div_iff₀ rpos).mp contradict
    have b := (div_lt_iff₀ rp).mp hr
    linarith

variable {V E : Type*} [Fintype E] {a b : E → V} {w : E → ℝ} {i j : V} {ρ C : ℝ}

def Near (ρ : ℝ) (u : V → Pos) : Prop := ∀ k, |(u k).val-1| ≤ ρ

theorem local_pair_iff (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (ne : i ≠ j) (hp : 0 < ρ) :
    (∀ u, (u i : Pos).val+(u j).val=2 → Near ρ u →
      8*pairEntropy i j u ≤ C*prod a b w u) ↔ PairControl a b w i j C := by
  constructor
  · intro H f
    have z := mul_nonneg hc (energy_nonneg a b hw f)
    by_cases eq : f i = f j
    · simpa [eq] using z
    apply close_order_small hp (sq_nonneg _) z
    intro δ hd hd' limit
    obtain ⟨u,m,q,p,t⟩ := pair_probe a b hw ne f eq hd hd'
    have g := H u m (fun k => (q k).trans limit)
    apply le_of_mul_le_mul_left _ (show 0 < 8*pairEntropy i j u by positivity)
    have l := sub_pos.mpr hd'
    linarith only [mul_le_mul_of_nonneg_left t hc,
      mul_le_mul_of_nonneg_left g (show 0 ≤ (1-δ)*(f i-f j)^2 by positivity)]
  · exact fun ctrl _ m _ => (pair_upper hw hc ne ctrl m).1

def pairRates (a b : E → V) (w : E → ℝ) (i j : V) (test : (V → Pos) → Prop) : Set ℝ :=
  Quotients (fun u => (u i).val+(u j).val=2 ∧ test u) (pairEntropy i j) (prod a b w)

/-- Use all densities or any collection which includes a neighborhood of 1. -/
theorem pair_rate (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) (ne : i ≠ j)
    {test : (V → Pos) → Prop} (hp : 0 < ρ) (incl : ∀ u, Near ρ u → test u) :
    StrictInf (pairRates a b w i j test) (8 / resistance a b w i j) := by
  obtain ⟨rp,crit⟩ := resistance_spec hw path ne
  apply rate_lemma rp (prod_nonneg a b hw)
  · intro u m p
    obtain ⟨ub,eq⟩ := pair_upper hw rp.le ne ((crit _).mpr le_rfl) m.1
    exact ub.lt_of_ne fun e => p.ne' (eq e)
  · intro d hd H
    exact (crit d).mp ((local_pair_iff hw hd ne hp).mp fun u m g => H u ⟨m,incl u g⟩)

theorem pair_infimum (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) (ne : i ≠ j) :
    sInf (pairRates a b w i j (fun _ => True)) = 8 / resistance a b w i j :=
  (pair_rate hw path ne one_pos (fun _ _ => trivial)).infimum

variable [Fintype V]

theorem local_positive_iff (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (hr : 0 < ρ) :
    (∀ (p : V → ℝ) (u : V → Pos), (∀ k, 0 < p k) → Normalized univ p u → Near ρ u →
      8*entropy univ p u ≤ C*prod a b w u) ↔ Controls a b w C := by
  constructor
  · intro H h i j
    have y := mul_nonneg hc (energy_nonneg a b hw h)
    apply close_order (sq_nonneg _) y
    intro δ hd hd'
    obtain ⟨p,hp,hs,v⟩ := spread i j hd hd'
    have bound := variance_local hr a b hw hc (fun k _ => (hp k).le) hs
      (fun u norm small => H p u hp norm small) h
    exact ((v h).trans bound).trans (le_mul_of_one_le_left y (by linarith))
  · exact fun r _ _ _ h _ => (uniform_upper hw hc r h).1

def rates (a b : E → V) (w : E → ℝ) (test : (V → ℝ) → (V → Pos) → Prop) : Set ℝ :=
  Quotients (X := (V → ℝ) × (V → Pos)) (fun x => Normalized univ x.1 x.2 ∧ test x.1 x.2)
    (fun x => entropy univ x.1 x.2) (fun x => prod a b w x.2)

variable [Nontrivial V]

/-- All experiments, full-support experiments, and every positive-radius
neighborhood of equilibrium have the same optimal uniform constant. -/
theorem sharp_rate (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w)
    {test : (V → ℝ) → (V → Pos) → Prop} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Near ρ u → test p u) :
    StrictInf (rates a b w test) (8 / diameter a b w) := by
  obtain ⟨rp,crit⟩ := diameter_spec hw conn
  unfold rates
  refine rate_lemma rp ?_ ?_ ?_
  · exact fun x => prod_nonneg a b hw x.2
  · intro x m p
    obtain ⟨ub,eq⟩ := uniform_upper hw rp.le ((crit _).mpr le_rfl) m.1
    exact ub.lt_of_ne fun e => p.ne' (eq e)
  · intro d hd H
    exact (crit d).mp ((local_positive_iff a b hw hd hr).mp fun p u pos norm small =>
      H (p,u) ⟨norm,incl p u pos small⟩)

theorem sharp_infimum (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w) :
    sInf (rates a b w (fun _ _ => True)) = 8 / diameter a b w :=
  (sharp_rate hw conn one_pos (fun _ _ _ _ => trivial)).infimum

theorem positive_infimum (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w) :
    sInf (rates a b w (fun p _ => ∀ k, 0 < p k)) = 8 / diameter a b w :=
  (sharp_rate hw conn one_pos (fun _ _ pos _ => pos)).infimum

theorem local_infimum (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w) (hr : 0 < ρ) :
    sInf (rates a b w (fun p u => (∀ k, 0 < p k) ∧ Near ρ u)) = 8 / diameter a b w :=
  (sharp_rate hw conn hr (fun _ _ pos small => ⟨pos,small⟩)).infimum
end Discovery.Entropy
