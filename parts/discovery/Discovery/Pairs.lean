import Discovery.Blind

/-! A second protocol needing only first derivatives, with a different
actuator menu. Cost is counted in fresh two-site pulse trials. -/
noncomputable section
open Finset
namespace Discovery.Ring
open State
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {w : ι → Bool}
  {K ε : ℝ} {e t : ℕ}

def PairWorks (s : Finset ι) (w : ι → Bool) (K ε : ℝ) (e t : ℕ) :=
  ∀ a b : State, a ≠ b → ¬ Collision s
    (fun i => readout K a (w i)) (fun i => readout K b (w i)) ε e t

private theorem code_nonneg (hk : 0 < K) (i : State) (u : Bool) : 0 ≤ code K i u := by
  cases i <;> cases u <;> simp only [code] <;> positivity

/-- Unknown common scale, no positive absolute floor. Each of the two pulse
positions must occur strictly more often than the deletion budget. -/
theorem pair_schedule_iff (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    PairWorks s w K ε e t ↔
      ∀ u : Bool, e+2*t < (s.filter fun i => w i = u).card := by
  unfold PairWorks
  simp only [readout_eq]
  have eq (a b : State) := collision_iff_trim (s := s) (e := e) (t := t) he
    (fun i _ => code_nonneg hk a (w i)) (fun i _ => code_nonneg hk b (w i))
  constructor
  · intro H u
    by_contra! h
    cases u
    · apply H B C (by decide)
      rw [eq]
      refine ⟨_,h,proportional he (fun i _ => code_nonneg hk B (w i)) one_pos ?_⟩
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      have n : w i ≠ false := fun v => b (mem_filter.mpr ⟨a,v⟩)
      cases v : w i
      · exact (n v).elim
      · simp [code]
    · apply H A C (by decide)
      rw [eq]
      refine ⟨_,h,proportional he (fun i _ => code_nonneg hk A (w i))
        (show 0 < (1:ℝ)/2 by norm_num) ?_⟩
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      have n : w i ≠ true := fun v => b (mem_filter.mpr ⟨a,v⟩)
      cases v : w i
      · simp [code]; ring
      · exact (n v).elim
  · intro h a b ne H
    obtain ⟨d,hd,p⟩ := (eq a b).mp H
    have both (u : Bool) : code K a u = 0 ↔ code K b u = 0 := by
      obtain ⟨i,hi⟩ := sdiff_nonempty_of_card_lt_card (hd.trans_lt (h u))
      obtain ⟨ai,bi⟩ := mem_sdiff.mp hi
      obtain ⟨si,wi⟩ := mem_filter.mp ai
      rw [← wi]
      exact same_support le (fun i _ => code_nonneg hk a (w i))
        (fun i _ => code_nonneg hk b (w i)) p (mem_sdiff.mpr ⟨si,bi⟩)
    have p₁ := both true
    have p₂ := both false
    have kp : K/2 ≠ 0 := (half_pos hk).ne'
    cases a <;> cases b <;> simp [code,kp,hk.ne'] at ne p₁ p₂

/-- Exact cost of the optimal schedule within this actuator menu. -/
theorem min_pair_cost (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) (e t : ℕ) :
    (∀ s : Finset ℕ, ∀ w, PairWorks s w K ε e t → 2*(e+2*t+1) ≤ s.card) ∧
    ∃ s : Finset ℕ, ∃ w, s.card = 2*(e+2*t+1) ∧ PairWorks s w K ε e t := by
  constructor
  · intro s w H
    have h := (pair_schedule_iff hk he le).mp H
    have a := h true
    have b := h false
    have m := filter_card_add_filter_neg_card_eq_card (s := s) (fun i => w i = true)
    simp only [Bool.not_eq_true] at m
    omega
  · let n := e+2*t+1
    let s := range (2*n)
    let w := fun i => decide (i < n)
    have c : s.card = 2*n := card_range _
    have sub : range n ⊆ s := range_mono (by omega)
    refine ⟨s,w,c,(pair_schedule_iff hk he le).mpr ?_⟩
    have tr : s.filter (fun i => w i = true) = range n := by
      ext i
      simp [s,w]
      omega
    have fa : s.filter (fun i => w i = false) = s \ range n := by
      ext i
      simp [w]
    intro u
    cases u
    · rw [fa,card_sdiff_of_subset sub,c,card_range]; omega
    · rw [tr,card_range]; omega
end Discovery.Ring
