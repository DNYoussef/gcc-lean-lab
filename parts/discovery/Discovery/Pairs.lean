import Discovery.Blind

/-! A second protocol needing only first derivatives, with a different
actuator menu. Cost is counted in fresh two-site pulse trials.

What is proved, in plain words. In the four-oscillator ring of `Discovery.Ring`, an unknown state
among A (quarter turn), B (alternating) and C (adjacent pairs) is probed by trials. Each trial
starts from a fresh copy of the state, pulses two adjacent sites by pi/2, at position false (sites
1, 2) or true (sites 2, 3), and records the initial slope of the squared coherence Q, a first
derivative only. By `readout_eq` the noiseless record is the table `code`: A gives (K/2, K/2) at the
two positions, B gives (0, 0), C gives (K, 0). A schedule is a finite set s of trial numbers with a
pulse position w i for each. Two states collide (`Collision` in `Discovery.Faults`) when one record
fits the first state's readings within relative error eps and a positive multiple c of the second
state's readings within eps, with one c for the whole schedule, after the explanations discard
trials: up to e erased trials shared by both, and up to t further trials per explanation,
arbitrarily replaced. `PairWorks` says that no two distinct states can produce a common record.
* `pair_schedule_iff` (0 < K, 0 <= eps < 1): PairWorks holds exactly when each pulse position is
  used on strictly more than e + 2 t trials of the schedule. There is no accuracy condition on eps
  beyond eps < 1.
* `min_pair_cost`: the fewest trials in a working schedule is exactly 2 (e + 2 t + 1), attained with
  e + 2 t + 1 trials at each position.

Idea of the argument. Relative error below 1 cannot turn a zero reading into a nonzero one or the
reverse (`same_support`), and the three states have different zero patterns over the two positions:
A is nonzero at both, B at neither, C only at position false. A surviving trial rules out a
collision when exactly one of the two states predicts zero there. For example, A and C can still
agree when only position-false trials survive, using gain 1/2 on C, and B and C agree when only
position-true trials survive, since both predict zero. If a position has at most e + 2 t trials,
delete them (the budget e + 2 t covers the erasures plus both outlier sets) and the pair collides.
If both positions have more than e + 2 t trials, each position keeps a surviving trial and the zero
patterns separate every pair. Cost: the two counts must each be at least e + 2 t + 1.

Comparison with the literature. The count e + 2 t is the classical one for decoding erasures and
errors together: in [Blaum2019], Problem 1.1.3 with its solution (Section 1.1), a code of minimum
distance d corrects s errors and t erasures whenever 2 s + t <= d - 1, because two codewords differ
only inside the erased set and the two error sets. Here the union bounds the number of trials
excluded from the shared-reading test, and on the surviving trials the comparison allows an unknown
gain and relative error. This file applies the gain and relative-error model of `Discovery.Faults`
to the three-state readout table. We did not find that layer stated in the sources consulted; no
published proof of it was read.

References
[Blaum2019] M. Blaum, "A Short Course on Error-Correcting Codes", arXiv:1908.09903 (2019). -/
noncomputable section
open Finset
namespace Discovery.Ring
open State
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {w : ι → Bool}
  {K ε : ℝ} {e t : ℕ}

/-- The schedule (s, w) separates the three states: for every two distinct states a, b, there is no
collision between their records i |-> readout K a (w i), i in s, under the budget of e erasures, t
outliers per explanation, relative error eps and an unknown common gain. -/
def PairWorks (s : Finset ι) (w : ι → Bool) (K ε : ℝ) (e t : ℕ) :=
  ∀ a b : State, a ≠ b → ¬ Collision s
    (fun i => readout K a (w i)) (fun i => readout K b (w i)) ε e t

/-- Every entry of the table `code` is nonnegative when K > 0, as the trimming lemma
`collision_iff_trim` requires. -/
private theorem code_nonneg (hk : 0 < K) (i : State) (u : Bool) : 0 ≤ code K i u := by
  cases i <;> cases u <;> simp only [code] <;> positivity

/-- Unknown common scale, no positive absolute floor. Each of the two pulse positions must occur
strictly more often than the deletion budget. Hypotheses: K > 0 and 0 <= eps < 1. Conclusion: PairWorks
holds exactly when, for each of the two pulse positions u, strictly more than e + 2 t trials of the
schedule use u. Why: if a position is scarce, its trials can be deleted and two states look alike on the
rest; if both are plentiful, a surviving trial at each position separates the zero patterns of every
pair of states. -/
theorem pair_schedule_iff (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    PairWorks s w K ε e t ↔
      ∀ u : Bool, e+2*t < (s.filter fun i => w i = u).card := by
  unfold PairWorks
  -- Replace the trigonometric readouts by the table `code` (`readout_eq`).
  simp only [readout_eq]
  -- collision_iff_trim: a collision is equivalent to deleting some set d of at most e + 2 t trials
  -- and finding a shared reading on the rest: one gain c > 0 and one record y within relative error
  -- eps of the first state's readings and of c times the second's. The lemma needs nonnegative
  -- entries (code_nonneg).
  have eq (a b : State) := collision_iff_trim (s := s) (e := e) (t := t) he
    (fun i _ => code_nonneg hk a (w i)) (fun i _ => code_nonneg hk b (w i))
  -- (->) is shown by contraposition; (<-) follows the zero patterns.
  constructor
  · intro H u
    -- Suppose some pulse position u is used on at most e + 2 t trials, and exhibit two distinct
    -- states that collide.
    by_contra! h
    cases u
    -- u = false is scarce: delete those trials (at most e + 2 t). B and C collide, because the
    -- remaining trials all use position true, where both states read 0, so the two records are
    -- proportional (`proportional`, gain 1).
    · apply H B C (by decide)
      rw [eq]
      refine ⟨_,h,proportional he (fun i _ => code_nonneg hk B (w i)) one_pos ?_⟩
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      have n : w i ≠ false := fun v => b (mem_filter.mpr ⟨a,v⟩)
      cases v : w i
      · exact (n v).elim
      · simp [code]
    -- u = true is scarce: delete those trials. A and C collide, because the remaining trials all
    -- use position false, where A reads K/2 and C reads K, so the record of A is exactly 1/2 times
    -- the record of C (gain 1/2).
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
  -- (<-) Both positions are used on more than e + 2 t trials. Take distinct states a, b that
  -- collide, so after deleting some d with d.card <= e + 2 t their remaining records are
  -- confusable.
  · intro h a b ne H
    obtain ⟨d,hd,p⟩ := (eq a b).mp H
    -- At each position u some trial survives the deletion, since more than e + 2 t trials use u. At
    -- such a trial, same_support shows the zero pattern is preserved: a zero prediction forces the
    -- shared reading to be 0, and a positive prediction x forces the reading to be at least (1 -
    -- eps) x > 0, and likewise for the gain-scaled prediction because the gain is positive. So code
    -- a u = 0 exactly when code b u = 0.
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
    -- The zero patterns separate the states: A is nonzero at both positions, B is zero at both, C
    -- is nonzero only at position false. In the nine cases, the equal-state cases contradict a != b
    -- and the others contradict p1 or p2 (simp finds the contradiction from the table).
    cases a <;> cases b <;> simp [code,kp,hk.ne'] at ne p₁ p₂

/-- Exact cost of the optimal schedule within this actuator menu. Hypotheses: K > 0 and 0 <= eps < 1.
Conclusion: every schedule (a finite set of natural numbers as trial labels, with a position for each)
that works has at least 2 (e + 2 t + 1) trials, and there is a working schedule with exactly that many. -/
theorem min_pair_cost (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) (e t : ℕ) :
    (∀ s : Finset ℕ, ∀ w, PairWorks s w K ε e t → 2*(e+2*t+1) ≤ s.card) ∧
    ∃ s : Finset ℕ, ∃ w, s.card = 2*(e+2*t+1) ∧ PairWorks s w K ε e t := by
  constructor
  · intro s w H
    -- Necessity: a working schedule uses each position on more than e + 2 t trials, so on at least
    -- e + 2 t + 1 of them.
    have h := (pair_schedule_iff hk he le).mp H
    have a := h true
    have b := h false
    -- The two position classes partition the schedule, so their sizes add up to its size; omega
    -- then gives size >= 2 (e + 2 t + 1).
    have m := filter_card_add_filter_neg_card_eq_card (s := s) (fun i => w i = true)
    simp only [Bool.not_eq_true] at m
    omega
  -- Sufficiency: take 2 n trials, n = e + 2 t + 1, with the first n at position true and the
  -- remaining n at position false.
  · let n := e+2*t+1
    let s := range (2*n)
    let w := fun i => decide (i < n)
    have c : s.card = 2*n := card_range _
    have sub : range n ⊆ s := range_mono (by omega)
    refine ⟨s,w,c,(pair_schedule_iff hk he le).mpr ?_⟩
    -- The trials at position true are exactly range n, and those at position false are the rest of
    -- range (2 n).
    have tr : s.filter (fun i => w i = true) = range n := by
      ext i
      simp [s,w]
      omega
    have fa : s.filter (fun i => w i = false) = s \ range n := by
      ext i
      simp [w]
    -- Each position then has exactly n = e + 2 t + 1 trials, which is more than e + 2 t, so
    -- pair_schedule_iff applies.
    intro u
    cases u
    · rw [fa,card_sdiff_of_subset sub,c,card_range]; omega
    · rw [tr,card_range]; omega
end Discovery.Ring
