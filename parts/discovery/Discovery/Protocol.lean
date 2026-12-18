import Discovery.Wide
import Discovery.Faults

/-! Repeated trials with possible arbitrary replacement of entire records.
The calibration may vary from trial to trial.

What is proved, in plain words. Each trial records a jet: the value, first derivative and second
derivative of the squared coherence at the observation instant. The single-trial calibration results
of `Discovery.Calibration` (a positive gain, a positive time scale and a relative tolerance eps on
each component) are repeated over n trials. In each trial one jet is measured. The record may lose e
trials (erasures, the same trials for both competing explanations), and each explanation may treat
up to t further trials as arbitrary replacements. The gain and the time scale may differ from trial
to trial.
* `TrialCollision R x z n e t`: some record of n readings is explained by x and by z under that
  budget, where `R x y` says the reading y is a possible outcome of the hypothesis x.
* `trial_iff`: if both hypotheses can be read at all, a collision exists exactly when n <= e + 2 t,
  or a single reading y has R x y and R z y (a collision already in one trial).
* `Robust v eps n e t`: no two distinct states collide, for the model jets v of the three states.
  `robust_iff` (for eps >= 0): Robust holds exactly when e + 2 t < n and the single-trial condition
  `Separates` holds.
* `optimal_robust`: for 0 < K and 0 <= eps < 1, some pulse angle with cosine in [0, 1) gives a
  Robust design exactly when e + 2 t < n and stretch(eps)^4 < (1 + best)/(1 - best), where best = (3
  sqrt 33 - 12)/17 is the cosine of the best angle (`Discovery.Optimal`) and stretch(eps) = (1 +
  eps)/(1 - eps). The equality case is excluded by the strict inequality.
* `wide_robust`: at the angle with cosine `wideCos eps` (below -3/13, past the quarter turn), Robust
  holds exactly when e + 2 t < n, for K > 0 and every eps in [0, 1).

Idea of the argument. If n > e + 2 t then the erased and the two replaced sets together cover fewer
than n trials, so some trial is untouched; there the shared reading is explained by both hypotheses.
If n <= e + 2 t, the budget can cover every trial: erase E, let x's explanation drop the trials of
B, z's those of C, and let the reading be z's in B and x's elsewhere. Each hypothesis is then
explained by that record outside its own dropped set. Combined with the one-trial theorems this
reduces Robust to a count plus Separates.

Comparison with the literature. The counting is the unique-decoding condition for errors and
erasures. [Blaum2019], Problem 1.1.3 and its solution (Section 1.1), show that a code of minimum
distance d corrects s errors together with t erasures when 2 s + t <= d - 1, by observing that two
codewords can differ only inside the erased set and the two error sets. Here the trials are the
coordinates and when n > e + 2 t a collision must leave an untouched trial, whose reading is
compatible with both hypotheses. The forward implication uses Blaum's union-bound argument with
compatibility in place of equality of symbols; the converse here uses a budget split and an explicit
common record. The combination with the calibration thresholds `Separates` of the three-state ring
model is specific to this development; we did not find it stated in the sources consulted. Scope:
`Robust` says no common record exists (the states are distinguishable in principle); it does not
give a decoding algorithm.

References
[Blaum2019] M. Blaum, "A Short Course on Error-Correcting Codes", arXiv:1908.09903 (2019). -/
noncomputable section
open Finset
namespace Discovery
variable {α β : Type*} {n e t : ℕ}

/-- Shared erasures, different explanations for arbitrary outliers. n repeated trials: a set E of at
most e trials is erased (the same for both hypotheses); there is a record y of n readings; hypothesis x
explains y on every trial outside E and outside a set B of at most t trials, and hypothesis z explains y
on every trial outside E and outside a set C of at most t trials. The trials in B or C are arbitrary
outliers for that explanation. -/
def TrialCollision (R : α → β → Prop) (x z : α) (n e t : ℕ) : Prop :=
  ∃ E B C : Finset (Fin n), E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
    ∃ y : Fin n → β,
      (∀ i, i ∉ E → i ∉ B → R x (y i)) ∧
      (∀ i, i ∉ E → i ∉ C → R z (y i))

/-- Hypotheses: x can produce some reading u (hx) and z can produce some reading v (hz). Conclusion: a
collision exists exactly when n <= e + 2 t or some single reading y is explained by both x and z. Why:
with n > e + 2 t, the three sets cannot cover all n trials, so an untouched trial carries a reading
explained by both; with n <= e + 2 t, the budget covers every trial and the record can be built from x's
reading and z's reading trial by trial. -/
theorem trial_iff {R : α → β → Prop} {x z : α} (hx : ∃ y, R x y) (hz : ∃ y, R z y) :
    TrialCollision R x z n e t ↔ n ≤ e+2*t ∨ ∃ y, R x y ∧ R z y := by
  constructor
  -- (->) Suppose a collision, with erased set E and replaced sets B (for x) and C (for z).
  · rintro ⟨E,B,C,hE,hB,hC,y,a,b⟩
    -- If n <= e + 2 t we are in the first alternative. Otherwise the three sets cover fewer than n
    -- trials, since the size of a union is at most the sum of sizes (the omega step).
    by_cases h : n ≤ e + 2*t
    · exact .inl h
    have lt : (E ∪ (B ∪ C)).card < (univ : Finset (Fin n)).card := by
      have := card_union_le B C
      have := card_union_le E (B ∪ C)
      rw [card_univ,Fintype.card_fin]
      omega
    -- So some trial i lies in none of E, B, C: there both explanations hold for the reading y i, a
    -- reading explained by both.
    obtain ⟨i,hi⟩ := sdiff_nonempty_of_card_lt_card lt
    simp only [mem_sdiff,mem_union,not_or] at hi
    exact .inr ⟨y i,a i hi.2.1 hi.2.2.1,b i hi.2.1 hi.2.2.2⟩
  -- (<-) If a single reading y is explained by both, repeat it in every trial with nothing deleted.
  -- If instead n <= e + 2 t, use split_budget to cover all n trials by sets E, B, C of sizes at
  -- most e, t, t.
  · rintro (h|⟨y,a,b⟩)
    · obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hz
      obtain ⟨E,B,C,hE,hB,hC,cover⟩ :=
        split_budget (show (univ : Finset (Fin n)).card ≤ e+2*t by simpa)
      -- Take the reading v (what z would give) on B and u (what x would give) elsewhere. Then x is
      -- explained outside E and B. A trial outside E and C lies in B, because the three sets cover
      -- everything, and there the reading v is z's.
      refine ⟨E,B,C,hE,hB,hC,fun i => if i ∈ B then v else u,?_,?_⟩
      · exact fun i _ a => by simpa only [if_neg a] using hu
      · intro i a b
        have bi := ((cover i (mem_univ _)).resolve_left a).resolve_right b
        simpa only [if_pos bi] using hv
    · exact ⟨∅,∅,∅,by simp,by simp,by simp,fun _ => y,fun _ _ _ => a,fun _ _ _ => b⟩

namespace Ring
open State Jet Real
variable {K ε u : ℝ}

/-- The three states are identifiable from n trials under the budget: for every two distinct states i,
j, there is no trial collision between their model jets v i and v j for the relation `Fits eps`. -/
def Robust (v : State → Jet) (ε : ℝ) (n e t : ℕ) : Prop :=
  ∀ i j, i ≠ j → ¬TrialCollision (Fits ε) (v i) (v j) n e t

/-- Every jet is explained by itself: take the error factor 1 (inside the box because eps >= 0), gain 1
and time scale 1. -/
theorem exact_fit (he : 0 ≤ ε) (x : Jet) : Fits ε x x := by
  refine ⟨⟨1,1,1⟩,?_,1,1,one_pos,one_pos,?_⟩
  · have d : 1-ε ≤ 1 ∧ 1 ≤ 1+ε := ⟨by linarith,by linarith⟩
    exact ⟨d,d,d⟩
  · ext <;> simp [scale,Jet.mul]

/-- Hypothesis: 0 <= eps. Conclusion: Robust holds exactly when e + 2 t < n and `Separates v eps` (no
two distinct states are ambiguous in a single trial). It is `trial_iff` for the relation Fits eps, whose
side conditions hold by `exact_fit`. -/
theorem robust_iff (v : State → Jet) (he : 0 ≤ ε) :
    Robust v ε n e t ↔ e+2*t < n ∧ Separates v ε := by
  -- trial_iff for the relation Fits eps. Every jet is explained by itself (exact_fit), so its side
  -- conditions hold; `Ambiguous` is exactly the existence of a reading explained by both.
  have test (i j : State) := trial_iff (n := n) (e := e) (t := t)
    (R := Fits ε) (x := v i) (z := v j)
    ⟨_,exact_fit he _⟩ ⟨_,exact_fit he _⟩
  -- (->) If e + 2 t >= n, then A and B collide by the first alternative, so e + 2 t < n; and an
  -- ambiguous pair would collide through the second alternative, so the states are separated. (<-)
  -- Both alternatives of trial_iff are excluded.
  constructor
  · intro h
    refine ⟨lt_of_not_ge fun ge => h A B (by decide) ((test A B).mpr (.inl ge)),?_⟩
    exact fun i j ne p => h i j ne ((test i j).mpr (.inr p))
  · rintro ⟨a,b⟩ i j ne h
    exact ((test i j).mp h).elim (not_le.mpr a) (b i j ne)

/-- The full experimental design threshold, including the equality cases. Hypotheses: K > 0 and 0 <= eps
< 1. Conclusion: a pulse angle u with cosine in [0, 1) makes the design Robust exactly when e + 2 t < n
and stretch(eps)^4 < (1 + best)/(1 - best). This is the full design threshold, with the equality case
excluded by the strict inequality: the best single trial angle `bestAngle` is optimal. -/
theorem optimal_robust (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    (∃ u, 0 ≤ cos u ∧ cos u < 1 ∧ Robust (pulse K u) ε n e t) ↔
      e+2*t < n ∧ stretch ε ^ 4 < (1+best)/(1-best) := by
  -- On the right, use `best_threshold` and `optimal` to replace the numerical inequality by the
  -- existence of an allowed angle that separates the states in one trial.
  rw [← best_threshold hk he le, ← optimal hk he le]
  -- Each direction passes between Robust (n trials) and Separates (one trial) through robust_iff.
  constructor
  · rintro ⟨v,p,q,h⟩
    obtain ⟨a,b⟩ := (robust_iff _ he).mp h
    exact ⟨a,v,p,q,b⟩
  · rintro ⟨a,v,p,q,b⟩
    exact ⟨v,p,q,(robust_iff _ he).mpr ⟨a,b⟩⟩

/-- Hypotheses: K > 0 and 0 <= eps < 1. Conclusion: at the pulse angle arccos (wideCos eps), whose
cosine lies below -3/13, Robust holds exactly when e + 2 t < n, with no condition on eps beyond eps < 1. -/
theorem wide_robust (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    Robust (pulse K (arccos (wideCos ε))) ε n e t ↔ e+2*t < n := by
  -- Apply `wide_works` with K > 0 and 0 <= eps < 1: it supplies single-trial separation at this
  -- angle, so `robust_iff` leaves only the trial count.
  rw [robust_iff _ he,and_iff_left (wide_works hk he le)]
end Ring
end Discovery
