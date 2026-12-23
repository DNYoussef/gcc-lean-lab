import Discovery.Calibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A sharp single-site design criterion for the three specified states.
On the principal arccos branch, 0 <= x < 1 corresponds to 0 < u <= pi/2.
The same criterion applies to any real angle u with 0 <= cos u < 1.

What is proved, in plain words. Four Kuramoto oscillators on a ring (`Discovery.Ring`) start in one
of three hidden states A, B, C. A pulse of angle u is applied to one site. The readout is a jet (a `Jet`, see
`Discovery.Calibration`): the squared coherence and its first two time derivatives at the
measurement instant. Each candidate explanation may use its own positive gain a and positive time
scale b, which multiply the three components by a, a b and a b^2, and each component has its own
multiplicative error factor in [1-eps, 1+eps]. The
jets of the three states depend on the pulse only through x = cos u (`model`, `pulse_eq`).
* `indices` (K > 0, 0 <= x < 1): the dimensionless index of the jets is (x+3)/(2(1-x)) for A,
  (13x+3)/(8(1+x)) for B, and (x+3)/(2(1+x)) for C.
* `separation_iff`, `pulse_iff`: for K > 0, 0 <= x < 1 and 0 <= eps < 1, the three states are
  pairwise distinguishable exactly when stretch(eps)^4 < margin x, where stretch(eps) =
  (1+eps)/(1-eps) and margin x is the smaller of the two adjacent index ratios up x = (1+x)/(1-x)
  (A over C) and down x = 4(x+3)/(13x+3) (C over B).
* `best_spec` gives best = (3 sqrt 33 - 12)/17 as a root in (0, 1) of
  17 x^2 + 24 x = 9. By `equal_at_best` both ratios there equal
  (1+best)/(1-best). By `strict_max` every other cosine in [0,1)
  has strictly smaller margin.
* For K > 0 and 0 <= eps < 1, `optimal` says that some pulse with
  0 <= cos u < 1 separates the states if and only if the single pulse
  of angle bestAngle = arccos best does.
* `best_threshold` gives the exact test for the best pulse when K > 0 and
  0 <= eps < 1. It separates if and only if stretch(eps)^4 < (1+best)/(1-best).
* For K > 0, `certified_bracket` proves success of this pulse at 7937/100000
  and failure of every pulse with 0 <= cos u < 1 at 7938/100000.

An informal consequence for K > 0 and this cosine range concerns the
supremum of successful tolerances in [0,1). The function stretch(eps)^4 is
continuous and strictly increasing there. By `optimal` and `best_threshold`,
failure persists at larger tolerances, and each successful tolerance can be
increased slightly while the strict test still holds. The supremum is
therefore between 0.07937 and 0.07938 and is unattained. This deduction
uses continuity in addition to the two formal tests.

Idea of the argument. For 0 <= eps < 1 let S = stretch(eps). The index is value times second derivative
over first derivative squared, so a componentwise relative error moves it by a factor between 1/S^2 and S^2.
By `ambiguous_iff` (Calibration), two positive jets are ambiguous exactly when their allowed index
intervals overlap, that is, for indices I <= J, when J <= S^4 I. So separation of all three pairs is
a statement about index ratios. Since the index order is B <= C <= A, only two ratios
matter (`three_tests`, `separation_iff`), and a pulse is better the larger the smaller ratio is. One
ratio rises and the other falls with x, so the best choice is where they are equal, a quadratic
(`best_spec`). The final bracket bounds best from its quadratic equation (`nlinarith`) and compares
the two rational values of stretch(eps)^4 with (1+best)/(1-best).

The choice of pulse maximizes the smaller of two index ratios.
[DetteTitoff2009, Section 2, (2.4)] studies a related design problem.
Their T-optimality criterion fixes one regression model, minimizes the
integrated squared difference over the rival model's parameters and
maximizes this minimum over designs. The common feature is the maximin
choice. The criterion here concerns relative error with unknown gain and
time scale, and its threshold comes from the two explicit index ratios.

References
[DetteTitoff2009] H. Dette, S. Titoff, "Optimal discrimination designs", Ann. Statist. 37 (2009)
  2056-2082, doi:10.1214/08-AOS635. Section 2, (2.4), p. 4 of
  arXiv:0908.1912v1. https://arxiv.org/pdf/0908.1912v1 -/
noncomputable section
open Real
namespace Discovery.Ring
open State Jet

/-- For K > 0 and 0 <= x < 1 this is the index of A divided by the index of C, (1+x)/(1-x). It is
strictly increasing on that interval. -/
def up (x : ℝ) := (1+x)/(1-x)
/-- For K > 0 and 0 <= x < 1 this is the index of C divided by the index of B, 4 (x+3)/(13 x+3).
It is strictly decreasing on that interval. -/
def down (x : ℝ) := 4*(x+3)/(13*x+3)
/-- The separation margin of a pulse with cosine x: for K > 0 and 0 <= x < 1, the smaller of the
two adjacent index ratios up x and down x. -/
def margin (x : ℝ) := min (up x) (down x)
/-- The optimal cosine: the root (3 sqrt 33 - 12)/17 of 17 x^2 + 24 x = 9, about 0.30786. -/
def best : ℝ := (3*√33-12)/17
/-- An angle with cosine `best`, namely arccos best. -/
def bestAngle : ℝ := arccos best

/-- A readout map v (state to jet) separates the states at tolerance eps when no two distinct states
are ambiguous. -/
def Separates (v : State → Jet) (ε : ℝ) :=
  ∀ i j, i ≠ j → ¬ Ambiguous ε (v i) (v j)

-- Symbols used below: K is the coupling, x = cos u the pulse cosine, eps the relative error.
variable {K x y u ε : ℝ}

/-- For K > 0 and 0 <= x < 1 all three model jets are positive (each component is a product of
positive factors), which is needed for the index theory. -/
theorem model_pos (hk : 0 < K) (lo : 0 ≤ x) (lt : x < 1) (i : State) :
    Positive (model K x i) := by
  have p := sub_pos.mpr lt
  -- Unfold each of the three states; each component is a positive product, found by `positivity`.
  cases i <;> simp only [model,Positive] <;>
    exact ⟨by positivity,by positivity,by positivity⟩

/-- The indices of the three states: A is (x+3)/(2(1-x)), B is (13 x+3)/(8 (1+x)), C is
(x+3)/(2(1+x)). Each is value * second / first^2 of the model jet, and the powers of K cancel. -/
theorem indices (hk : 0 < K) (lo : 0 ≤ x) (lt : x < 1) :
    index (model K x A) = (x+3)/(2*(1-x)) ∧
    index (model K x B) = (13*x+3)/(8*(1+x)) ∧
    index (model K x C) = (x+3)/(2*(1+x)) := by
  have p := sub_pos.mpr lt
  have q : 0 < 1+x := by linarith
  -- Clear the denominators (1-x, 1+x are nonzero) and compare the two sides as polynomials.
  simp only [model,index]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

/-- Three unordered pairs exhaust this catalogue. The states are separated exactly when the pairs
(B, C), (C, A), (B, A) are unambiguous, because ambiguity is symmetric. -/
theorem three_tests (v : State → Jet) :
    Separates v ε ↔ ¬Ambiguous ε (v B) (v C) ∧
      ¬Ambiguous ε (v C) (v A) ∧ ¬Ambiguous ε (v B) (v A) := by
  -- Ambiguity is symmetric: swap the two explanations of the common observed jet.
  have sym {a b : Jet} (h : Ambiguous ε a b) : Ambiguous ε b a := by
    obtain ⟨y,p,q⟩ := h
    exact ⟨y,q,p⟩
  constructor
  · exact fun h => ⟨h B C (by decide),h C A (by decide),h B A (by decide)⟩
  -- Reverse: check the nine ordered pairs of states; equal states are excluded by i != j and the
  -- six distinct pairs are covered by the three hypotheses or their symmetric versions.
  · rintro ⟨bc,ca,ba⟩ i j ne h
    cases i <;> cases j <;> first | exact ne rfl | exact bc h | exact ca h | exact ba h | exact bc (sym h) | exact ca (sym h) | exact ba (sym h)

/-- The observable adjacent ratios are in opposite monotonic order. Precisely: for K > 0,
0 <= x < 1 and 0 <= eps < 1 the three states are separated if and only if stretch(eps)^4 is below
the margin, the smaller of the ratios index(A)/index(C) = up x and index(C)/index(B) = down x. -/
theorem separation_iff (hk : 0 < K) (lo : 0 ≤ x) (lt : x < 1)
    (he : 0 ≤ ε) (le : ε < 1) :
    Separates (model K x) ε ↔ stretch ε ^ 4 < margin x := by
  obtain ⟨a,b,c⟩ := indices hk lo lt
  have p := sub_pos.mpr lt
  have q : 0 < 1+x := by linarith
  have w : 0 < 13*x+3 := by linarith
  have l : 0 < x+3 := by linarith
  have r₁ : index (model K x C) / index (model K x B) = down x := by
    rw [b,c,down]; field_simp; ring
  have r₂ : index (model K x A) / index (model K x C) = up x := by
    rw [a,c,up]; field_simp
  have pos := model_pos hk lo lt
  have bp := index_pos (pos B)
  have cp := index_pos (pos C)
  -- Index order B <= C: (13x+3)/(8(1+x)) <= (x+3)/(2(1+x)). After cross-multiplying, the gap is
  -- 18 (1-x)(1+x) >= 0, which `nlinarith` gets from the hint (1-x)(1+x) >= 0.
  have bc : index (model K x B) ≤ index (model K x C) := by
    rw [b,c,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg p.le q.le]
  -- Index order C <= A: (x+3)/(2(1+x)) <= (x+3)/(2(1-x)) since 1 - x <= 1 + x for x >= 0.
  have ca : index (model K x C) ≤ index (model K x A) := by
    rw [c,a,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Reduce to the three pairs, apply `ambiguous_iff` to each (larger index at most stretch^4 times
  -- the smaller), negate, and rewrite as ratios compared with stretch^4. If stretch^4 times the
  -- index of B is below that of C, it is also below that of A, as C is at most A; so the condition
  -- is on the minimum of the two adjacent ratios.
  rw [three_tests,ambiguous_iff he le (pos B) (pos C) bc,
    ambiguous_iff he le (pos C) (pos A) ca,ambiguous_iff he le (pos B) (pos A) (bc.trans ca),
    margin,lt_min_iff,← r₁,← r₂,lt_div_iff₀ cp,lt_div_iff₀ bp,not_le,not_le,not_le]
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le ca⟩⟩

/-- The same criterion for an actual pulse of angle u with 0 <= cos u < 1: the readouts of
`pulse K u` equal those of `model K (cos u)` (`pulse_eq`). -/
theorem pulse_iff (hk : 0 < K) (lo : 0 ≤ cos u) (lt : cos u < 1)
    (he : 0 ≤ ε) (le : ε < 1) :
    Separates (pulse K u) ε ↔ stretch ε ^ 4 < margin (cos u) := by
  rw [show pulse K u = model K (cos u) from funext (pulse_eq K u)]
  exact separation_iff hk lo lt he le

/-- `best` lies in (0, 1) and solves 17 b^2 + 24 b = 9. With s = sqrt 33 (so s^2 = 33, s >= 0),
b = (3 s - 12)/17 is positive since s > 4, below 1 since 3 s < 29, and satisfies the equation by
expanding the square; `nlinarith` checks each from s^2 = 33. -/
theorem best_spec : 0 < best ∧ best < 1 ∧ 17*best^2+24*best = 9 := by
  have a := sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have b := sqrt_nonneg (33:ℝ)
  unfold best
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- The two ratios are equal at `best`: cross-multiplying (1+b)/(1-b) = 4 (b+3)/(13 b+3) gives
17 b^2 + 24 b = 9, which is `best_spec`. -/
theorem equal_at_best : up best = down best := by
  obtain ⟨a,b,c⟩ := best_spec
  rw [up,down,div_eq_div_iff (sub_pos.mpr b).ne' (by positivity)]
  linarith

/-- `bestAngle` has cosine `best`, since best lies in [-1, 1] (`cos_arccos`). -/
theorem best_cos : cos bestAngle = best :=
  cos_arccos (by linarith [best_spec.1]) best_spec.2.1.le

/-- On 0 <= x < 1 the margin is strictly largest at `best`: for x < best it is at most
up x < up best, and for x > best it is at most down x < down best, and the two values at best
coincide. -/
theorem strict_max (lo : 0 ≤ x) (lt : x < 1) (ne : x ≠ best) :
    margin x < margin best := by
  obtain ⟨a,b,_⟩ := best_spec
  unfold margin
  rcases lt_or_gt_of_ne ne with h|h
  -- Case x < best: margin x <= up x, and up is increasing; clear denominators and compare.
  · rw [← equal_at_best,min_self]
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [up,up,div_lt_div_iff₀ (sub_pos.mpr lt) (sub_pos.mpr b)]
    linarith
  -- Case x > best: margin x <= down x, and down is decreasing.
  · rw [equal_at_best,min_self]
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [down,down,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Existence of ANY successful pulse in the stated range is equivalent to
success of the explicit best pulse. The left side is the full raw-data test. Hypotheses: K > 0 and
0 <= eps < 1; the range is angles with 0 <= cos u < 1. -/
theorem optimal (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    (∃ u, 0 ≤ cos u ∧ cos u < 1 ∧ Separates (pulse K u) ε) ↔
      Separates (pulse K bestAngle) ε := by
  have lo : 0 ≤ cos bestAngle := by rw [best_cos]; exact best_spec.1.le
  have hi : cos bestAngle < 1 := by rw [best_cos]; exact best_spec.2.1
  constructor
  -- If some pulse separates, then stretch^4 < margin (cos u) <= margin best (strict_max, or equality
  -- when cos u = best), so the best pulse separates too. The converse is immediate.
  · rintro ⟨u,l,h,s⟩
    have q := (pulse_iff hk l h he le).mp s
    rw [pulse_iff hk lo hi he le,best_cos]
    by_cases eq : cos u = best
    · rwa [eq] at q
    exact q.trans (strict_max l h eq)
  · exact fun h => ⟨_,lo,hi,h⟩

/-- For K > 0 and 0 <= eps < 1, the best pulse separates the states exactly when
stretch(eps)^4 < (1+best)/(1-best), the common value of the two ratios at best. -/
theorem best_threshold (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    Separates (pulse K bestAngle) ε ↔ stretch ε ^ 4 < (1+best)/(1-best) := by
  rw [pulse_iff hk (by rw [best_cos]; exact best_spec.1.le)
    (by rw [best_cos]; exact best_spec.2.1) he le,best_cos,margin,← equal_at_best,min_self]
  rfl

/-- Exact rational brackets for the optimal relative error, without floating point. -/
theorem certified_bracket (hk : 0 < K) :
    Separates (pulse K bestAngle) (7937/100000) ∧
      ¬ ∃ u, 0 ≤ cos u ∧ cos u < 1 ∧ Separates (pulse K u) (7938/100000) := by
  -- Reduce both claims to threshold statements: separation at 7937/100000, none at 7938/100000.
  obtain ⟨a,b,c⟩ := best_spec
  rw [optimal hk (by norm_num) (by norm_num),best_threshold hk (by norm_num) (by norm_num),
    best_threshold hk (by norm_num) (by norm_num),not_lt,
    lt_div_iff₀ (sub_pos.mpr b),div_le_iff₀ (sub_pos.mpr b)]
  -- Locate best between 0.307863 and 0.307865, from 17 best^2 + 24 best = 9 and best > 0.
  have l : 307863/1000000 < best := by nlinarith
  have u : best < 307865/1000000 := by nlinarith
  -- With these rational bounds, stretch(7937/100000)^4 < (1+best)/(1-best) <= stretch(7938/100000)^4,
  -- verified by exact arithmetic; the bounds on best make each side a linear fact.
  norm_num [stretch]
  constructor <;> linarith
end Discovery.Ring
