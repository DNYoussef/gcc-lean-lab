import CrossMath.Analytic

/-!
# Finite certificates for the de Branges weights

For the explicit tables of orders 1 through 10 take i < n, x = exp(-t) and k = i+1.
Then p n i x represents the weight and q n i x represents its negative time derivative
divided by k. The identity x p'(x) = k q(x) and the adjacent row relation are checked in
real arithmetic. At these active indices q factors as x^k times an optional 1-x times
a positive combination of polynomial squares with a positive constant term. Both explicit
terminal entries vanish. The abstract table only requires their sum to vanish. The factors were
found using shifted Jacobi polynomials with parameters k and ±1/2.
Only their explicit coefficients enter the proofs.

The table covers n ≤ 10. The general construction accepts any verified
table. The Loewner coefficient dynamics and boundedness remain hypotheses.
See L. de Branges, Acta Math. 154 (1985), 137–152 and J. S. Rosenthal,
The Bieberbach Conjecture, §5, https://probability.ca/jeff/ftpdir/bieb.pdf.

Each active row has mathematical index one above its stored index. In [KoepfSchmersau1996a],
equations (25) to (29) and Theorem 2, the rate is the Weinstein function. Its product with the
negative index gives the time derivative of the weight. Here `Table.decay` obtains that identity
by changing variables. A general `Table` needs only the sum of the terminal weight and rate to
vanish. Both entries vanish in the explicit tables.

For the rates, the binomial expansion in [KoepfSchmersau1996b], section 7, gives the
coefficients. Their equation (11) expresses each rate as a power times a Jacobi sum. Their
equation (4), attributed to Askey and Gasper, supplies the squared terms. Set the degree to the
order minus the mathematical index and the Jacobi parameter to twice that index. All Gegenbauer
polynomials in the sum then have the same parity. Equations 18.7.15 and 18.7.16 of
[KoornwinderEtAl2026] give the half parameters above. Odd degrees leave a factor of one minus
the input after squaring.

Each row proof checks the endpoints, differentiates the weight, compares adjacent rows and
expands the displayed squares. For instance, `row_3_0` has a positive remainder of two fifths
after removing the input and the weighted square. This gives strict positivity even where the
square vanishes. Compare [Rosenthal1989], Theorem 5-5, which uses the general Jacobi inequality.

A computer check through coefficient thirty in 1984 is described in [DeBranges1985], p. 151, and
[Gautschi2014], p. 17. Here `Dynamics.bieberbach_small` uses explicit polynomial identities
through coefficient eleven. It still assumes the coefficient dynamics and exponential
recurrence.

References
[KoepfSchmersau1996a] W. Koepf and D. Schmersau, On the De Branges theorem, preprint, 1996,
arXiv:math/9603216.
[KoepfSchmersau1996b] W. Koepf and D. Schmersau, Weinstein's functions and the Askey-Gasper
identity, preprint, 1996, arXiv:math/9603217.
[KoornwinderEtAl2026] T. H. Koornwinder and coauthors, Orthogonal Polynomials, NIST Digital
Library of Mathematical Functions, chapter 18, version 1.2.9, 2026.
[Rosenthal1989] J. S. Rosenthal, The Bieberbach Conjecture, minor thesis, January, 1989.
[DeBranges1985] L. de Branges, A proof of the Bieberbach conjecture, Acta Mathematica 154, 1985,
doi:10.1007/BF02392821.
[Gautschi2014] W. Gautschi, A brief summary of my scientific work and highlights of my career,
Walter Gautschi, Volume 1, Birkhauser, 2014, doi:10.1007/978-1-4614-7034-2_3.
-/

noncomputable section
open Filter Topology
namespace CrossMath.Bieberbach

/-- The remaining coefficient data. There are no unknown weights here. -/
structure Dynamics (n : ℕ) where
  γ : ℕ → ℝ → ℂ
  u : ℕ → ℝ → ℂ
  phase : ℕ → ℝ → ℂ
  u0 : ∀ t, 0 ≤ t → ‖u 0 t‖ = 1 / 2
  phase_unit : ∀ i < n, ∀ t, 0 ≤ t → ‖phase i t‖ = 1
  split : ∀ i < n, ∀ t, 0 ≤ t →
    ((i : ℝ)+1) • γ (i+1) t = phase i t * (u (i+1) t - u i t)
  drive : ∀ i < n, ∀ t, 0 ≤ t →
    HasDerivAt (γ (i+1)) (phase i t * (u (i+1) t + u i t)) t
  bounded : ∀ i < n, ∃ K : ℝ, ∀ t, 0 ≤ t → ‖γ (i+1) t‖ ≤ K

namespace Weights

/-- A row and its connection to the next row. All differential assertions
are over the polynomial variable, before the time substitution. -/
structure Row (n i : ℕ) (P Q R S : ℝ → ℝ) : Prop where
  zero : P 0 = 0
  initial : P 1 = (n : ℝ) - i
  derivative : ∀ x, ∃ d : ℝ, HasDerivAt P d x ∧ d * x = ((i : ℝ)+1) * Q x
  recurrence : ∀ x, P x - Q x = R x + S x
  positive : ∀ x, 0 < x → x < 1 → 0 < Q x
  endpoint : 0 ≤ Q 1

/-- Two families of functions with a checked relation between adjacent rows and a terminal
cancellation. -/
structure Table (n : ℕ) where
  P : ℕ → ℝ → ℝ
  Q : ℕ → ℝ → ℝ
  rows : ∀ i < n, Row n i (P i) (Q i) (P (i+1)) (Q (i+1))
  last : ∀ x, P n x + Q n x = 0

variable {n : ℕ}

/-- Turn an entry in the weight table into a function of time using the exponential
substitution. -/
def Table.tau (W : Table n) (i : ℕ) (t : ℝ) := W.P i (Real.exp (-t))
/-- Evaluate the rate function at exp(-t). -/
def Table.rate (W : Table n) (i : ℕ) (t : ℝ) := W.Q i (Real.exp (-t))

/-- At positive time the input lies strictly between zero and one, where each active rate is
positive. -/
theorem Table.positive (W : Table n) {i : ℕ} (hi : i < n) {t : ℝ} (ht : 0 < t) :
    0 < W.rate i t :=
  (W.rows i hi).positive _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

/-- Include time zero using the separate sign condition on the rate at input one. -/
theorem Table.nonneg (W : Table n) {i : ℕ} (hi : i < n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ W.rate i t := by
  rcases lt_or_eq_of_le ht with h|rfl
  -- Positive time is covered by interior positivity. Time zero gives input one.
  · exact (W.positive hi h).le
  · simpa [rate] using (W.rows i hi).endpoint

/-- The recurrence also forces the weights themselves to be strictly positive
throughout the half-line, including time zero. -/
theorem Table.tau_pos (W : Table n) {i : ℕ} (hi : i < n) {t : ℝ} (ht : 0 ≤ t) :
    0 < W.tau i t := by
  rcases lt_or_eq_of_le ht with h|rfl
  -- At positive time, work back from the terminal row to bound each sum of weight and rate
  -- below by zero.
  · have aux (j : ℕ) (hj : j ≤ n) : 0 ≤ W.tau j t + W.rate j t := by
      induction hj using Nat.decreasingInduction with
      | self => exact le_of_eq (W.last _).symm
      | of_succ j hj ih =>
        -- The preceding sum is the following sum plus twice a positive rate.
        have e : W.tau j t - W.rate j t = W.tau (j+1) t + W.rate (j+1) t :=
          (W.rows j hj).recurrence _
        linarith [W.positive hj h]
    -- Recover the desired weight by adding its positive rate to the following nonnegative sum.
    have e : W.tau i t - W.rate i t = W.tau (i+1) t + W.rate (i+1) t :=
      (W.rows i hi).recurrence _
    linarith [aux (i+1) hi, W.positive hi h]
  -- At time zero the initial value is the order minus the stored index, which is positive.
  · simp only [tau, neg_zero, Real.exp_zero, (W.rows i hi).initial]
    exact sub_pos.mpr (Nat.cast_lt.mpr hi)

/-- The chain rule changes the input factor in the row identity into a minus sign in the time
derivative. -/
theorem Table.decay (W : Table n) {i : ℕ} (hi : i < n) (t : ℝ) :
    HasDerivAt (W.tau i) (-((i : ℝ)+1) * W.rate i t) t := by
  -- Take the derivative supplied by the row at the exponential input.
  obtain ⟨d,hd,he⟩ := (W.rows i hi).derivative (Real.exp (-t))
  -- The derivative of the input is its own negative. Use the row relation to remove both
  -- factors.
  apply (hd.comp t (hasDerivAt_id' t).fun_neg.exp).congr_deriv
  unfold rate
  rw [mul_neg, mul_one, mul_neg, neg_mul, he]

/-- Each active weight tends to zero because its defining function is continuous and vanishes at
zero. -/
theorem Table.vanishes (W : Table n) {i : ℕ} (hi : i < n) :
    Tendsto (W.tau i) atTop (𝓝 0) := by
  -- The derivative at zero ensures continuity at the limit of the substitution.
  obtain ⟨_, hd, _⟩ := (W.rows i hi).derivative 0
  have h := hd.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
  -- The value at zero is prescribed by the row.
  rw [(W.rows i hi).zero] at h
  exact h

/-- Combine independently proved weights with coefficient dynamics. -/
def Table.flow (W : Table n) (D : Dynamics n) : Flow n where
  γ := D.γ
  u := D.u
  phase := D.phase
  τ := W.tau
  q := W.rate
  -- Keep the coefficient data and its bounds from the given dynamics.
  u0 := D.u0
  phase_unit := D.phase_unit
  split := D.split
  drive := D.drive
  bounded := D.bounded
  -- The table supplies the time identities, endpoints, signs and limit needed for the weight
  -- fields.
  decay := fun _ hi t _ => W.decay hi t
  nonneg := fun _ hi _ ht => W.nonneg hi ht
  weights := fun i hi _ _ => (W.rows i hi).recurrence _
  terminal := fun _ _ => W.last _
  initial := fun i hi => by simpa [tau] using (W.rows i hi).initial
  vanishing := fun _ hi => W.vanishes hi

/-- A table supplies the weight hypotheses for the coefficient estimate once dynamics and the
recurrence are given. -/
theorem Table.bieberbach (W : Table n) (D : Dynamics n) {β : ℕ → ℂ}
    (h : ExpRec (fun i => D.γ i 0) β) : ‖coeff β n‖ ≤ (n : ℝ)+1 :=
  (W.flow D).bieberbach h

section Certificates
set_option maxHeartbeats 2500000

/-- Order 1 weights. The only active weight equals the input. -/
def p1 : ℕ → ℝ → ℝ
  | 0 => fun x => 1 * x^1
  | _ => fun _ => 0

/-- Order 2 weights. At input one the active entries decrease from 2 to one. -/
def p2 : ℕ → ℝ → ℝ
  | 0 => fun x => 4 * x^1 - 2 * x^2
  | 1 => fun x => 1 * x^2
  | _ => fun _ => 0

/-- Order 3 weights. At input one the active entries decrease from 3 to one. -/
def p3 : ℕ → ℝ → ℝ
  | 0 => fun x => 10 * x^1 - 12 * x^2 + 5 * x^3
  | 1 => fun x => 6 * x^2 - 4 * x^3
  | 2 => fun x => 1 * x^3
  | _ => fun _ => 0

/-- Order 4 weights. At input one the active entries decrease from 4 to one. -/
def p4 : ℕ → ℝ → ℝ
  | 0 => fun x => 20 * x^1 - 42 * x^2 + 40 * x^3 - 14 * x^4
  | 1 => fun x => 21 * x^2 - 32 * x^3 + 14 * x^4
  | 2 => fun x => 8 * x^3 - 6 * x^4
  | 3 => fun x => 1 * x^4
  | _ => fun _ => 0

/-- Order 5 weights. At input one the active entries decrease from 5 to one. -/
def p5 : ℕ → ℝ → ℝ
  | 0 => fun x => 35 * x^1 - 112 * x^2 + 180 * x^3 - 140 * x^4 + 42 * x^5
  | 1 => fun x => 56 * x^2 - 144 * x^3 + 140 * x^4 - 48 * x^5
  | 2 => fun x => 36 * x^3 - 60 * x^4 + 27 * x^5
  | 3 => fun x => 10 * x^4 - 8 * x^5
  | 4 => fun x => 1 * x^5
  | _ => fun _ => 0

/-- Order 6 weights. At input one the active entries decrease from 6 to one. -/
def p6 : ℕ → ℝ → ℝ
  | 0 => fun x => 56 * x^1 - 252 * x^2 + 600 * x^3 - 770 * x^4 + 504 * x^5 - 132 * x^6
  | 1 => fun x => 126 * x^2 - 480 * x^3 + 770 * x^4 - 576 * x^5 + 165 * x^6
  | 2 => fun x => 120 * x^3 - 330 * x^4 + 324 * x^5 - 110 * x^6
  | 3 => fun x => 55 * x^4 - 96 * x^5 + 44 * x^6
  | 4 => fun x => 12 * x^5 - 10 * x^6
  | 5 => fun x => 1 * x^6
  | _ => fun _ => 0

/-- Order 7 weights. At input one the active entries decrease from 7 to one. -/
def p7 : ℕ → ℝ → ℝ
  | 0 => fun x => 84 * x^1 - 504 * x^2 + 1650 * x^3 - 3080 * x^4 + 3276 * x^5 - 1848 * x^6 + 429 * x^7
  | 1 => fun x => 252 * x^2 - 1320 * x^3 + 3080 * x^4 - 3744 * x^5 + 2310 * x^6 - 572 * x^7
  | 2 => fun x => 330 * x^3 - 1320 * x^4 + 2106 * x^5 - 1540 * x^6 + 429 * x^7
  | 3 => fun x => 220 * x^4 - 624 * x^5 + 616 * x^6 - 208 * x^7
  | 4 => fun x => 78 * x^5 - 140 * x^6 + 65 * x^7
  | 5 => fun x => 14 * x^6 - 12 * x^7
  | 6 => fun x => 1 * x^7
  | _ => fun _ => 0

/-- Order 8 weights. At input one the active entries decrease from 8 to one. -/
def p8 : ℕ → ℝ → ℝ
  | 0 => fun x => 120 * x^1 - 924 * x^2 + 3960 * x^3 - 10010 * x^4 + 15288 * x^5 - 13860 * x^6 + 6864 * x^7 - 1430 * x^8
  | 1 => fun x => 462 * x^2 - 3168 * x^3 + 10010 * x^4 - 17472 * x^5 + 17325 * x^6 - 9152 * x^7 + 2002 * x^8
  | 2 => fun x => 792 * x^3 - 4290 * x^4 + 9828 * x^5 - 11550 * x^6 + 6864 * x^7 - 1638 * x^8
  | 3 => fun x => 715 * x^4 - 2912 * x^5 + 4620 * x^6 - 3328 * x^7 + 910 * x^8
  | 4 => fun x => 364 * x^5 - 1050 * x^6 + 1040 * x^7 - 350 * x^8
  | 5 => fun x => 105 * x^6 - 192 * x^7 + 90 * x^8
  | 6 => fun x => 16 * x^7 - 14 * x^8
  | 7 => fun x => 1 * x^8
  | _ => fun _ => 0

/-- Order 9 weights. At input one the active entries decrease from 9 to one. -/
def p9 : ℕ → ℝ → ℝ
  | 0 => fun x => 165 * x^1 - 1584 * x^2 + 8580 * x^3 - 28028 * x^4 + 57330 * x^5 - 73920 * x^6 + 58344 * x^7 - 25740 * x^8 + 4862 * x^9
  | 1 => fun x => 792 * x^2 - 6864 * x^3 + 28028 * x^4 - 65520 * x^5 + 92400 * x^6 - 77792 * x^7 + 36036 * x^8 - 7072 * x^9
  | 2 => fun x => 1716 * x^3 - 12012 * x^4 + 36855 * x^5 - 61600 * x^6 + 58344 * x^7 - 29484 * x^8 + 6188 * x^9
  | 3 => fun x => 2002 * x^4 - 10920 * x^5 + 24640 * x^6 - 28288 * x^7 + 16380 * x^8 - 3808 * x^9
  | 4 => fun x => 1365 * x^5 - 5600 * x^6 + 8840 * x^7 - 6300 * x^8 + 1700 * x^9
  | 5 => fun x => 560 * x^6 - 1632 * x^7 + 1620 * x^8 - 544 * x^9
  | 6 => fun x => 136 * x^7 - 252 * x^8 + 119 * x^9
  | 7 => fun x => 18 * x^8 - 16 * x^9
  | 8 => fun x => 1 * x^9
  | _ => fun _ => 0

/-- Order 10 weights. At input one the active entries decrease from 10 to one. -/
def p10 : ℕ → ℝ → ℝ
  | 0 => fun x => 220 * x^1 - 2574 * x^2 + 17160 * x^3 - 70070 * x^4 + 183456 * x^5 - 314160 * x^6 + 350064 * x^7 - 244530 * x^8 + 97240 * x^9 - 16796 * x^10
  | 1 => fun x => 1287 * x^2 - 13728 * x^3 + 70070 * x^4 - 209664 * x^5 + 392700 * x^6 - 466752 * x^7 + 342342 * x^8 - 141440 * x^9 + 25194 * x^10
  | 2 => fun x => 3432 * x^3 - 30030 * x^4 + 117936 * x^5 - 261800 * x^6 + 350064 * x^7 - 280098 * x^8 + 123760 * x^9 - 23256 * x^10
  | 3 => fun x => 5005 * x^4 - 34944 * x^5 + 104720 * x^6 - 169728 * x^7 + 155610 * x^8 - 76160 * x^9 + 15504 * x^10
  | 4 => fun x => 4368 * x^5 - 23800 * x^6 + 53040 * x^7 - 59850 * x^8 + 34000 * x^9 - 7752 * x^10
  | 5 => fun x => 2380 * x^6 - 9792 * x^7 + 15390 * x^8 - 10880 * x^9 + 2907 * x^10
  | 6 => fun x => 816 * x^7 - 2394 * x^8 + 2380 * x^9 - 798 * x^10
  | 7 => fun x => 171 * x^8 - 320 * x^9 + 152 * x^10
  | 8 => fun x => 20 * x^9 - 18 * x^10
  | 9 => fun x => 1 * x^10
  | _ => fun _ => 0

/-- Select the weight family by order. The default zero family also covers order zero. -/
def p : ℕ → ℕ → ℝ → ℝ
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | 7 => p7
  | 8 => p8
  | 9 => p9
  | 10 => p10
  | _ => fun _ _ => 0

/-- Order 1 rates. The first rate also equals the input. -/
def q1 : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | _ => fun _ => 0

/-- Order 2 rates. The linear coefficient of the first entry is 4. The last is a pure power. -/
def q2 : ℕ → ℝ → ℝ
  | 0 => fun x => -4 * x^2 + 4 * x
  | 1 => fun x => x^2
  | _ => fun _ => 0

/-- Order 3 rates. The linear coefficient of the first entry is 10. The last is a pure power. -/
def q3 : ℕ → ℝ → ℝ
  | 0 => fun x => 15 * x^3 - 24 * x^2 + 10 * x
  | 1 => fun x => -6 * x^3 + 6 * x^2
  | 2 => fun x => x^3
  | _ => fun _ => 0

/-- Order 4 rates. The linear coefficient of the first entry is 20. The last is a pure power. -/
def q4 : ℕ → ℝ → ℝ
  | 0 => fun x => -56 * x^4 + 120 * x^3 - 84 * x^2 + 20 * x
  | 1 => fun x => 28 * x^4 - 48 * x^3 + 21 * x^2
  | 2 => fun x => -8 * x^4 + 8 * x^3
  | 3 => fun x => x^4
  | _ => fun _ => 0

/-- Order 5 rates. The linear coefficient of the first entry is 35. The last is a pure power. -/
def q5 : ℕ → ℝ → ℝ
  | 0 => fun x => 210 * x^5 - 560 * x^4 + 540 * x^3 - 224 * x^2 + 35 * x
  | 1 => fun x => -120 * x^5 + 280 * x^4 - 216 * x^3 + 56 * x^2
  | 2 => fun x => 45 * x^5 - 80 * x^4 + 36 * x^3
  | 3 => fun x => -10 * x^5 + 10 * x^4
  | 4 => fun x => x^5
  | _ => fun _ => 0

/-- Order 6 rates. The linear coefficient of the first entry is 56. The last is a pure power. -/
def q6 : ℕ → ℝ → ℝ
  | 0 => fun x => -792 * x^6 + 2520 * x^5 - 3080 * x^4 + 1800 * x^3 - 504 * x^2 + 56 * x
  | 1 => fun x => 495 * x^6 - 1440 * x^5 + 1540 * x^4 - 720 * x^3 + 126 * x^2
  | 2 => fun x => -220 * x^6 + 540 * x^5 - 440 * x^4 + 120 * x^3
  | 3 => fun x => 66 * x^6 - 120 * x^5 + 55 * x^4
  | 4 => fun x => -12 * x^6 + 12 * x^5
  | 5 => fun x => x^6
  | _ => fun _ => 0

/-- Order 7 rates. The linear coefficient of the first entry is 84. The last is a pure power. -/
def q7 : ℕ → ℝ → ℝ
  | 0 => fun x => 3003 * x^7 - 11088 * x^6 + 16380 * x^5 - 12320 * x^4 + 4950 * x^3 - 1008 * x^2 + 84 * x
  | 1 => fun x => -2002 * x^7 + 6930 * x^6 - 9360 * x^5 + 6160 * x^4 - 1980 * x^3 + 252 * x^2
  | 2 => fun x => 1001 * x^7 - 3080 * x^6 + 3510 * x^5 - 1760 * x^4 + 330 * x^3
  | 3 => fun x => -364 * x^7 + 924 * x^6 - 780 * x^5 + 220 * x^4
  | 4 => fun x => 91 * x^7 - 168 * x^6 + 78 * x^5
  | 5 => fun x => -14 * x^7 + 14 * x^6
  | 6 => fun x => x^7
  | _ => fun _ => 0

/-- Order 8 rates. The linear coefficient of the first entry is 120. The last is a pure power. -/
def q8 : ℕ → ℝ → ℝ
  | 0 => fun x => -11440 * x^8 + 48048 * x^7 - 83160 * x^6 + 76440 * x^5 - 40040 * x^4 + 11880 * x^3 - 1848 * x^2 + 120 * x
  | 1 => fun x => 8008 * x^8 - 32032 * x^7 + 51975 * x^6 - 43680 * x^5 + 20020 * x^4 - 4752 * x^3 + 462 * x^2
  | 2 => fun x => -4368 * x^8 + 16016 * x^7 - 23100 * x^6 + 16380 * x^5 - 5720 * x^4 + 792 * x^3
  | 3 => fun x => 1820 * x^8 - 5824 * x^7 + 6930 * x^6 - 3640 * x^5 + 715 * x^4
  | 4 => fun x => -560 * x^8 + 1456 * x^7 - 1260 * x^6 + 364 * x^5
  | 5 => fun x => 120 * x^8 - 224 * x^7 + 105 * x^6
  | 6 => fun x => -16 * x^8 + 16 * x^7
  | 7 => fun x => x^8
  | _ => fun _ => 0

/-- Order 9 rates. The linear coefficient of the first entry is 165. The last is a pure power. -/
def q9 : ℕ → ℝ → ℝ
  | 0 => fun x => 43758 * x^9 - 205920 * x^8 + 408408 * x^7 - 443520 * x^6 + 286650 * x^5 - 112112 * x^4 + 25740 * x^3 - 3168 * x^2 + 165 * x
  | 1 => fun x => -31824 * x^9 + 144144 * x^8 - 272272 * x^7 + 277200 * x^6 - 163800 * x^5 + 56056 * x^4 - 10296 * x^3 + 792 * x^2
  | 2 => fun x => 18564 * x^9 - 78624 * x^8 + 136136 * x^7 - 123200 * x^6 + 61425 * x^5 - 16016 * x^4 + 1716 * x^3
  | 3 => fun x => -8568 * x^9 + 32760 * x^8 - 49504 * x^7 + 36960 * x^6 - 13650 * x^5 + 2002 * x^4
  | 4 => fun x => 3060 * x^9 - 10080 * x^8 + 12376 * x^7 - 6720 * x^6 + 1365 * x^5
  | 5 => fun x => -816 * x^9 + 2160 * x^8 - 1904 * x^7 + 560 * x^6
  | 6 => fun x => 153 * x^9 - 288 * x^8 + 136 * x^7
  | 7 => fun x => -18 * x^9 + 18 * x^8
  | 8 => fun x => x^9
  | _ => fun _ => 0

/-- Order 10 rates. The linear coefficient of the first entry is 220. The last is a pure power. -/
def q10 : ℕ → ℝ → ℝ
  | 0 => fun x => -167960 * x^10 + 875160 * x^9 - 1956240 * x^8 + 2450448 * x^7 - 1884960 * x^6 + 917280 * x^5 - 280280 * x^4 + 51480 * x^3 - 5148 * x^2 + 220 * x
  | 1 => fun x => 125970 * x^10 - 636480 * x^9 + 1369368 * x^8 - 1633632 * x^7 + 1178100 * x^6 - 524160 * x^5 + 140140 * x^4 - 20592 * x^3 + 1287 * x^2
  | 2 => fun x => -77520 * x^10 + 371280 * x^9 - 746928 * x^8 + 816816 * x^7 - 523600 * x^6 + 196560 * x^5 - 40040 * x^4 + 3432 * x^3
  | 3 => fun x => 38760 * x^10 - 171360 * x^9 + 311220 * x^8 - 297024 * x^7 + 157080 * x^6 - 43680 * x^5 + 5005 * x^4
  | 4 => fun x => -15504 * x^10 + 61200 * x^9 - 95760 * x^8 + 74256 * x^7 - 28560 * x^6 + 4368 * x^5
  | 5 => fun x => 4845 * x^10 - 16320 * x^9 + 20520 * x^8 - 11424 * x^7 + 2380 * x^6
  | 6 => fun x => -1140 * x^10 + 3060 * x^9 - 2736 * x^8 + 816 * x^7
  | 7 => fun x => 190 * x^10 - 360 * x^9 + 171 * x^8
  | 8 => fun x => -20 * x^10 + 20 * x^9
  | 9 => fun x => x^10
  | _ => fun _ => 0

/-- Select the matching rate family, using zero outside the explicit orders. -/
def q : ℕ → ℕ → ℝ → ℝ
  | 1 => q1
  | 2 => q2
  | 3 => q3
  | 4 => q4
  | 5 => q5
  | 6 => q6
  | 7 => q7
  | 8 => q8
  | 9 => q9
  | 10 => q10
  | _ => fun _ _ => 0

/-- Order 1, index 1. The final active row has identical weight and rate. -/
private theorem row_1_0 :
    Row 1 0 (p1 0) (q1 0) (p1 1) (q1 1) := by
  refine ⟨by norm_num [p1], by norm_num [p1], ?_, ?_, ?_, by norm_num [q1]⟩
  -- A single power gains the degree factor 1.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 1).const_mul 1), ?_⟩
    norm_num [q1]
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p1, q1]
    ring
  -- A positive input raised to power 1 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q1 0 x = x^1 * (1) := by
      simp only [q1]
      ring
    rw [e]
    positivity

/-- Order 2, index 1. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_2_0 :
    Row 2 0 (p2 0) (q2 0) (p2 1) (q2 1) := by
  refine ⟨by norm_num [p2], by norm_num [p2], ?_, ?_, ?_, by norm_num [q2]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 1).const_mul 4).sub ((d.pow 2).const_mul 2)), ?_⟩
    norm_num [q2]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p2, q2]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 4.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q2 0 x = x^1 * (1 - x) * (4) := by
      simp only [q2]
      ring
    rw [e]
    positivity

/-- Order 2, index 2. The final active row has identical weight and rate. -/
private theorem row_2_1 :
    Row 2 1 (p2 1) (q2 1) (p2 2) (q2 2) := by
  refine ⟨by norm_num [p2], by norm_num [p2], ?_, ?_, ?_, by norm_num [q2]⟩
  -- A single power gains the degree factor 2.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 2).const_mul 1), ?_⟩
    norm_num [q2]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p2, q2]
    ring
  -- A positive input raised to power 2 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q2 1 x = x^2 * (1) := by
      simp only [q2]
      ring
    rw [e]
    positivity

/-- Order 3, index 1. The initial weight is 3 and the rate at input one is one. -/
private theorem row_3_0 :
    Row 3 0 (p3 0) (q3 0) (p3 1) (q3 1) := by
  refine ⟨by norm_num [p3], by norm_num [p3], ?_, ?_, ?_, by norm_num [q3]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 1).const_mul 10).sub ((d.pow 2).const_mul 12)).add ((d.pow 3).const_mul 5)), ?_⟩
    norm_num [q3]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p3, q3]
    ring
  -- The power is positive. The square is nonnegative and the constant 2/5 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q3 0 x = x^1 * (3/5 * (4 - 5 * x)^2 + 2/5) := by
      simp only [q3]
      ring
    rw [e]
    positivity

/-- Order 3, index 2. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_3_1 :
    Row 3 1 (p3 1) (q3 1) (p3 2) (q3 2) := by
  refine ⟨by norm_num [p3], by norm_num [p3], ?_, ?_, ?_, by norm_num [q3]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 2).const_mul 6).sub ((d.pow 3).const_mul 4)), ?_⟩
    norm_num [q3]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p3, q3]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 6.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q3 1 x = x^2 * (1 - x) * (6) := by
      simp only [q3]
      ring
    rw [e]
    positivity

/-- Order 3, index 3. The final active row has identical weight and rate. -/
private theorem row_3_2 :
    Row 3 2 (p3 2) (q3 2) (p3 3) (q3 3) := by
  refine ⟨by norm_num [p3], by norm_num [p3], ?_, ?_, ?_, by norm_num [q3]⟩
  -- A single power gains the degree factor 3.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 3).const_mul 1), ?_⟩
    norm_num [q3]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p3, q3]
    ring
  -- A positive input raised to power 3 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q3 2 x = x^3 * (1) := by
      simp only [q3]
      ring
    rw [e]
    positivity

/-- Order 4, index 1. The initial weight is 4 and the rate at input one is zero. -/
private theorem row_4_0 :
    Row 4 0 (p4 0) (q4 0) (p4 1) (q4 1) := by
  refine ⟨by norm_num [p4], by norm_num [p4], ?_, ?_, ?_, by norm_num [q4]⟩
  -- Differentiate the 4 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((d.pow 1).const_mul 20).sub ((d.pow 2).const_mul 42)).add ((d.pow 3).const_mul 40)).sub ((d.pow 4).const_mul 14)), ?_⟩
    norm_num [q4]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p4, q4]
    ring
  -- Both outside factors are positive. The square is nonnegative and the constant 12/7 gives
  -- strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q4 0 x = x^1 * (1 - x) * (8/7 * (4 - 7 * x)^2 + 12/7) := by
      simp only [q4]
      ring
    rw [e]
    positivity

/-- Order 4, index 2. The initial weight is 3 and the rate at input one is one. -/
private theorem row_4_1 :
    Row 4 1 (p4 1) (q4 1) (p4 2) (q4 2) := by
  refine ⟨by norm_num [p4], by norm_num [p4], ?_, ?_, ?_, by norm_num [q4]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 2).const_mul 21).sub ((d.pow 3).const_mul 32)).add ((d.pow 4).const_mul 14)), ?_⟩
    norm_num [q4]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p4, q4]
    ring
  -- The power is positive. The square is nonnegative and the constant 3/7 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q4 1 x = x^2 * (4/7 * (6 - 7 * x)^2 + 3/7) := by
      simp only [q4]
      ring
    rw [e]
    positivity

/-- Order 4, index 3. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_4_2 :
    Row 4 2 (p4 2) (q4 2) (p4 3) (q4 3) := by
  refine ⟨by norm_num [p4], by norm_num [p4], ?_, ?_, ?_, by norm_num [q4]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 3 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 3).const_mul 8).sub ((d.pow 4).const_mul 6)), ?_⟩
    norm_num [q4]; ring
  -- Subtract the rate. This cancels degree 3 and gives the next weight plus its rate.
  · intro x
    simp only [p4, q4]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 8.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q4 2 x = x^3 * (1 - x) * (8) := by
      simp only [q4]
      ring
    rw [e]
    positivity

/-- Order 4, index 4. The final active row has identical weight and rate. -/
private theorem row_4_3 :
    Row 4 3 (p4 3) (q4 3) (p4 4) (q4 4) := by
  refine ⟨by norm_num [p4], by norm_num [p4], ?_, ?_, ?_, by norm_num [q4]⟩
  -- A single power gains the degree factor 4.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 4).const_mul 1), ?_⟩
    norm_num [q4]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p4, q4]
    ring
  -- A positive input raised to power 4 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q4 3 x = x^4 * (1) := by
      simp only [q4]
      ring
    rw [e]
    positivity

/-- Order 5, index 1. The initial weight is 5 and the rate at input one is one. -/
private theorem row_5_0 :
    Row 5 0 (p5 0) (q5 0) (p5 1) (q5 1) := by
  refine ⟨by norm_num [p5], by norm_num [p5], ?_, ?_, ?_, by norm_num [q5]⟩
  -- Differentiate the 5 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((d.pow 1).const_mul 35).sub ((d.pow 2).const_mul 112)).add ((d.pow 3).const_mul 180)).sub ((d.pow 4).const_mul 140)).add ((d.pow 5).const_mul 42)), ?_⟩
    norm_num [q5]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p5, q5]
    ring
  -- The power is positive. The sum of 2 weighted squares is nonnegative and the constant 9/35
  -- gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q5 0 x = x^1 * (10/21 * (21 * x^2 - 28 * x + 8)^2 + 4/15 * (4 - 5 * x)^2 + 9/35) := by
      simp only [q5]
      ring
    rw [e]
    positivity

/-- Order 5, index 2. The initial weight is 4 and the rate at input one is zero. -/
private theorem row_5_1 :
    Row 5 1 (p5 1) (q5 1) (p5 2) (q5 2) := by
  refine ⟨by norm_num [p5], by norm_num [p5], ?_, ?_, ?_, by norm_num [q5]⟩
  -- Differentiate the 4 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((d.pow 2).const_mul 56).sub ((d.pow 3).const_mul 144)).add ((d.pow 4).const_mul 140)).sub ((d.pow 5).const_mul 48)), ?_⟩
    norm_num [q5]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p5, q5]
    ring
  -- Both outside factors are positive. The square is nonnegative and the constant 8/3 gives
  -- strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q5 1 x = x^2 * (1 - x) * (40/3 * (2 - 3 * x)^2 + 8/3) := by
      simp only [q5]
      ring
    rw [e]
    positivity

/-- Order 5, index 3. The initial weight is 3 and the rate at input one is one. -/
private theorem row_5_2 :
    Row 5 2 (p5 2) (q5 2) (p5 3) (q5 3) := by
  refine ⟨by norm_num [p5], by norm_num [p5], ?_, ?_, ?_, by norm_num [q5]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives 3 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 3).const_mul 36).sub ((d.pow 4).const_mul 60)).add ((d.pow 5).const_mul 27)), ?_⟩
    norm_num [q5]; ring
  -- Subtract the rate. This cancels degree 3 and gives the next weight plus its rate.
  · intro x
    simp only [p5, q5]
    ring
  -- The power is positive. The square is nonnegative and the constant 4/9 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q5 2 x = x^3 * (5/9 * (8 - 9 * x)^2 + 4/9) := by
      simp only [q5]
      ring
    rw [e]
    positivity

/-- Order 5, index 4. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_5_3 :
    Row 5 3 (p5 3) (q5 3) (p5 4) (q5 4) := by
  refine ⟨by norm_num [p5], by norm_num [p5], ?_, ?_, ?_, by norm_num [q5]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 4 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 4).const_mul 10).sub ((d.pow 5).const_mul 8)), ?_⟩
    norm_num [q5]; ring
  -- Subtract the rate. This cancels degree 4 and gives the next weight plus its rate.
  · intro x
    simp only [p5, q5]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 10.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q5 3 x = x^4 * (1 - x) * (10) := by
      simp only [q5]
      ring
    rw [e]
    positivity

/-- Order 5, index 5. The final active row has identical weight and rate. -/
private theorem row_5_4 :
    Row 5 4 (p5 4) (q5 4) (p5 5) (q5 5) := by
  refine ⟨by norm_num [p5], by norm_num [p5], ?_, ?_, ?_, by norm_num [q5]⟩
  -- A single power gains the degree factor 5.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 5).const_mul 1), ?_⟩
    norm_num [q5]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p5, q5]
    ring
  -- A positive input raised to power 5 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q5 4 x = x^5 * (1) := by
      simp only [q5]
      ring
    rw [e]
    positivity

/-- Order 6, index 1. The initial weight is 6 and the rate at input one is zero. -/
private theorem row_6_0 :
    Row 6 0 (p6 0) (q6 0) (p6 1) (q6 1) := by
  refine ⟨by norm_num [p6], by norm_num [p6], ?_, ?_, ?_, by norm_num [q6]⟩
  -- Differentiate the 6 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((d.pow 1).const_mul 56).sub ((d.pow 2).const_mul 252)).add ((d.pow 3).const_mul 600)).sub ((d.pow 4).const_mul 770)).add ((d.pow 5).const_mul 504)).sub ((d.pow 6).const_mul 132)), ?_⟩
    norm_num [q6]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p6, q6]
    ring
  -- Both outside factors are positive. The sum of 2 weighted squares is nonnegative and the
  -- constant 8/7 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q6 0 x = x^1 * (1 - x) * (8/11 * (33 * x^2 - 36 * x + 8)^2 + 40/77 * (4 - 7 * x)^2 + 8/7) := by
      simp only [q6]
      ring
    rw [e]
    positivity

/-- Order 6, index 2. The initial weight is 5 and the rate at input one is one. -/
private theorem row_6_1 :
    Row 6 1 (p6 1) (q6 1) (p6 2) (q6 2) := by
  refine ⟨by norm_num [p6], by norm_num [p6], ?_, ?_, ?_, by norm_num [q6]⟩
  -- Differentiate the 5 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((d.pow 2).const_mul 126).sub ((d.pow 3).const_mul 480)).add ((d.pow 4).const_mul 770)).sub ((d.pow 5).const_mul 576)).add ((d.pow 6).const_mul 165)), ?_⟩
    norm_num [q6]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p6, q6]
    ring
  -- The power is positive. The sum of 2 weighted squares is nonnegative and the constant 2/7
  -- gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q6 1 x = x^2 * (5/11 * (33 * x^2 - 48 * x + 16)^2 + 20/77 * (6 - 7 * x)^2 + 2/7) := by
      simp only [q6]
      ring
    rw [e]
    positivity

/-- Order 6, index 3. The initial weight is 4 and the rate at input one is zero. -/
private theorem row_6_2 :
    Row 6 2 (p6 2) (q6 2) (p6 3) (q6 3) := by
  refine ⟨by norm_num [p6], by norm_num [p6], ?_, ?_, ?_, by norm_num [q6]⟩
  -- Differentiate the 4 powers term by term. Multiplying by the input gives 3 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((d.pow 3).const_mul 120).sub ((d.pow 4).const_mul 330)).add ((d.pow 5).const_mul 324)).sub ((d.pow 6).const_mul 110)), ?_⟩
    norm_num [q6]; ring
  -- Subtract the rate. This cancels degree 3 and gives the next weight plus its rate.
  · intro x
    simp only [p6, q6]
    ring
  -- Both outside factors are positive. The square is nonnegative and the constant 40/11 gives
  -- strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q6 2 x = x^3 * (1 - x) * (20/11 * (8 - 11 * x)^2 + 40/11) := by
      simp only [q6]
      ring
    rw [e]
    positivity

/-- Order 6, index 4. The initial weight is 3 and the rate at input one is one. -/
private theorem row_6_3 :
    Row 6 3 (p6 3) (q6 3) (p6 4) (q6 4) := by
  refine ⟨by norm_num [p6], by norm_num [p6], ?_, ?_, ?_, by norm_num [q6]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives 4 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 4).const_mul 55).sub ((d.pow 5).const_mul 96)).add ((d.pow 6).const_mul 44)), ?_⟩
    norm_num [q6]; ring
  -- Subtract the rate. This cancels degree 4 and gives the next weight plus its rate.
  · intro x
    simp only [p6, q6]
    ring
  -- The power is positive. The square is nonnegative and the constant 5/11 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q6 3 x = x^4 * (6/11 * (10 - 11 * x)^2 + 5/11) := by
      simp only [q6]
      ring
    rw [e]
    positivity

/-- Order 6, index 5. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_6_4 :
    Row 6 4 (p6 4) (q6 4) (p6 5) (q6 5) := by
  refine ⟨by norm_num [p6], by norm_num [p6], ?_, ?_, ?_, by norm_num [q6]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 5 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 5).const_mul 12).sub ((d.pow 6).const_mul 10)), ?_⟩
    norm_num [q6]; ring
  -- Subtract the rate. This cancels degree 5 and gives the next weight plus its rate.
  · intro x
    simp only [p6, q6]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 12.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q6 4 x = x^5 * (1 - x) * (12) := by
      simp only [q6]
      ring
    rw [e]
    positivity

/-- Order 6, index 6. The final active row has identical weight and rate. -/
private theorem row_6_5 :
    Row 6 5 (p6 5) (q6 5) (p6 6) (q6 6) := by
  refine ⟨by norm_num [p6], by norm_num [p6], ?_, ?_, ?_, by norm_num [q6]⟩
  -- A single power gains the degree factor 6.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 6).const_mul 1), ?_⟩
    norm_num [q6]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p6, q6]
    ring
  -- A positive input raised to power 6 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q6 5 x = x^6 * (1) := by
      simp only [q6]
      ring
    rw [e]
    positivity

/-- Order 7, index 1. The initial weight is 7 and the rate at input one is one. -/
private theorem row_7_0 :
    Row 7 0 (p7 0) (q7 0) (p7 1) (q7 1) := by
  refine ⟨by norm_num [p7], by norm_num [p7], ?_, ?_, ?_, by norm_num [q7]⟩
  -- Differentiate the 7 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((((d.pow 1).const_mul 84).sub ((d.pow 2).const_mul 504)).add ((d.pow 3).const_mul 1650)).sub ((d.pow 4).const_mul 3080)).add ((d.pow 5).const_mul 3276)).sub ((d.pow 6).const_mul 1848)).add ((d.pow 7).const_mul 429)), ?_⟩
    norm_num [q7]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p7, q7]
    ring
  -- The power is positive. The sum of 3 weighted squares is nonnegative and the constant 4/21
  -- gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q7 0 x = x^1 * (7/429 * (-429 * x^3 + 792 * x^2 - 432 * x + 64)^2 + 20/91 * (21 * x^2 - 28 * x + 8)^2 + 2/11 * (4 - 5 * x)^2 + 4/21) := by
      simp only [q7]
      ring
    rw [e]
    positivity

/-- Order 7, index 2. The initial weight is 6 and the rate at input one is zero. -/
private theorem row_7_1 :
    Row 7 1 (p7 1) (q7 1) (p7 2) (q7 2) := by
  refine ⟨by norm_num [p7], by norm_num [p7], ?_, ?_, ?_, by norm_num [q7]⟩
  -- Differentiate the 6 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((d.pow 2).const_mul 252).sub ((d.pow 3).const_mul 1320)).add ((d.pow 4).const_mul 3080)).sub ((d.pow 5).const_mul 3744)).add ((d.pow 6).const_mul 2310)).sub ((d.pow 7).const_mul 572)), ?_⟩
    norm_num [q7]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p7, q7]
    ring
  -- Both outside factors are positive. The sum of 2 weighted squares is nonnegative and the
  -- constant 20/11 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q7 1 x = x^2 * (1 - x) * (14/143 * (143 * x^2 - 176 * x + 48)^2 + 80/13 * (2 - 3 * x)^2 + 20/11) := by
      simp only [q7]
      ring
    rw [e]
    positivity

/-- Order 7, index 3. The initial weight is 5 and the rate at input one is one. -/
private theorem row_7_2 :
    Row 7 2 (p7 2) (q7 2) (p7 3) (q7 3) := by
  refine ⟨by norm_num [p7], by norm_num [p7], ?_, ?_, ?_, by norm_num [q7]⟩
  -- Differentiate the 5 powers term by term. Multiplying by the input gives 3 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((d.pow 3).const_mul 330).sub ((d.pow 4).const_mul 1320)).add ((d.pow 5).const_mul 2106)).sub ((d.pow 6).const_mul 1540)).add ((d.pow 7).const_mul 429)), ?_⟩
    norm_num [q7]; ring
  -- Subtract the rate. This cancels degree 3 and gives the next weight plus its rate.
  · intro x
    simp only [p7, q7]
    ring
  -- The power is positive. The sum of 2 weighted squares is nonnegative and the constant 10/33
  -- gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q7 2 x = x^3 * (7/143 * (143 * x^2 - 220 * x + 80)^2 + 10/39 * (8 - 9 * x)^2 + 10/33) := by
      simp only [q7]
      ring
    rw [e]
    positivity

/-- Order 7, index 4. The initial weight is 4 and the rate at input one is zero. -/
private theorem row_7_3 :
    Row 7 3 (p7 3) (q7 3) (p7 4) (q7 4) := by
  refine ⟨by norm_num [p7], by norm_num [p7], ?_, ?_, ?_, by norm_num [q7]⟩
  -- Differentiate the 4 powers term by term. Multiplying by the input gives 4 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((d.pow 4).const_mul 220).sub ((d.pow 5).const_mul 624)).add ((d.pow 6).const_mul 616)).sub ((d.pow 7).const_mul 208)), ?_⟩
    norm_num [q7]; ring
  -- Subtract the rate. This cancels degree 4 and gives the next weight plus its rate.
  · intro x
    simp only [p7, q7]
    ring
  -- Both outside factors are positive. The square is nonnegative and the constant 60/13 gives
  -- strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q7 3 x = x^4 * (1 - x) * (28/13 * (10 - 13 * x)^2 + 60/13) := by
      simp only [q7]
      ring
    rw [e]
    positivity

/-- Order 7, index 5. The initial weight is 3 and the rate at input one is one. -/
private theorem row_7_4 :
    Row 7 4 (p7 4) (q7 4) (p7 5) (q7 5) := by
  refine ⟨by norm_num [p7], by norm_num [p7], ?_, ?_, ?_, by norm_num [q7]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives 5 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 5).const_mul 78).sub ((d.pow 6).const_mul 140)).add ((d.pow 7).const_mul 65)), ?_⟩
    norm_num [q7]; ring
  -- Subtract the rate. This cancels degree 5 and gives the next weight plus its rate.
  · intro x
    simp only [p7, q7]
    ring
  -- The power is positive. The square is nonnegative and the constant 6/13 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q7 4 x = x^5 * (7/13 * (12 - 13 * x)^2 + 6/13) := by
      simp only [q7]
      ring
    rw [e]
    positivity

/-- Order 7, index 6. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_7_5 :
    Row 7 5 (p7 5) (q7 5) (p7 6) (q7 6) := by
  refine ⟨by norm_num [p7], by norm_num [p7], ?_, ?_, ?_, by norm_num [q7]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 6 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 6).const_mul 14).sub ((d.pow 7).const_mul 12)), ?_⟩
    norm_num [q7]; ring
  -- Subtract the rate. This cancels degree 6 and gives the next weight plus its rate.
  · intro x
    simp only [p7, q7]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 14.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q7 5 x = x^6 * (1 - x) * (14) := by
      simp only [q7]
      ring
    rw [e]
    positivity

/-- Order 7, index 7. The final active row has identical weight and rate. -/
private theorem row_7_6 :
    Row 7 6 (p7 6) (q7 6) (p7 7) (q7 7) := by
  refine ⟨by norm_num [p7], by norm_num [p7], ?_, ?_, ?_, by norm_num [q7]⟩
  -- A single power gains the degree factor 7.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 7).const_mul 1), ?_⟩
    norm_num [q7]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p7, q7]
    ring
  -- A positive input raised to power 7 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q7 6 x = x^7 * (1) := by
      simp only [q7]
      ring
    rw [e]
    positivity

/-- Order 8, index 1. The initial weight is 8 and the rate at input one is zero. -/
private theorem row_8_0 :
    Row 8 0 (p8 0) (q8 0) (p8 1) (q8 1) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- Differentiate the 8 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((((d.pow 1).const_mul 120).sub ((d.pow 2).const_mul 924)).add ((d.pow 3).const_mul 3960)).sub ((d.pow 4).const_mul 10010)).add ((d.pow 5).const_mul 15288)).sub ((d.pow 6).const_mul 13860)).add ((d.pow 7).const_mul 6864)).sub ((d.pow 8).const_mul 1430)), ?_⟩
    norm_num [q8]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p8, q8]
    ring
  -- Both outside factors are positive. The sum of 3 weighted squares is nonnegative and the
  -- constant 200/231 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 0 x = x^1 * (1 - x) * (16/715 * (-715 * x^3 + 1144 * x^2 - 528 * x + 64)^2 + 56/165 * (33 * x^2 - 36 * x + 8)^2 + 360/1001 * (4 - 7 * x)^2 + 200/231) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 8, index 2. The initial weight is 7 and the rate at input one is one. -/
private theorem row_8_1 :
    Row 8 1 (p8 1) (q8 1) (p8 2) (q8 2) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- Differentiate the 7 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((((d.pow 2).const_mul 462).sub ((d.pow 3).const_mul 3168)).add ((d.pow 4).const_mul 10010)).sub ((d.pow 5).const_mul 17472)).add ((d.pow 6).const_mul 17325)).sub ((d.pow 7).const_mul 9152)).add ((d.pow 8).const_mul 2002)), ?_⟩
    norm_num [q8]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p8, q8]
    ring
  -- The power is positive. The sum of 3 weighted squares is nonnegative and the constant
  -- 50/231 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 1 x = x^2 * (56/143 * (-143 * x^3 + 286 * x^2 - 176 * x + 32)^2 + 7/33 * (33 * x^2 - 48 * x + 16)^2 + 180/1001 * (6 - 7 * x)^2 + 50/231) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 8, index 3. The initial weight is 6 and the rate at input one is zero. -/
private theorem row_8_2 :
    Row 8 2 (p8 2) (q8 2) (p8 3) (q8 3) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- Differentiate the 6 powers term by term. Multiplying by the input gives 3 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((d.pow 3).const_mul 792).sub ((d.pow 4).const_mul 4290)).add ((d.pow 5).const_mul 9828)).sub ((d.pow 6).const_mul 11550)).add ((d.pow 7).const_mul 6864)).sub ((d.pow 8).const_mul 1638)), ?_⟩
    norm_num [q8]; ring
  -- Subtract the rate. This cancels degree 3 and gives the next weight plus its rate.
  · intro x
    simp only [p8, q8]
    ring
  -- Both outside factors are positive. The sum of 2 weighted squares is nonnegative and the
  -- constant 360/143 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 2 x = x^3 * (1 - x) * (112/39 * (39 * x^2 - 52 * x + 16)^2 + 28/33 * (8 - 11 * x)^2 + 360/143) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 8, index 4. The initial weight is 5 and the rate at input one is one. -/
private theorem row_8_3 :
    Row 8 3 (p8 3) (q8 3) (p8 4) (q8 4) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- Differentiate the 5 powers term by term. Multiplying by the input gives 4 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((d.pow 4).const_mul 715).sub ((d.pow 5).const_mul 2912)).add ((d.pow 6).const_mul 4620)).sub ((d.pow 7).const_mul 3328)).add ((d.pow 8).const_mul 910)), ?_⟩
    norm_num [q8]; ring
  -- Subtract the rate. This cancels degree 4 and gives the next weight plus its rate.
  · intro x
    simp only [p8, q8]
    ring
  -- The power is positive. The sum of 2 weighted squares is nonnegative and the constant
  -- 45/143 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 3 x = x^4 * (28/65 * (65 * x^2 - 104 * x + 40)^2 + 14/55 * (10 - 11 * x)^2 + 45/143) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 8, index 5. The initial weight is 4 and the rate at input one is zero. -/
private theorem row_8_4 :
    Row 8 4 (p8 4) (q8 4) (p8 5) (q8 5) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- Differentiate the 4 powers term by term. Multiplying by the input gives 5 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((d.pow 5).const_mul 364).sub ((d.pow 6).const_mul 1050)).add ((d.pow 7).const_mul 1040)).sub ((d.pow 8).const_mul 350)), ?_⟩
    norm_num [q8]; ring
  -- Subtract the rate. This cancels degree 5 and gives the next weight plus its rate.
  · intro x
    simp only [p8, q8]
    ring
  -- Both outside factors are positive. The square is nonnegative and the constant 28/5 gives
  -- strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 4 x = x^5 * (1 - x) * (112/5 * (4 - 5 * x)^2 + 28/5) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 8, index 6. The initial weight is 3 and the rate at input one is one. -/
private theorem row_8_5 :
    Row 8 5 (p8 5) (q8 5) (p8 6) (q8 6) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives 6 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 6).const_mul 105).sub ((d.pow 7).const_mul 192)).add ((d.pow 8).const_mul 90)), ?_⟩
    norm_num [q8]; ring
  -- Subtract the rate. This cancels degree 6 and gives the next weight plus its rate.
  · intro x
    simp only [p8, q8]
    ring
  -- The power is positive. The square is nonnegative and the constant 7/15 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 5 x = x^6 * (8/15 * (14 - 15 * x)^2 + 7/15) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 8, index 7. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_8_6 :
    Row 8 6 (p8 6) (q8 6) (p8 7) (q8 7) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 7 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 7).const_mul 16).sub ((d.pow 8).const_mul 14)), ?_⟩
    norm_num [q8]; ring
  -- Subtract the rate. This cancels degree 7 and gives the next weight plus its rate.
  · intro x
    simp only [p8, q8]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 16.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 6 x = x^7 * (1 - x) * (16) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 8, index 8. The final active row has identical weight and rate. -/
private theorem row_8_7 :
    Row 8 7 (p8 7) (q8 7) (p8 8) (q8 8) := by
  refine ⟨by norm_num [p8], by norm_num [p8], ?_, ?_, ?_, by norm_num [q8]⟩
  -- A single power gains the degree factor 8.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 8).const_mul 1), ?_⟩
    norm_num [q8]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p8, q8]
    ring
  -- A positive input raised to power 8 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q8 7 x = x^8 * (1) := by
      simp only [q8]
      ring
    rw [e]
    positivity

/-- Order 9, index 1. The initial weight is 9 and the rate at input one is one. -/
private theorem row_9_0 :
    Row 9 0 (p9 0) (q9 0) (p9 1) (q9 1) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 9 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((((((d.pow 1).const_mul 165).sub ((d.pow 2).const_mul 1584)).add ((d.pow 3).const_mul 8580)).sub ((d.pow 4).const_mul 28028)).add ((d.pow 5).const_mul 57330)).sub ((d.pow 6).const_mul 73920)).add ((d.pow 7).const_mul 58344)).sub ((d.pow 8).const_mul 25740)).add ((d.pow 9).const_mul 4862)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- The power is positive. The sum of 4 weighted squares is nonnegative and the constant 5/33
  -- gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 0 x = x^1 * (18/2431 * (2431 * x^4 - 5720 * x^3 + 4576 * x^2 - 1408 * x + 128)^2 + 56/7293 * (-429 * x^3 + 792 * x^2 - 432 * x + 64)^2 + 2/13 * (21 * x^2 - 28 * x + 8)^2 + 20/143 * (4 - 5 * x)^2 + 5/33) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 2. The initial weight is 8 and the rate at input one is zero. -/
private theorem row_9_1 :
    Row 9 1 (p9 1) (q9 1) (p9 2) (q9 2) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 8 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((((d.pow 2).const_mul 792).sub ((d.pow 3).const_mul 6864)).add ((d.pow 4).const_mul 28028)).sub ((d.pow 5).const_mul 65520)).add ((d.pow 6).const_mul 92400)).sub ((d.pow 7).const_mul 77792)).add ((d.pow 8).const_mul 36036)).sub ((d.pow 9).const_mul 7072)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- Both outside factors are positive. The sum of 3 weighted squares is nonnegative and the
  -- constant 200/143 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 1 x = x^2 * (1 - x) * (144/221 * (-221 * x^3 + 390 * x^2 - 208 * x + 32)^2 + 112/2431 * (143 * x^2 - 176 * x + 48)^2 + 56/13 * (2 - 3 * x)^2 + 200/143) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 3. The initial weight is 7 and the rate at input one is one. -/
private theorem row_9_2 :
    Row 9 2 (p9 2) (q9 2) (p9 3) (q9 3) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 7 powers term by term. Multiplying by the input gives 3 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((((d.pow 3).const_mul 1716).sub ((d.pow 4).const_mul 12012)).add ((d.pow 5).const_mul 36855)).sub ((d.pow 6).const_mul 61600)).add ((d.pow 7).const_mul 58344)).sub ((d.pow 8).const_mul 29484)).add ((d.pow 9).const_mul 6188)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 3 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- The power is positive. The sum of 3 weighted squares is nonnegative and the constant
  -- 100/429 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 2 x = x^3 * (84/221 * (-221 * x^3 + 468 * x^2 - 312 * x + 64)^2 + 56/2431 * (143 * x^2 - 220 * x + 80)^2 + 7/39 * (8 - 9 * x)^2 + 100/429) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 4. The initial weight is 6 and the rate at input one is zero. -/
private theorem row_9_3 :
    Row 9 3 (p9 3) (q9 3) (p9 4) (q9 4) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 6 powers term by term. Multiplying by the input gives 4 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((d.pow 4).const_mul 2002).sub ((d.pow 5).const_mul 10920)).add ((d.pow 6).const_mul 24640)).sub ((d.pow 7).const_mul 28288)).add ((d.pow 8).const_mul 16380)).sub ((d.pow 9).const_mul 3808)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 4 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- Both outside factors are positive. The sum of 2 weighted squares is nonnegative and the
  -- constant 42/13 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 3 x = x^4 * (1 - x) * (504/17 * (17 * x^2 - 24 * x + 8)^2 + 224/221 * (10 - 13 * x)^2 + 42/13) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 5. The initial weight is 5 and the rate at input one is one. -/
private theorem row_9_4 :
    Row 9 4 (p9 4) (q9 4) (p9 5) (q9 5) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 5 powers term by term. Multiplying by the input gives 5 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((d.pow 5).const_mul 1365).sub ((d.pow 6).const_mul 5600)).add ((d.pow 7).const_mul 8840)).sub ((d.pow 8).const_mul 6300)).add ((d.pow 9).const_mul 1700)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 5 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- The power is positive. The sum of 2 weighted squares is nonnegative and the constant 21/65
  -- gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 4 x = x^5 * (36/85 * (85 * x^2 - 140 * x + 56)^2 + 56/221 * (12 - 13 * x)^2 + 21/65) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 6. The initial weight is 4 and the rate at input one is zero. -/
private theorem row_9_5 :
    Row 9 5 (p9 5) (q9 5) (p9 6) (q9 6) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 4 powers term by term. Multiplying by the input gives 6 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((d.pow 6).const_mul 560).sub ((d.pow 7).const_mul 1632)).add ((d.pow 8).const_mul 1620)).sub ((d.pow 9).const_mul 544)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 6 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- Both outside factors are positive. The square is nonnegative and the constant 112/17 gives
  -- strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 5 x = x^6 * (1 - x) * (48/17 * (14 - 17 * x)^2 + 112/17) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 7. The initial weight is 3 and the rate at input one is one. -/
private theorem row_9_6 :
    Row 9 6 (p9 6) (q9 6) (p9 7) (q9 7) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives 7 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 7).const_mul 136).sub ((d.pow 8).const_mul 252)).add ((d.pow 9).const_mul 119)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 7 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- The power is positive. The square is nonnegative and the constant 8/17 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 6 x = x^7 * (9/17 * (16 - 17 * x)^2 + 8/17) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 8. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_9_7 :
    Row 9 7 (p9 7) (q9 7) (p9 8) (q9 8) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 8 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 8).const_mul 18).sub ((d.pow 9).const_mul 16)), ?_⟩
    norm_num [q9]; ring
  -- Subtract the rate. This cancels degree 8 and gives the next weight plus its rate.
  · intro x
    simp only [p9, q9]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 18.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 7 x = x^8 * (1 - x) * (18) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 9, index 9. The final active row has identical weight and rate. -/
private theorem row_9_8 :
    Row 9 8 (p9 8) (q9 8) (p9 9) (q9 9) := by
  refine ⟨by norm_num [p9], by norm_num [p9], ?_, ?_, ?_, by norm_num [q9]⟩
  -- A single power gains the degree factor 9.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 9).const_mul 1), ?_⟩
    norm_num [q9]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p9, q9]
    ring
  -- A positive input raised to power 9 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q9 8 x = x^9 * (1) := by
      simp only [q9]
      ring
    rw [e]
    positivity

/-- Order 10, index 1. The initial weight is 10 and the rate at input one is zero. -/
private theorem row_10_0 :
    Row 10 0 (p10 0) (q10 0) (p10 1) (q10 1) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 10 powers term by term. Multiplying by the input gives the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((((((d.pow 1).const_mul 220).sub ((d.pow 2).const_mul 2574)).add ((d.pow 3).const_mul 17160)).sub ((d.pow 4).const_mul 70070)).add ((d.pow 5).const_mul 183456)).sub ((d.pow 6).const_mul 314160)).add ((d.pow 7).const_mul 350064)).sub ((d.pow 8).const_mul 244530)).add ((d.pow 9).const_mul 97240)).sub ((d.pow 10).const_mul 16796)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 1 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- Both outside factors are positive. The sum of 4 weighted squares is nonnegative and the
  -- constant 100/143 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 0 x = x^1 * (1 - x) * (40/4199 * (4199 * x^4 - 8840 * x^3 + 6240 * x^2 - 1664 * x + 128)^2 + 144/13585 * (-715 * x^3 + 1144 * x^2 - 528 * x + 64)^2 + 224/935 * (33 * x^2 - 36 * x + 8)^2 + 40/143 * (4 - 7 * x)^2 + 100/143) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 2. The initial weight is 9 and the rate at input one is one. -/
private theorem row_10_1 :
    Row 10 1 (p10 1) (q10 1) (p10 2) (q10 2) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 9 powers term by term. Multiplying by the input gives 2 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((((((d.pow 2).const_mul 1287).sub ((d.pow 3).const_mul 13728)).add ((d.pow 4).const_mul 70070)).sub ((d.pow 5).const_mul 209664)).add ((d.pow 6).const_mul 392700)).sub ((d.pow 7).const_mul 466752)).add ((d.pow 8).const_mul 342342)).sub ((d.pow 9).const_mul 141440)).add ((d.pow 10).const_mul 25194)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 2 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- The power is positive. The sum of 4 weighted squares is nonnegative and the constant
  -- 25/143 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 1 x = x^2 * (30/4199 * (4199 * x^4 - 10608 * x^3 + 9360 * x^2 - 3328 * x + 384)^2 + 504/2717 * (-143 * x^3 + 286 * x^2 - 176 * x + 32)^2 + 28/187 * (33 * x^2 - 48 * x + 16)^2 + 20/143 * (6 - 7 * x)^2 + 25/143) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 3. The initial weight is 8 and the rate at input one is zero. -/
private theorem row_10_2 :
    Row 10 2 (p10 2) (q10 2) (p10 3) (q10 3) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 8 powers term by term. Multiplying by the input gives 3 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((((d.pow 3).const_mul 3432).sub ((d.pow 4).const_mul 30030)).add ((d.pow 5).const_mul 117936)).sub ((d.pow 6).const_mul 261800)).add ((d.pow 7).const_mul 350064)).sub ((d.pow 8).const_mul 280098)).add ((d.pow 9).const_mul 123760)).sub ((d.pow 10).const_mul 23256)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 3 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- Both outside factors are positive. The sum of 3 weighted squares is nonnegative and the
  -- constant 280/143 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 2 x = x^3 * (1 - x) * (240/323 * (-323 * x^3 + 612 * x^2 - 360 * x + 64)^2 + 336/247 * (39 * x^2 - 52 * x + 16)^2 + 112/187 * (8 - 11 * x)^2 + 280/143) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 4. The initial weight is 7 and the rate at input one is one. -/
private theorem row_10_3 :
    Row 10 3 (p10 3) (q10 3) (p10 4) (q10 4) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 7 powers term by term. Multiplying by the input gives 4 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((((d.pow 4).const_mul 5005).sub ((d.pow 5).const_mul 34944)).add ((d.pow 6).const_mul 104720)).sub ((d.pow 7).const_mul 169728)).add ((d.pow 8).const_mul 155610)).sub ((d.pow 9).const_mul 76160)).add ((d.pow 10).const_mul 15504)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 4 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- The power is positive. The sum of 3 weighted squares is nonnegative and the constant
  -- 35/143 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 3 x = x^4 * (120/323 * (-323 * x^3 + 714 * x^2 - 504 * x + 112)^2 + 252/1235 * (65 * x^2 - 104 * x + 40)^2 + 168/935 * (10 - 11 * x)^2 + 35/143) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 5. The initial weight is 6 and the rate at input one is zero. -/
private theorem row_10_4 :
    Row 10 4 (p10 4) (q10 4) (p10 5) (q10 5) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 6 powers term by term. Multiplying by the input gives 5 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((((d.pow 5).const_mul 4368).sub ((d.pow 6).const_mul 23800)).add ((d.pow 7).const_mul 53040)).sub ((d.pow 8).const_mul 59850)).add ((d.pow 9).const_mul 34000)).sub ((d.pow 10).const_mul 7752)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 5 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- Both outside factors are positive. The sum of 2 weighted squares is nonnegative and the
  -- constant 336/85 gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 4 x = x^5 * (1 - x) * (48/323 * (323 * x^2 - 476 * x + 168)^2 + 1008/95 * (4 - 5 * x)^2 + 336/85) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 6. The initial weight is 5 and the rate at input one is one. -/
private theorem row_10_5 :
    Row 10 5 (p10 5) (q10 5) (p10 6) (q10 6) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 5 powers term by term. Multiplying by the input gives 6 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((((d.pow 6).const_mul 2380).sub ((d.pow 7).const_mul 9792)).add ((d.pow 8).const_mul 15390)).sub ((d.pow 9).const_mul 10880)).add ((d.pow 10).const_mul 2907)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 6 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- The power is positive. The sum of 2 weighted squares is nonnegative and the constant 28/85
  -- gives strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 5 x = x^6 * (15/323 * (323 * x^2 - 544 * x + 224)^2 + 24/95 * (14 - 15 * x)^2 + 28/85) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 7. The initial weight is 4 and the rate at input one is zero. -/
private theorem row_10_6 :
    Row 10 6 (p10 6) (q10 6) (p10 7) (q10 7) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 4 powers term by term. Multiplying by the input gives 7 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((((d.pow 7).const_mul 816).sub ((d.pow 8).const_mul 2394)).add ((d.pow 9).const_mul 2380)).sub ((d.pow 10).const_mul 798)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 7 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- Both outside factors are positive. The square is nonnegative and the constant 144/19 gives
  -- strict positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 6 x = x^7 * (1 - x) * (60/19 * (16 - 19 * x)^2 + 144/19) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 8. The initial weight is 3 and the rate at input one is one. -/
private theorem row_10_7 :
    Row 10 7 (p10 7) (q10 7) (p10 8) (q10 8) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 3 powers term by term. Multiplying by the input gives 8 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((((d.pow 8).const_mul 171).sub ((d.pow 9).const_mul 320)).add ((d.pow 10).const_mul 152)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 8 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- The power is positive. The square is nonnegative and the constant 9/19 gives strict
  -- positivity.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 7 x = x^8 * (10/19 * (18 - 19 * x)^2 + 9/19) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 9. The initial weight is 2 and the rate at input one is zero. -/
private theorem row_10_8 :
    Row 10 8 (p10 8) (q10 8) (p10 9) (q10 9) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- Differentiate the 2 powers term by term. Multiplying by the input gives 9 times the rate.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, (((d.pow 9).const_mul 20).sub ((d.pow 10).const_mul 18)), ?_⟩
    norm_num [q10]; ring
  -- Subtract the rate. This cancels degree 9 and gives the next weight plus its rate.
  · intro x
    simp only [p10, q10]
    ring
  -- Both outside factors are positive. The remaining factor is the positive constant 20.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 8 x = x^9 * (1 - x) * (20) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Order 10, index 10. The final active row has identical weight and rate. -/
private theorem row_10_9 :
    Row 10 9 (p10 9) (q10 9) (p10 10) (q10 10) := by
  refine ⟨by norm_num [p10], by norm_num [p10], ?_, ?_, ?_, by norm_num [q10]⟩
  -- A single power gains the degree factor 10.
  · intro x
    have d := hasDerivAt_id' x
    refine ⟨_, ((d.pow 10).const_mul 1), ?_⟩
    norm_num [q10]; ring
  -- Equal polynomials cancel and the following row is zero.
  · intro x
    simp only [p10, q10]
    ring
  -- A positive input raised to power 10 is positive.
  · intro x hx h
    have hy : 0 < 1-x := sub_pos.mpr h
    have e : q10 9 x = x^10 * (1) := by
      simp only [q10]
      ring
    rw [e]
    positivity

/-- Every active row up to order ten satisfies its endpoint, derivative, recurrence and sign
conditions. -/
private theorem verified (hn : n ≤ 10) :
    ∀ i < n, Row n i (p n i) (q n i) (p n (i+1)) (q n (i+1)) := by
  -- At order zero there is no active row to check.
  by_cases h0 : n = 0
  · subst n
    exact (fun i h => (Nat.not_lt_zero i h).elim)
  -- At each positive order collect the row proofs in increasing order of the stored index.
  by_cases h1 : n = 1
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_1_0⟩
  by_cases h2 : n = 2
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_2_0⟩, row_2_1⟩
  by_cases h3 : n = 3
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_3_0⟩, row_3_1⟩, row_3_2⟩
  by_cases h4 : n = 4
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_4_0⟩, row_4_1⟩, row_4_2⟩, row_4_3⟩
  by_cases h5 : n = 5
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_5_0⟩, row_5_1⟩, row_5_2⟩, row_5_3⟩, row_5_4⟩
  by_cases h6 : n = 6
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_6_0⟩, row_6_1⟩, row_6_2⟩, row_6_3⟩, row_6_4⟩, row_6_5⟩
  by_cases h7 : n = 7
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_7_0⟩, row_7_1⟩, row_7_2⟩, row_7_3⟩, row_7_4⟩, row_7_5⟩, row_7_6⟩
  by_cases h8 : n = 8
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_8_0⟩, row_8_1⟩, row_8_2⟩, row_8_3⟩, row_8_4⟩, row_8_5⟩, row_8_6⟩, row_8_7⟩
  by_cases h9 : n = 9
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_9_0⟩, row_9_1⟩, row_9_2⟩, row_9_3⟩, row_9_4⟩, row_9_5⟩, row_9_6⟩, row_9_7⟩, row_9_8⟩
  by_cases h10 : n = 10
  · subst n
    exact Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨Nat.forall_lt_succ.mpr ⟨(fun i h => (Nat.not_lt_zero i h).elim), row_10_0⟩, row_10_1⟩, row_10_2⟩, row_10_3⟩, row_10_4⟩, row_10_5⟩, row_10_6⟩, row_10_7⟩, row_10_8⟩, row_10_9⟩
  -- The upper bound leaves no other possible order.
  omega

/-- The entry following the active rows has zero weight and zero rate for every covered order. -/
private theorem terminal (hn : n ≤ 10) : ∀ x, p n n x + q n n x = 0 := by
  -- Each table returns zero beyond the active rows, including the empty table.
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact fun _ => zero_add (0 : ℝ)

end Certificates

/-- The checked table up to order 10. Entries above this order carry no claim. -/
def checked (hn : n ≤ 10) : Table n where
  P := p n
  Q := q n
  rows := verified hn
  last := terminal hn

end Weights

/-- Through a_{11}, only the coefficient dynamics and exponential
recurrence are needed. Weight positivity is proved for all real t > 0. -/
theorem Dynamics.bieberbach_small {n : ℕ} (D : Dynamics n) (hn : n ≤ 10)
    {β : ℕ → ℂ} (h : ExpRec (fun i => D.γ i 0) β) : ‖coeff β n‖ ≤ (n : ℝ)+1 :=
  (Weights.checked hn).bieberbach D h

end CrossMath.Bieberbach
