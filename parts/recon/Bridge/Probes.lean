import GKRelatives.Maslov
import CrossMath.Maslov

/-! The positive temperature probe is a sum of the actual Maslov operators
from the two libraries. The same row family must be used in all four readings. -/

/-!
References. Background on Maslov dequantization, under which the soft maximum
h log sum exp (x / h) tends to the maximum as positive h tends to 0, for a
nonempty finite family: G. L. Litvinov,
"The Maslov dequantization, idempotent and tropical mathematics: A brief
introduction", arXiv:math/0507014 (abstract page, checked 2026-12-16).
-/
noncomputable section
namespace Bridge.Probes
open Finset Real

variable {I J : Type*}

/-- The old cross-library target, at all temperatures by definition. -/
theorem same_soft_max (s : Finset I) (p : I → ℝ) (h : ℝ) :
    GK.Maslov.smoothMax h s p = CrossMath.Maslov.finiteSoft s p h := rfl

theorem generated (x y : ℝ) {h : ℝ} (hh : 0 < h) :
    log (GK.add (GK.power h hh.ne') (exp x) (exp y)) = GK.Maslov.plus h x y :=
  CrossMath.Maslov.power_add_log hh x y

variable [DecidableEq I]

def stimulus (i j : I) (a b : ℝ) (k : I) : ℝ :=
  log (1 + (if k = i then a else 0) + (if k = j then b else 0))

def readRow (s : Finset I) (i j : I) (a b : ℝ) : ℝ :=
  GK.Maslov.smoothMax 1 s (stimulus i j a b)

theorem readRow_eq (s : Finset I) (i j : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    readRow s i j a b =
    log (s.card + (if i ∈ s then a else 0) + (if j ∈ s then b else 0)) := by
  simp only [readRow, GK.Maslov.smoothMax, div_one, one_mul, stimulus]
  have pos (k : I) : 0 < 1 + (if k = i then a else 0) + (if k = j then b else 0) := by
    split_ifs <;> linarith
  simp only [exp_log (pos _),sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq']

def gap (d a b : ℝ) : ℝ :=
  log (d+a) + log (d+b) - log (d+a+b) - log d

theorem gap_eq {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap d a b = log ((d+a)*(d+b)/((d+a+b)*d)) := by
  rw [gap, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

theorem gap_pos {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    0 < gap d a b := by
  rw [gap_eq hd ha.le hb.le]
  apply log_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos ha hb]

/-- For positive `d` and real `q > 1`, strengths `d*q` and `d*(q^2-1)` give gap `log q`. -/
theorem program {d q : ℝ} (hd : 0 < d) (hq : 1 < q) :
    gap d (d*q) (d*(q^2-1)) = log q := by
  have h : 0 < q^2-1 := by nlinarith
  rw [gap_eq hd (by positivity) (by positivity)]
  congr 1
  rw [div_eq_iff (by positivity)]
  ring

variable [Fintype J]

def read (S : J → Finset I) (i j : I) (a b : ℝ) : ℝ :=
  ∑ r, readRow (S r) i j a b

def interaction (S : J → Finset I) (i j : I) (a b : ℝ) : ℝ :=
  read S i j a 0 + read S i j 0 b - read S i j a b - read S i j 0 0

def shared (S : J → Finset I) (i j : I) : ℕ :=
  (univ.filter fun r => i ∈ S r ∧ j ∈ S r).card

theorem weighted_interaction (S : J → Finset I) (i j : I) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    interaction S i j a b =
      ∑ r, if i ∈ S r ∧ j ∈ S r then gap (S r).card a b else 0 := by
  simp only [interaction, read, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [readRow_eq _ _ _ ha le_rfl, readRow_eq _ _ _ le_rfl hb, readRow_eq _ _ _ ha hb,
    readRow_eq _ _ _ le_rfl le_rfl]
  by_cases u : i ∈ S r <;> by_cases v : j ∈ S r <;> simp [u,v,gap]

theorem interaction_eq (S : J → Finset I) {d : ℕ} (reg : ∀ r, (S r).card = d)
    (i j : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    interaction S i j a b = (shared S i j : ℝ) * gap d a b := by
  rw [weighted_interaction S i j ha hb]
  simp only [reg,← sum_filter,sum_const,nsmul_eq_mul,shared]

theorem programmed (S : J → Finset I) {d : ℕ} (hd : 0 < d) (reg : ∀ r, (S r).card = d)
    (i j : I) {q : ℝ} (hq : 1 < q) :
    interaction S i j (d*q) (d*(q^2-1)) = (shared S i j : ℝ)*log q := by
  have h : 0 < q^2-1 := by nlinarith
  rw [interaction_eq S reg i j (by positivity) (by positivity),program (by positivity) hq]

end Bridge.Probes
