import Mathlib

/-!
# Zero count for real exponential sums (Rolle induction)

An exponential sum `E(x) = sum_{i < n} c_i exp(x lam_i)` with pairwise distinct real exponents
`lam_i` that vanishes at `n` distinct real points has every coefficient zero
(`coeff_zero_of_zeros`). This is the lemma that a nonzero sum of `n` exponentials with distinct exponents has at most `n - 1`
distinct real zeros, proved by the classical Rolle induction: divide by `exp(x lam_0)`, differentiate,
and get an `(n - 1)`-term sum with a zero strictly between each pair of consecutive zeros.

Multiplicity enters the applications only through `dropped_zero_of_double`: a zero of `E` at which
`E'` also vanishes is a zero of the differentiated `(n - 1)`-term sum. No general
multiplicity-counting statement is formalized here.
-/

open Finset

noncomputable section

namespace Connections.RedshiftGeneral

/-- The exponential sum `E c lam x = sum_i c i * exp (x * lam i)`. -/
def expSum {n : Nat} (c lam : Fin n -> Real) (x : Real) : Real :=
  Finset.sum univ (fun i => c i * Real.exp (x * lam i))

theorem hasDerivAt_expSum {n : Nat} (c lam : Fin n -> Real) (x : Real) :
    HasDerivAt (expSum c lam) (expSum (fun i => c i * lam i) lam x) x := by
  have h : forall i : Fin n, HasDerivAt (fun y => c i * Real.exp (y * lam i))
      (c i * (Real.exp (x * lam i) * (1 * lam i))) x :=
    fun i => (((hasDerivAt_id x).mul_const (lam i)).exp).const_mul (c i)
  have h2 := HasDerivAt.sum (u := univ) (fun i _ => h i)
  convert h2 using 1
  . funext y
    simp [expSum]
  . simp only [expSum, one_mul]
    refine sum_congr rfl fun i _ => by ring

theorem continuous_expSum {n : Nat} (c lam : Fin n -> Real) : Continuous (expSum c lam) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_expSum c lam x).continuousAt

/-- Shifting every exponent by `a` multiplies the sum by `exp (-(x a))`. -/
theorem expSum_shift_by {n : Nat} (c lam : Fin n -> Real) (a x : Real) :
    expSum c (fun i => lam i - a) x = expSum c lam x * Real.exp (x * -a) := by
  simp only [expSum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, <- Real.exp_add, show x * (lam i - a) = x * lam i + x * -a by ring]

/-- Exponents shifted so that the first one is `0`. -/
def shiftL {n : Nat} (lam : Fin (n + 1) -> Real) : Fin (n + 1) -> Real := fun i => lam i - lam 0

/-- Coefficients of the derivative of the shifted sum, with the (zero) first term dropped. -/
def dropC {n : Nat} (c lam : Fin (n + 1) -> Real) : Fin n -> Real :=
  fun i => c i.succ * (lam i.succ - lam 0)

/-- Exponents of the derivative of the shifted sum, first term dropped. -/
def dropL {n : Nat} (lam : Fin (n + 1) -> Real) : Fin n -> Real := fun i => lam i.succ - lam 0

theorem expSum_shift {n : Nat} (c lam : Fin (n + 1) -> Real) (x : Real) :
    expSum c (shiftL lam) x = expSum c lam x * Real.exp (x * -lam 0) :=
  expSum_shift_by c lam (lam 0) x

/-- The derivative of the shifted sum is the dropped `n`-term sum. -/
theorem hasDerivAt_shift {n : Nat} (c lam : Fin (n + 1) -> Real) (x : Real) :
    HasDerivAt (expSum c (shiftL lam)) (expSum (dropC c lam) (dropL lam) x) x := by
  have h := hasDerivAt_expSum c (shiftL lam) x
  convert h using 1
  simp only [expSum, Fin.sum_univ_succ, shiftL, sub_self, mul_zero, zero_mul, zero_add, dropC,
    dropL]

theorem dropL_injective {n : Nat} {lam : Fin (n + 1) -> Real} (hlam : Function.Injective lam) :
    Function.Injective (dropL lam) := fun i k hik => by
  simp only [dropL, sub_left_inj] at hik
  exact Fin.succ_injective _ (hlam hik)

/-- A zero of `E` where `E'` also vanishes is a zero of the dropped sum. -/
theorem dropped_zero_of_double {n : Nat} (c lam : Fin (n + 1) -> Real) {a : Real}
    (h0 : expSum c lam a = 0) (h1 : expSum (fun i => c i * lam i) lam a = 0) :
    expSum (dropC c lam) (dropL lam) a = 0 := by
  have hp := (hasDerivAt_expSum c lam a).mul
    (((hasDerivAt_id a).mul_const (-lam 0)).exp)
  have he : (expSum c lam * fun y => Real.exp (id y * -lam 0)) = expSum c (shiftL lam) := by
    funext y
    rw [expSum_shift]
    rfl
  rw [he] at hp
  have hu := (hasDerivAt_shift c lam a).unique hp
  rw [hu, h0, h1]
  ring

/-- Rolle: two zeros of `E` give a zero of the dropped sum strictly between them. -/
theorem rolle_shift {n : Nat} (c lam : Fin (n + 1) -> Real) {a e : Real} (hae : a < e)
    (ha : expSum c lam a = 0) (he : expSum c lam e = 0) :
    exists z, a < z /\ z < e /\ expSum (dropC c lam) (dropL lam) z = 0 := by
  have hr := exists_hasDerivAt_eq_zero (f := expSum c (shiftL lam))
    (f' := expSum (dropC c lam) (dropL lam)) hae (continuous_expSum _ _).continuousOn
    (by rw [expSum_shift, expSum_shift, ha, he, zero_mul, zero_mul]) (fun x _ => hasDerivAt_shift c lam x)
  choose z hz hz0 using hr
  exact Exists.intro z (And.intro hz.1 (And.intro hz.2 hz0))

/-- Mean value theorem for the shifted sum. -/
theorem mvt_shift {n : Nat} (c lam : Fin (n + 1) -> Real) {a e : Real} (hae : a < e) :
    exists z, a < z /\ z < e /\ expSum (dropC c lam) (dropL lam) z
      = (expSum c (shiftL lam) e - expSum c (shiftL lam) a) / (e - a) := by
  have hr := exists_hasDerivAt_eq_slope (expSum c (shiftL lam))
    (expSum (dropC c lam) (dropL lam)) hae (continuous_expSum _ _).continuousOn
    (fun x _ => hasDerivAt_shift c lam x)
  choose z hz hz0 using hr
  exact Exists.intro z (And.intro hz.1 (And.intro hz.2 hz0))

/-- If the dropped coefficients vanish and `E` has one zero, every coefficient vanishes. -/
theorem coeff_zero_of_dropC {n : Nat} {c lam : Fin (n + 1) -> Real}
    (hlam : Function.Injective lam) (hd : dropC c lam = 0) {a : Real} (ha : expSum c lam a = 0) :
    c = 0 := by
  have hs : forall i : Fin n, c i.succ = 0 := fun i => by
    have h := congrFun hd i
    simp only [dropC, Pi.zero_apply, mul_eq_zero, sub_eq_zero] at h
    rcases h with h | h
    . exact h
    . exact absurd (hlam h) (Fin.succ_ne_zero i)
  simp only [expSum, Fin.sum_univ_succ, hs, zero_mul, sum_const_zero, add_zero,
    mul_eq_zero] at ha
  funext i
  refine Fin.cases ?_ (fun i => hs i) i
  exact ha.resolve_right (Real.exp_ne_zero _)

/-- Zero count, ordered form: `n` strictly increasing zeros of an `n`-term exponential sum with
distinct exponents force every coefficient to vanish. -/
theorem coeff_zero_of_strictMono_zeros : forall (n : Nat) (c lam z : Fin n -> Real),
    Function.Injective lam -> StrictMono z -> (forall j, expSum c lam (z j) = 0) -> c = 0 := by
  intro n
  induction n with
  | zero =>
    intro c lam z _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro c lam z hlam hz hzero
    have hw : forall j : Fin n, exists w, z j.castSucc < w /\ w < z j.succ /\
        expSum (dropC c lam) (dropL lam) w = 0 := fun j =>
      rolle_shift c lam (hz (Fin.castSucc_lt_succ (i := j))) (hzero _) (hzero _)
    choose w hw1 hw2 hw0 using hw
    have hwm : StrictMono w := fun i k hik =>
      lt_of_lt_of_le (hw2 i) (le_of_lt (lt_of_le_of_lt
        (hz.monotone (Fin.succ_le_castSucc_iff.2 hik)) (hw1 k)))
    have hd := ih (dropC c lam) (dropL lam) w (dropL_injective hlam) hwm hw0
    exact coeff_zero_of_dropC hlam hd (hzero 0)

/-- Zero count: an `n`-term exponential sum with distinct exponents and `n` distinct real zeros
is the zero sum (every coefficient vanishes). -/
theorem coeff_zero_of_zeros {n : Nat} (c lam z : Fin n -> Real) (hlam : Function.Injective lam)
    (hz : Function.Injective z) (hzero : forall j, expSum c lam (z j) = 0) : c = 0 := by
  classical
  have hcard : (univ.image z).card = n := by rw [card_image_of_injective _ hz, card_fin]
  refine coeff_zero_of_strictMono_zeros n c lam (fun j => (univ.image z).orderEmbOfFin hcard j)
    hlam ((univ.image z).orderEmbOfFin hcard).strictMono fun j => ?_
  have hm := (univ.image z).orderEmbOfFin_mem hcard j
  rw [mem_image] at hm
  choose i _ hi using hm
  show expSum c lam ((univ.image z).orderEmbOfFin hcard j) = 0
  rw [<- hi]
  exact hzero i

/-- For a strictly increasing exponent list with positive last coefficient, the sum is positive
at arbitrarily large `x`. -/
theorem exists_pos_large {n : Nat} (c lam : Fin (n + 1) -> Real) (hlam : StrictMono lam)
    (hc : 0 < c (Fin.last n)) (M : Real) : exists x, M < x /\ 0 < expSum c lam x := by
  have hT : Filter.Tendsto
      (fun x => Finset.sum univ (fun i : Fin (n + 1) =>
        c i * Real.exp (x * (lam i - lam (Fin.last n)))))
      Filter.atTop
      (nhds (Finset.sum univ (fun i : Fin (n + 1) => if i = Fin.last n then c i else 0))) := by
    apply tendsto_finset_sum
    intro i _
    by_cases hi : i = Fin.last n
    . subst hi
      simp
    . simp only [hi, if_false]
      have hneg : lam i - lam (Fin.last n) < 0 :=
        sub_neg.2 (hlam (Fin.lt_last_iff_ne_last.2 hi))
      have h1 := Real.tendsto_exp_atBot.comp (Filter.tendsto_id.atTop_mul_const_of_neg hneg)
      have h2 := h1.const_mul (c i)
      simpa using h2
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hT
  have hev := (hT.eventually (lt_mem_nhds hc)).and (Filter.eventually_gt_atTop M)
  choose x hx using hev.exists
  have e := expSum_shift_by c lam (lam (Fin.last n)) x
  have hpos : 0 < expSum c lam x * Real.exp (x * -lam (Fin.last n)) := by
    rw [<- e]
    exact hx.1
  exact Exists.intro x (And.intro hx.2 ((mul_pos_iff_of_pos_right (Real.exp_pos _)).1 hpos))

end Connections.RedshiftGeneral

end
