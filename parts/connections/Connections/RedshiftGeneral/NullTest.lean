import Connections.RedshiftGeneral.ExpZeros

/-!
# The five-redshift null test for any grid (I26, general case)

Sources (data, read for the statements only).

* The project's private cosmology notes (not published): `H(z)^2` is a positive sum of
  `exp(p t)` with `t = log(1+z)` and `p = 3(1+w)`. Define W(p) = sum_i b_i exp(p t_i), choose
  b_5 = 1 and impose W(0) = W'(0) = W(3) = W'(3) = 0. The notes claim that the statistic
  sum_i b_i H(z_i)^2 is nonnegative for every mixture in this class, that the two double roots
  account for all zeros, and that pure pressureless matter plus a cosmological constant gives
  zero.
* The project's private ideas notes (not published), five-observation cosmology test: the sign
  argument is the zero count for exponential sums (two double zeros use all four zeros of a
  five-term sum).

`Connections.Track1A.RedshiftWitness` proves all of this for one fixed geometric grid
(`1 + z_i = (6/5)^i`). Here the grid is arbitrary: `t : Fin 5 -> Real` is any strictly
increasing list of log-redshifts `t_i = log(1 + z_i)` (0-based indices, so the source's `b_5` is
`b 4`). `W(p)` is `expSum b t p = sum_i b i * exp (p * t i)` and `W'(p)` is
`expSum (fun i => b i * t i) t p` (`hasDerivAt_expSum`).

Proved:
* `weightMatrix_det_ne_zero`: the 4 x 4 linear system for `b 0 .. b 3` (given `b 4`) has nonzero
  determinant; `weights_existsUnique`: exactly one `b` with `b 4 = 1` satisfies the four null
  conditions. Only injectivity of `t` is used here.
* `null_matter_lambda`: for those weights, `H^2 = Om exp(3 t) + OL exp(0 t)` gives statistic `0`
  for all real amplitudes.
* `null_pos`, `null_nonneg`, `null_eq_zero_iff`: if `b 4 > 0` (in particular `b 4 = 1`), then
  `W(p) > 0` for every `p` other than `0` and `3`, so `W >= 0` and its zero set is exactly
  `{0, 3}`.
* `null_statistic_nonneg`: every finite mixture `H^2 = sum_k c_k exp(p_k t)` with all `c_k >= 0`
  and arbitrary real `p_k` (so phantom components `p_k < 0` are included) gives a nonnegative
  statistic `sum_i b_i H^2(t_i)`.

Not proved: the source's remark that evolving dark energy can make the statistic negative, any
statement about noise, radiation, curvature or the printed decimal weights. The zero count is
used through `coeff_zero_of_zeros` (distinct zeros) plus `dropped_zero_of_double` (a double zero
of `W` is a zero of the next Rolle sum); no general multiplicity-counting theorem is stated.
-/

open Finset

noncomputable section

namespace Connections.RedshiftGeneral

/-- The four null conditions `W(0) = W'(0) = W(3) = W'(3) = 0`. -/
def NullConds {n : Nat} (t b : Fin n -> Real) : Prop :=
  expSum b t 0 = 0 /\ expSum (fun i => b i * t i) t 0 = 0 /\
    expSum b t 3 = 0 /\ expSum (fun i => b i * t i) t 3 = 0

/-- Coefficient of `b_i` in the four null conditions, at log-redshift `x`. -/
def row (x : Real) : Fin 4 -> Real := ![1, x, Real.exp (3 * x), x * Real.exp (3 * x)]

/-- The null conditions as four linear equations in `b`. -/
def NullSystem {n : Nat} (t b : Fin n -> Real) : Prop :=
  forall k : Fin 4, Finset.sum univ (fun i => b i * row (t i) k) = 0

theorem nullConds_iff {n : Nat} (t b : Fin n -> Real) : NullConds t b <-> NullSystem t b := by
  constructor
  . intro h k
    fin_cases k
    . simpa [row, expSum] using h.1
    . simpa [row, expSum] using h.2.1
    . simpa [row, expSum] using h.2.2.1
    . simpa [row, expSum, mul_assoc] using h.2.2.2
  . intro h
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . simpa [row, expSum] using h 0
    . simpa [row, expSum] using h 1
    . simpa [row, expSum] using h 2
    . simpa [row, expSum, mul_assoc] using h 3

theorem inj3 {a b c : Real} (h1 : Not (a = b)) (h2 : Not (a = c)) (h3 : Not (b = c)) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem inj4 {a b c d : Real} (h1 : Not (a = b)) (h2 : Not (a = c)) (h3 : Not (a = d))
    (h4 : Not (b = c)) (h5 : Not (b = d)) (h6 : Not (c = d)) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Four exponentials with distinct exponents cannot have two double zeros at `0` and `3`. -/
theorem four_terms_null (s v : Fin 4 -> Real) (hs : Function.Injective s) (h : NullConds s v) :
    v = 0 := by
  have h0 := h.1
  have h1 := h.2.1
  have h3 := h.2.2.1
  have h4 := h.2.2.2
  choose r hr0 hr3 hr using rolle_shift v s (by norm_num : (0 : Real) < 3) h0 h3
  have hd : dropC v s = 0 := by
    refine coeff_zero_of_zeros (dropC v s) (dropL s) ![0, r, 3] (dropL_injective hs)
      (inj3 (by intro e; linarith) (by norm_num) (by intro e; linarith)) fun j => ?_
    fin_cases j
    . exact dropped_zero_of_double v s h0 h1
    . exact hr
    . exact dropped_zero_of_double v s h3 h4
  exact coeff_zero_of_dropC hs hd h0

/-- The weight matrix: column `i` holds the coefficients of `b i` (`i < 4`). -/
def weightMatrix (t : Fin 5 -> Real) : Matrix (Fin 4) (Fin 4) Real :=
  Matrix.of fun k i => row (t i.castSucc) k

theorem weightMatrix_mulVec (t : Fin 5 -> Real) (v : Fin 4 -> Real) (k : Fin 4) :
    Matrix.mulVec (weightMatrix t) v k = Finset.sum univ (fun i => v i * row (t i.castSucc) k) := by
  simp [weightMatrix, Matrix.mulVec, dotProduct, mul_comm]

/-- The weight system is invertible for any five distinct log-redshifts. -/
theorem weightMatrix_det_ne_zero (t : Fin 5 -> Real) (ht : Function.Injective t) :
    Not ((weightMatrix t).det = 0) := by
  intro hdet
  choose v hv hMv using Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv
  refine four_terms_null (fun i => t i.castSucc) v (ht.comp (Fin.castSucc_injective _)) ?_
  rw [nullConds_iff]
  intro k
  have hk := congrFun hMv k
  rw [weightMatrix_mulVec] at hk
  simpa using hk

/-- The null-test weights exist and are unique: exactly one `b` with `b 4 = 1` (the source's
`b_5 = 1`) satisfies `W(0) = W'(0) = W(3) = W'(3) = 0`. -/
theorem weights_existsUnique (t : Fin 5 -> Real) (ht : Function.Injective t) :
    ExistsUnique fun b : Fin 5 -> Real => b 4 = 1 /\ NullConds t b := by
  have hdet := weightMatrix_det_ne_zero t ht
  let rhs : Fin 4 -> Real := fun k => -row (t (Fin.last 4)) k
  let v := Matrix.mulVec (Inv.inv (weightMatrix t)) rhs
  have hv : Matrix.mulVec (weightMatrix t) v = rhs := by
    simp only [v, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  have hsplit : forall (d : Fin 5 -> Real) (k : Fin 4),
      Finset.sum univ (fun i => d i * row (t i) k)
        = Matrix.mulVec (weightMatrix t) (fun i => d i.castSucc) k
          + d (Fin.last 4) * row (t (Fin.last 4)) k := by
    intro d k
    rw [Fin.sum_univ_castSucc, weightMatrix_mulVec]
  refine ExistsUnique.intro (@Fin.snoc 4 (fun _ => Real) v 1) ?_ ?_
  . refine And.intro (@Fin.snoc_last 4 (fun _ => Real) 1 v) ?_
    rw [nullConds_iff]
    intro k
    rw [hsplit]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, hv, rhs, neg_add_cancel]
  . intro b' hb'
    have hb4 : b' (Fin.last 4) = 1 := hb'.1
    have hsys := (nullConds_iff t b').1 hb'.2
    have hker : (fun i => b' i.castSucc - v i) = 0 := by
      refine four_terms_null (fun i => t i.castSucc) _ (ht.comp (Fin.castSucc_injective _)) ?_
      rw [nullConds_iff]
      intro k
      have e1 := hsys k
      rw [hsplit, hb4, one_mul] at e1
      have e2 := congrFun hv k
      rw [weightMatrix_mulVec] at e1 e2
      simp only [sub_mul, sum_sub_distrib]
      simp only [rhs] at e2
      beta_reduce at e1 e2
      linarith
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    . rw [hb4, Fin.snoc_last]
    . rw [Fin.snoc_castSucc]
      exact sub_eq_zero.1 (congrFun hker j)

/-- Matter plus a cosmological constant (`p = 3` and `p = 0`) gives statistic zero, for any real
amplitudes. -/
theorem null_matter_lambda {n : Nat} (t b : Fin n -> Real) (hW : NullConds t b) (Om OL : Real) :
    Finset.sum univ (fun i => b i * (Om * Real.exp (3 * t i) + OL * Real.exp (0 * t i))) = 0 := by
  have e : Finset.sum univ (fun i => b i * (Om * Real.exp (3 * t i) + OL * Real.exp (0 * t i)))
      = Om * expSum b t 3 + OL * expSum b t 0 := by
    simp only [expSum, mul_sum, <- sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [e, hW.1, hW.2.2.1]
  ring

/-- Main sign theorem: with `t` strictly increasing, `b 4 > 0` and the four null conditions,
`W(p) > 0` for every `p` other than `0` and `3`. -/
theorem null_pos (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4) (hW : NullConds t b)
    (p : Real) (hp0 : Not (p = 0)) (hp3 : Not (p = 3)) : 0 < expSum b t p := by
  have hW0 := hW.1
  have hW1 := hW.2.1
  have hW3 := hW.2.2.1
  have hW4 := hW.2.2.2
  have tinj := ht.injective
  have muinj : Function.Injective (dropL t) := dropL_injective tinj
  have muinj2 : Function.Injective (dropL (dropL t)) := dropL_injective muinj
  have hWc : Continuous (expSum b t) := continuous_expSum b t
  have hGc : Continuous (expSum (dropC b t) (dropL t)) := continuous_expSum _ _
  -- the shifted sum `h` has the sign of `W`
  have hs : forall x, expSum b (shiftL t) x = expSum b t x * Real.exp (x * -t 0) :=
    fun x => expSum_shift b t x
  have G0 : expSum (dropC b t) (dropL t) 0 = 0 := dropped_zero_of_double b t hW0 hW1
  have G3 : expSum (dropC b t) (dropL t) 3 = 0 := dropped_zero_of_double b t hW3 hW4
  have beta3 : Not (dropC b t 3 = 0) := by
    show Not (b 4 * (t 4 - t 0) = 0)
    refine mul_ne_zero (ne_of_gt hb) (sub_ne_zero.2 fun e => ?_)
    exact absurd (tinj e) (by decide)
  have kappa2 : Not (dropC (dropC b t) (dropL t) 2 = 0) := by
    show Not (dropC b t 3 * (t 4 - t 0 - (t 1 - t 0)) = 0)
    refine mul_ne_zero beta3 fun e => ?_
    have e' : t 4 = t 1 := by linarith
    exact absurd (tinj e') (by decide)
  -- `G = W'` up to the shift has at most three zeros
  have no4 : forall z : Fin 4 -> Real, Function.Injective z ->
      (forall j, expSum (dropC b t) (dropL t) (z j) = 0) -> False :=
    fun z hz hzero => beta3 (congrFun (coeff_zero_of_zeros _ _ z muinj hz hzero) 3)
  have no3 : forall z : Fin 3 -> Real, Function.Injective z ->
      (forall j, expSum (dropC (dropC b t) (dropL t)) (dropL (dropL t)) (z j) = 0) -> False :=
    fun z hz hzero => kappa2 (congrFun (coeff_zero_of_zeros _ _ z muinj2 hz hzero) 2)
  choose r hr0 hr3 hGr using rolle_shift b t (by norm_num : (0 : Real) < 3) hW0 hW3
  have Gz : forall z, expSum (dropC b t) (dropL t) z = 0 -> z = 0 \/ z = r \/ z = 3 := by
    intro z hz
    by_contra hne
    push_neg at hne
    refine no4 ![0, r, 3, z] (inj4 (by intro e; linarith) (by norm_num) (fun e => hne.1 e.symm)
      (by intro e; linarith) (fun e => hne.2.1 e.symm) (fun e => hne.2.2 e.symm)) fun j => ?_
    fin_cases j
    . exact G0
    . exact hGr
    . exact G3
    . exact hz
  -- zero set of `W` is `{0, 3}`
  have Wz : forall x, expSum b t x = 0 -> x = 0 \/ x = 3 := by
    intro x hx
    by_contra hne
    push_neg at hne
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    . choose z hz1 hz2 hz using rolle_shift b t hlt hx hW0
      rcases Gz z hz with e | e | e <;> linarith
    . exact hne.1 heq
    . rcases lt_or_gt_of_ne hne.2 with h3 | h3
      . choose z1 hz1 hz1' hz1z using rolle_shift b t hgt hW0 hx
        choose z2 hz2 hz2' hz2z using rolle_shift b t h3 hx hW3
        rcases Gz z1 hz1z with e | e | e <;> rcases Gz z2 hz2z with e' | e' | e' <;> linarith
      . choose z hz1 hz2 hz using rolle_shift b t h3 hW3 hx
        rcases Gz z hz with e | e | e <;> linarith
  -- a function with no zero between `a` and `x` keeps its sign
  have keep : forall f : Real -> Real, Continuous f -> forall a x, 0 < f a ->
      (forall y, (a <= y /\ y <= x) \/ (x <= y /\ y <= a) -> Not (f y = 0)) -> 0 < f x := by
    intro f hf a x ha hno
    by_contra hx
    have hm := intermediate_value_uIcc (a := a) (b := x) hf.continuousOn
      (Set.mem_uIcc.2 (Or.inr (And.intro (not_lt.1 hx) ha.le)))
    rw [Set.mem_image] at hm
    choose y hy hfy using hm
    exact hno y (Set.mem_uIcc.1 hy) hfy
  -- touching: `G >= 0` near `0` or `3` would make that point a double zero of `G`
  have touch : forall q, (q = 0 \/ q = 3) ->
      IsLocalMin (expSum (dropC b t) (dropL t)) q -> False := by
    intro q hq hmin
    have hd := hmin.hasDerivAt_eq_zero (hasDerivAt_expSum (dropC b t) (dropL t) q)
    have hGq : expSum (dropC b t) (dropL t) q = 0 := by
      rcases hq with e | e <;> rw [e]
      . exact G0
      . exact G3
    have hKq := dropped_zero_of_double (dropC b t) (dropL t) hGq hd
    choose z1 hz1 hz1' hK1 using rolle_shift (dropC b t) (dropL t) hr0 G0 hGr
    choose z2 hz2 hz2' hK2 using rolle_shift (dropC b t) (dropL t) hr3 hGr G3
    refine no3 ![z1, z2, q] (inj3 (by intro e; linarith) ?_ ?_) fun j => ?_
    . rcases hq with e | e <;> intro e' <;> linarith
    . rcases hq with e | e <;> intro e' <;> linarith
    . fin_cases j
      . exact hK1
      . exact hK2
      . exact hKq
  have Gc := hGc
  -- (3, infinity)
  choose R hR hWR using exists_pos_large b t ht hb 3
  have pos3 : forall x, 3 < x -> 0 < expSum b t x := by
    intro x hx
    refine keep (expSum b t) hWc R x hWR fun y hy hy0 => ?_
    rcases Wz y hy0 with e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2]
  -- (0, 3)
  have pos03 : forall x, 0 < x -> x < 3 -> 0 < expSum b t x := by
    by_contra hcon
    push_neg at hcon
    choose q hq0 hq3 hWq using hcon
    have hWq' : expSum b t q < 0 := lt_of_le_of_ne hWq fun e => by
      rcases Wz q e with e' | e' <;> linarith
    have neg03 : forall x, 0 < x -> x < 3 -> expSum b t x < 0 := by
      intro x hx0 hx3
      have hk : 0 < -expSum b t x := keep (fun y => -expSum b t y) hWc.neg q x
        (show 0 < -expSum b t q by linarith) fun y hy hy0 => by
        have hy0' : expSum b t y = 0 := neg_eq_zero.1 hy0
        rcases Wz y hy0' with e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2]
      linarith
    choose a1 ha1 ha1' hGa1 using mvt_shift b t hr3
    choose a2 ha2 ha2' hGa2 using mvt_shift b t (by norm_num : (3 : Real) < 4)
    have hGa1p : 0 < expSum (dropC b t) (dropL t) a1 := by
      rw [hGa1, hs, hs, hW3, zero_mul]
      refine div_pos ?_ (by linarith)
      have := mul_neg_of_neg_of_pos (neg03 r hr0 hr3) (Real.exp_pos (r * -t 0))
      linarith
    have hGa2p : 0 < expSum (dropC b t) (dropL t) a2 := by
      rw [hGa2, hs, hs, hW3, zero_mul]
      refine div_pos ?_ (by norm_num)
      have := mul_pos (pos3 4 (by norm_num)) (Real.exp_pos (4 * -t 0))
      linarith
    apply touch 3 (Or.inr rfl)
    refine Filter.eventually_of_mem (Ioo_mem_nhds hr3 (by norm_num : (3 : Real) < 4)) ?_
    intro x hx
    rw [G3]
    rcases lt_trichotomy x 3 with hlt | heq | hgt
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a1 x hGa1p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.1]
    . simp [heq, G3]
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a2 x hGa2p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.1]
  -- (-infinity, 0)
  have pos0 : forall x, x < 0 -> 0 < expSum b t x := by
    by_contra hcon
    push_neg at hcon
    choose q hq0 hWq using hcon
    have hWq' : expSum b t q < 0 := lt_of_le_of_ne hWq fun e => by
      rcases Wz q e with e' | e' <;> linarith
    have neg0 : forall x, x < 0 -> expSum b t x < 0 := by
      intro x hx0
      have hk : 0 < -expSum b t x := keep (fun y => -expSum b t y) hWc.neg q x
        (show 0 < -expSum b t q by linarith) fun y hy hy0 => by
        have hy0' : expSum b t y = 0 := neg_eq_zero.1 hy0
        rcases Wz y hy0' with e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2]
      linarith
    choose a1 ha1 ha1' hGa1 using mvt_shift b t (by norm_num : (-1 : Real) < 0)
    choose a2 ha2 ha2' hGa2 using mvt_shift b t hr0
    have hGa1p : 0 < expSum (dropC b t) (dropL t) a1 := by
      rw [hGa1, hs, hs, hW0, zero_mul]
      refine div_pos ?_ (by norm_num)
      have := mul_neg_of_neg_of_pos (neg0 (-1) (by norm_num)) (Real.exp_pos (-1 * -t 0))
      linarith
    have hGa2p : 0 < expSum (dropC b t) (dropL t) a2 := by
      rw [hGa2, hs, hs, hW0, zero_mul]
      refine div_pos ?_ (by linarith)
      have := mul_pos (pos03 r hr0 hr3) (Real.exp_pos (r * -t 0))
      linarith
    apply touch 0 (Or.inl rfl)
    refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : Real) < 0) hr0) ?_
    intro x hx
    rw [G0]
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a1 x hGa1p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.2]
    . simp [heq, G0]
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a2 x hGa2p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.2]
  rcases lt_trichotomy p 0 with hlt | heq | hgt
  . exact pos0 p hlt
  . exact absurd heq hp0
  . rcases lt_trichotomy p 3 with h3 | h3 | h3
    . exact pos03 p hgt h3
    . exact absurd h3 hp3
    . exact pos3 p h3

/-- `W >= 0` everywhere. -/
theorem null_nonneg (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4) (hW : NullConds t b)
    (p : Real) : 0 <= expSum b t p := by
  by_cases h0 : p = 0
  . rw [h0, hW.1]
  . by_cases h3 : p = 3
    . rw [h3, hW.2.2.1]
    . exact le_of_lt (null_pos t b ht hb hW p h0 h3)

/-- The zero set is exactly `{0, 3}`, and the null conditions make the first derivative vanish at
both (the source claims the two double roots account for all zeros). -/
theorem null_eq_zero_iff (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4)
    (hW : NullConds t b) (p : Real) : expSum b t p = 0 <-> p = 0 \/ p = 3 := by
  constructor
  . intro h
    by_contra hne
    push_neg at hne
    exact absurd h (ne_of_gt (null_pos t b ht hb hW p hne.1 hne.2))
  . intro h
    rcases h with e | e <;> rw [e]
    . exact hW.1
    . exact hW.2.2.1

/-- The statistic sum_i b_i H(z_i)^2 is nonnegative for every mixture in this class: for any finite family of
components `H^2(t) = sum_k c_k exp(p_k t)` with every `c_k >= 0` and any real `p_k`. -/
theorem null_statistic_nonneg (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4)
    (hW : NullConds t b) {iota : Type*} [Fintype iota] (c p : iota -> Real)
    (hc : forall k, 0 <= c k) :
    0 <= Finset.sum univ (fun i : Fin 5 =>
      b i * Finset.sum univ (fun k => c k * Real.exp (p k * t i))) := by
  have e : Finset.sum univ (fun i : Fin 5 =>
        b i * Finset.sum univ (fun k => c k * Real.exp (p k * t i)))
      = Finset.sum univ (fun k => c k * expSum b t (p k)) := by
    simp only [expSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  rw [e]
  exact sum_nonneg fun k _ => mul_nonneg (hc k) (null_nonneg t b ht hb hW (p k))

/-- The normalised weights of `weights_existsUnique` (`b 4 = 1`) satisfy all of the above. -/
theorem null_test (t : Fin 5 -> Real) (ht : StrictMono t) :
    exists b : Fin 5 -> Real, b 4 = 1 /\ NullConds t b /\
      (forall b' : Fin 5 -> Real, b' 4 = 1 /\ NullConds t b' -> b' = b) /\
      (forall Om OL : Real, Finset.sum univ
        (fun i => b i * (Om * Real.exp (3 * t i) + OL * Real.exp (0 * t i))) = 0) /\
      (forall p : Real, 0 <= expSum b t p) /\
      (forall p : Real, expSum b t p = 0 <-> p = 0 \/ p = 3) := by
  have hu := weights_existsUnique t ht.injective
  let b := hu.exists.choose
  have hb : b 4 = 1 /\ NullConds t b := hu.exists.choose_spec
  have huniq : forall b' : Fin 5 -> Real, b' 4 = 1 /\ NullConds t b' -> b' = b :=
    fun b' hb' => hu.unique hb' hb
  have hb4 : 0 < b 4 := by rw [hb.1]; norm_num
  exact Exists.intro b (And.intro hb.1 (And.intro hb.2 (And.intro huniq
    (And.intro (null_matter_lambda t b hb.2)
      (And.intro (null_nonneg t b ht hb4 hb.2) (null_eq_zero_iff t b ht hb4 hb.2))))))

end Connections.RedshiftGeneral

end
