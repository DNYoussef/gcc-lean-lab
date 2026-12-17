import Discovery.SharpRate -- SharpLSI is not needed: only SharpRate's definitions are used

/-!
# Entropy decay at a fixed equilibrium law: generic two-sided bounds (plan 2.8, I47)

Definitions are the ones of `Discovery.Entropy` (SharpEntropy-Results.pdf p. 1: "Use a
probability law p, a positive density u of p-mean one and natural logarithms"):

* H(u) = `entropy univ p u` = sum_i p_i u_i log u_i, for `Normalized univ p u`
  (GK.EntropyMixing, parts/gk/GKResearchLab/EntropyMixing.lean).
* D(u) = `prod a b w u` = sum_e w_e (u(a e) - u(b e)) (log u(a e) - log u(b e))
  (parts/discovery/Discovery/Bounds.lean).
* alpha(p) = `lawRate a b w p` = inf { D(u)/H(u) : u normalized for p, H(u) > 0 }.
  This is the fixed-law version of `Discovery.Entropy.rates` (SharpRate.lean), whose
  infimum over all laws is 8/R (`sharp_infimum`). The source says (p. 1): "For a fixed law
  the same bound holds, but its optimal rate may be higher."

Proved here, for any finite network and any fixed law p:
* `lawRate_ge`: a pointwise bound 8 H <= C D for all normalized u gives 8/C <= alpha(p).
* `lawRate_le`: alpha(p) <= 2 E(h) / Var_p(h) for every h with positive variance (the
  linearization at u = 1, via the repo's `variance_necessary`).
* `lawRates_nonempty`, `variance_pos`: the rate set is nonempty when some h has positive
  variance, e.g. for every full-support law and nonconstant h.

ASCII only.
-/

noncomputable section
namespace Connections.EntropyPath
open Real GK GK.EntropyMixing Discovery.Entropy

/-- a/c <= b from a <= b c, c > 0 (ASCII-named helper). -/
theorem ep_div_le {a b c : Real} (hc : 0 < c) (h : a <= b * c) : a / c <= b := by
  have hc0 : Ne c 0 := ne_of_gt hc
  have e : b = b * c / c := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h (le_of_lt hc)

/-- a <= b/c from a c <= b, c > 0. -/
theorem ep_le_div {a b c : Real} (hc : 0 < c) (h : a * c <= b) : a <= b / c := by
  have hc0 : Ne c 0 := ne_of_gt hc
  have e : a = a * c / c := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h (le_of_lt hc)

/-- a c <= b from a <= b/c, c > 0. -/
theorem ep_mul_le {a b c : Real} (hc : 0 < c) (h : a <= b / c) : a * c <= b := by
  have hc0 : Ne c 0 := ne_of_gt hc
  have m := mul_le_mul_of_nonneg_right h (le_of_lt hc)
  have e : b / c * c = b := by field_simp
  linarith

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The rate set for a FIXED law p: all ratios D(u)/H(u) over densities u normalized
for p with positive entropy. -/
def lawRates (a b : E -> V) (w : E -> Real) (p : V -> Real) : Set Real :=
  Quotients (fun u : V -> Pos => Normalized Finset.univ p u)
    (fun u => entropy Finset.univ p u) (fun u => prod a b w u)

/-- The best entropy-decay rate alpha(p) = inf D/H at the fixed law p, when the quotient set
`lawRates` is nonempty. (If it is empty, as for a point-mass law with no positive-entropy
normalized density, `sInf` is 0 and this is not the best rate.) -/
def lawRate (a b : E -> V) (w : E -> Real) (p : V -> Real) : Real :=
  sInf (lawRates a b w p)

theorem lawRates_bdd {a b : E -> V} {w : E -> Real} {p : V -> Real}
    (hw : forall e, 0 <= w e) : BddBelow (lawRates a b w p) := by
  refine Exists.intro 0 ?_
  intro r hr
  simp only [lawRates, Quotients, Set.mem_setOf_eq] at hr
  exact Exists.elim hr fun u hu => by
    rw [hu.2.2]
    exact div_nonneg (prod_nonneg a b hw u) (le_of_lt hu.2.1)

/-- Lower bound: if 8 H <= C D for every normalized u, then 8/C <= alpha(p)
(provided the rate set is nonempty). -/
theorem lawRate_ge {a b : E -> V} {w : E -> Real} {p : V -> Real} {C : Real} (hC : 0 < C)
    (hne : (lawRates a b w p).Nonempty)
    (H : forall u : V -> Pos, Normalized Finset.univ p u ->
      8 * entropy Finset.univ p u <= C * prod a b w u) :
    8 / C <= lawRate a b w p := by
  apply le_csInf hne
  intro r hr
  simp only [lawRates, Quotients, Set.mem_setOf_eq] at hr
  exact Exists.elim hr fun u hu => by
    rw [hu.2.2]
    apply ep_le_div hu.2.1
    have e : 8 / C * entropy Finset.univ p u = 8 * entropy Finset.univ p u / C := by ring
    rw [e]
    apply ep_div_le hC
    linarith [H u hu.1]

/-- Upper bound: alpha(p) <= 2 E(h) / Var_p(h) for every h of positive variance. -/
theorem lawRate_le {a b : E -> V} {w : E -> Real} {p : V -> Real}
    (hw : forall e, 0 <= w e) (hp : forall i, 0 <= p i) (hs : Finset.univ.sum p = 1)
    (h : V -> Real) (hv : 0 < variance Finset.univ p h) :
    lawRate a b w p <= 2 * energy a b w h / variance Finset.univ p h := by
  have rhs0 : 0 <= 2 * energy a b w h / variance Finset.univ p h :=
    div_nonneg (by linarith [energy_nonneg a b hw h]) (le_of_lt hv)
  rcases le_or_gt (lawRate a b w p) 0 with hk | hk
  . linarith
  have bound : forall u : V -> Pos, Normalized Finset.univ p u ->
      8 * entropy Finset.univ p u <= (8 / lawRate a b w p) * prod a b w u := by
    intro u m
    rcases le_or_gt (entropy Finset.univ p u) 0 with h0 | h0
    . have d := prod_nonneg a b hw u
      have : 0 <= 8 / lawRate a b w p * prod a b w u :=
        mul_nonneg (div_nonneg (by norm_num) (le_of_lt hk)) d
      linarith
    . have le : lawRate a b w p <= prod a b w u / entropy Finset.univ p u :=
        csInf_le (lawRates_bdd hw) (Exists.intro u (And.intro m (And.intro h0 rfl)))
      have kh := ep_mul_le h0 le
      have hk0 : Ne (lawRate a b w p) 0 := ne_of_gt hk
      have e : 8 * entropy Finset.univ p u =
          8 / lawRate a b w p * (lawRate a b w p * entropy Finset.univ p u) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left kh (div_nonneg (by norm_num) (le_of_lt hk))
  have v := variance_necessary a b hw (div_nonneg (by norm_num) (le_of_lt hk))
    (fun i _ => hp i) hs bound h
  apply ep_le_div hv
  have hk0 : Ne (lawRate a b w p) 0 := ne_of_gt hk
  have m := mul_le_mul_of_nonneg_right v (le_of_lt hk)
  have e : 8 / lawRate a b w p * energy a b w h * lawRate a b w p = 8 * energy a b w h := by
    field_simp
  linarith

/-- Variance is positive for a full-support law and a nonconstant h. -/
theorem variance_pos {p : V -> Real} (hp : forall k, 0 < p k) {h : V -> Real} {i j : V}
    (hij : Ne (h i) (h j)) : 0 < variance Finset.univ p h := by
  rcases eq_or_lt_of_le (variance_nonneg (fun k _ => le_of_lt (hp k)) h) with e | lt
  . exfalso
    unfold variance at e
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (le_of_lt (hp k)) (sq_nonneg (h k - mean Finset.univ p h)))).mp e.symm
    have zi := (mul_eq_zero.mp (z i (Finset.mem_univ i))).resolve_left (ne_of_gt (hp i))
    have zj := (mul_eq_zero.mp (z j (Finset.mem_univ j))).resolve_left (ne_of_gt (hp j))
    have ai := pow_eq_zero_iff (two_ne_zero) |>.mp zi
    have aj := pow_eq_zero_iff (two_ne_zero) |>.mp zj
    exact hij (by linarith)
  . exact lt

/-- The rate set is nonempty as soon as some h has positive variance under p. -/
theorem lawRates_nonempty {a b : E -> V} {w : E -> Real} {p : V -> Real}
    (hw : forall e, 0 <= w e) (hp : forall i, 0 <= p i) (hs : Finset.univ.sum p = 1)
    {h : V -> Real} (hv : 0 < variance Finset.univ p h) : (lawRates a b w p).Nonempty := by
  obtain ht := finite_probe a b hw (fun i _ => hp i) hs h
    (by norm_num : (0:Real) < 1/2) (by norm_num)
  exact Exists.elim ht fun t ht => Exists.elim ht fun u hu => by
    have tp := hu.1
    have el := hu.2.2.2.2.1
    have pos : 0 < t^2 * variance Finset.univ p h := mul_pos (pow_pos tp 2) hv
    have H : 0 < entropy Finset.univ p u := by nlinarith
    exact Exists.intro _ (Exists.intro u (And.intro hu.2.1 (And.intro H rfl)))

end Connections.EntropyPath
