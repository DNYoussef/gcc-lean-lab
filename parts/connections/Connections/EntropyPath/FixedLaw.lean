import Discovery.SharpRate -- SharpLSI is not needed: only SharpRate's definitions are used

/-!
# Entropy decay at a fixed equilibrium law: generic two-sided bounds (plan 2.8, I47)

Definitions are the ones of `Discovery.Entropy` (from the project's private entropy notes, not
published: a probability law p, a positive density u of p-mean one, natural logarithms):

* H(u) = `entropy univ p u` = sum_i p_i u_i log u_i, for `Normalized univ p u`
  (GK.EntropyMixing).
* D(u) = `prod a b w u` = sum_e w_e (u(a e) - u(b e)) (log u(a e) - log u(b e))
  (Discovery.Bounds).
* alpha(p) = `lawRate a b w p` = inf { D(u)/H(u) : u normalized for p, H(u) > 0 }.
  This is the fixed-law version of `Discovery.Entropy.rates` (Discovery.SharpRate), whose
  infimum over all laws is 8/R (`sharp_infimum`; it assumes at least two vertices, nonnegative
  conductances and connectivity by positive-conductance edges, and R is the effective-resistance
  diameter). The source remarks that for a fixed law the same lower bound 8/R holds (when the
  rate set is nonempty), but its optimal rate may be higher.

Proved here, for any finite network (no connectivity is assumed in this file) and any fixed law p:
* `lawRate_ge`: if C > 0, the rate set is nonempty and 8 H <= C D for all normalized u, then
  8/C <= alpha(p).
* `lawRate_le`: for nonnegative conductances and a probability law p, every h with Var_p(h) > 0
  gives alpha(p) <= 2 E(h) / Var_p(h) (the linearization at u = 1, via the repo's
  `variance_necessary`).
* `lawRates_nonempty`, `variance_pos`: for nonnegative conductances and a probability law p, an h
  with Var_p(h) > 0 gives a positive-entropy density and hence a nonempty rate set. Every
  nonconstant h has positive variance when every vertex has positive probability.

Idea of the argument. Write alpha = alpha(p).
* Lower bound (`lawRate_ge`): for each quotient, divide 8 H <= C D by C H > 0 to get 8/C <= D/H. A
  lower bound for every member of the nonempty quotient set also bounds its infimum from below.
  The imported bound 8 H <= R D supplies the hypothesis with C = R, under the network assumptions
  of `Discovery.SharpRate`.
* Upper bound (`lawRate_le`): if alpha > 0, every normalized u has 8 H <= (8/alpha) D, because
  alpha <= D/H when H > 0, and the claim is trivial when H <= 0 since D >= 0. Then the imported
  linearization `variance_necessary` turns this into 4 Var(h) <= (8/alpha) E(h), that is
  alpha <= 2 E(h)/Var(h). The linearization puts g_i = h_i - sum_j p_j h_j, so that
  sum_i p_i g_i = 0 and Var(h) = sum_i p_i g_i^2, and u_i = 1 + t g_i has mean one (t small enough
  that u_i > 0). In (1+x) log(1+x) = x + x^2/2 + O(x^3) the linear terms cancel after averaging,
  leaving the entropy coefficient t^2 Var(h)/2. On each edge the density difference is
  t (h(a e) - h(b e)) and the log-density difference has the same linear term, giving the
  dissipation coefficient t^2 E(h), where E(h) = sum_e w_e (h(a e) - h(b e))^2. If alpha <= 0 the
  claim holds because the right side is
  nonnegative.
* Nonemptiness: given h with Var(h) > 0, `finite_probe` supplies t > 0 and a normalized u with
  3 H >= t^2 Var(h) > 0, so D(u)/H(u) lies in the rate set.

Route comparison. The upper bound is the same linearization idea as [BobkovTetali2006],
Proposition 3.5 (testing the inequality on 1 + f/n and letting n grow). It bounds the constant by
the spectral gap in their normalization. Here the quotient is D/H, and the same perturbation
gives 2 E(h)/Var(h). The Lean proof uses the imported `variance_necessary`, which works with
finite perturbations of small amplitude rather than an explicit limit n to infinity. For the
lower bound `8/R <= alpha(p)` we did not find a published fixed-law statement in terms of the
resistance diameter in the sources
consulted (searches on modified log-Sobolev constants with effective resistance, on the factor two
against the spectral gap, and on linearization at equilibrium; closest pages opened: the paper
above, full text). A failed search does not show absence.

References
* [BobkovTetali2006] S. G. Bobkov and P. Tetali, "Modified Logarithmic Sobolev Inequalities in
  Discrete Settings", J. Theoret. Probab. 19 (2006), doi:10.1007/s10959-006-0016-3
  (author-hosted preprint, full text; page range not confirmed).

ASCII only.
-/

noncomputable section
namespace Connections.EntropyPath
open Real GK GK.EntropyMixing Discovery.Entropy

/-- a/c <= b from a <= b c, c > 0 (ASCII-named helper).
Since c > 0, dividing a <= b * c by c keeps the inequality. -/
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

/-- The entropy-decay rate alpha(p) = inf D/H at the fixed law p, as Lean's `sInf` of `lawRates`.
When the set is nonempty and bounded below (`lawRates_bdd` gives this for nonnegative
conductances), it is the greatest lower bound of D/H. If the set is empty, as for a point-mass law
with no positive-entropy normalized density, `sInf` is 0 and this is not the best rate. -/
def lawRate (a b : E -> V) (w : E -> Real) (p : V -> Real) : Real :=
  sInf (lawRates a b w p)

/-- The rate set is bounded below by 0 when all conductances are nonnegative, since each quotient
is a nonnegative dissipation over a positive entropy. Needed so that `sInf` can be compared with
elements via `csInf_le`. -/
theorem lawRates_bdd {a b : E -> V} {w : E -> Real} {p : V -> Real}
    (hw : forall e, 0 <= w e) : BddBelow (lawRates a b w p) := by
  refine Exists.intro 0 ?_
  intro r hr
  simp only [lawRates, Quotients, Set.mem_setOf_eq] at hr
  exact Exists.elim hr fun u hu => by
    rw [hu.2.2]
    exact div_nonneg (prod_nonneg a b hw u) (le_of_lt hu.2.1)

/-- Lower bound: if C > 0, the rate set is nonempty and 8 H <= C D for every normalized u, then
8/C <= alpha(p). -/
theorem lawRate_ge {a b : E -> V} {w : E -> Real} {p : V -> Real} {C : Real} (hC : 0 < C)
    (hne : (lawRates a b w p).Nonempty)
    (H : forall u : V -> Pos, Normalized Finset.univ p u ->
      8 * entropy Finset.univ p u <= C * prod a b w u) :
    8 / C <= lawRate a b w p := by
  -- 8/C is a lower bound for every element of the nonempty set, hence at most its infimum.
  apply le_csInf hne
  intro r hr
  simp only [lawRates, Quotients, Set.mem_setOf_eq] at hr
  -- Take an element D(u)/H(u) with H(u) > 0; we must show 8/C <= D(u)/H(u), i.e. (8/C) H <= D.
  exact Exists.elim hr fun u hu => by
    rw [hu.2.2]
    apply ep_le_div hu.2.1
    have e : 8 / C * entropy Finset.univ p u = 8 * entropy Finset.univ p u / C := by ring
    rw [e]
    apply ep_div_le hC
    -- What remains is 8 H <= D * C: the assumed bound with the factors on the right exchanged.
    linarith [H u hu.1]

/-- Upper bound: for nonnegative conductances and a probability law p, every h with Var_p(h) > 0
gives alpha(p) <= 2 E(h) / Var_p(h). -/
theorem lawRate_le {a b : E -> V} {w : E -> Real} {p : V -> Real}
    (hw : forall e, 0 <= w e) (hp : forall i, 0 <= p i) (hs : Finset.univ.sum p = 1)
    (h : V -> Real) (hv : 0 < variance Finset.univ p h) :
    lawRate a b w p <= 2 * energy a b w h / variance Finset.univ p h := by
  -- The conductances are nonnegative, so E(h) >= 0; Var_p(h) > 0 makes the quotient nonnegative.
  have rhs0 : 0 <= 2 * energy a b w h / variance Finset.univ p h :=
    div_nonneg (by linarith [energy_nonneg a b hw h]) (le_of_lt hv)
  -- If alpha <= 0 the claim is immediate from the nonnegativity of the right side.
  rcases le_or_gt (lawRate a b w p) 0 with hk | hk
  . linarith
  -- Now alpha > 0. Every normalized u satisfies 8 H <= (8/alpha) D.
  have bound : forall u : V -> Pos, Normalized Finset.univ p u ->
      8 * entropy Finset.univ p u <= (8 / lawRate a b w p) * prod a b w u := by
    intro u m
    -- Case H <= 0: the left side is <= 0 and the right side is >= 0 because D >= 0.
    rcases le_or_gt (entropy Finset.univ p u) 0 with h0 | h0
    . have d := prod_nonneg a b hw u
      have : 0 <= 8 / lawRate a b w p * prod a b w u :=
        mul_nonneg (div_nonneg (by norm_num) (le_of_lt hk)) d
      linarith
    -- Case H > 0: u gives an element D/H of the rate set, so alpha <= D/H (infimum is a lower bound),
    -- i.e. alpha H <= D; multiply by 8/alpha > 0.
    . have le : lawRate a b w p <= prod a b w u / entropy Finset.univ p u :=
        csInf_le (lawRates_bdd hw) (Exists.intro u (And.intro m (And.intro h0 rfl)))
      have kh := ep_mul_le h0 le
      have hk0 : Ne (lawRate a b w p) 0 := ne_of_gt hk
      have e : 8 * entropy Finset.univ p u =
          8 / lawRate a b w p * (lawRate a b w p * entropy Finset.univ p u) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left kh (div_nonneg (by norm_num) (le_of_lt hk))
  -- The imported linearization: a constant C = 8/alpha valid for all normalized u forces
  -- 4 Var(h) <= C E(h), by testing on u = 1 + t (h - mean h) with small t.
  have v := variance_necessary a b hw (div_nonneg (by norm_num) (le_of_lt hk))
    (fun i _ => hp i) hs bound h
  -- Rearrange 4 Var <= (8/alpha) E into alpha <= 2 E / Var: multiply by alpha/4 and divide by Var > 0.
  apply ep_le_div hv
  have hk0 : Ne (lawRate a b w p) 0 := ne_of_gt hk
  have m := mul_le_mul_of_nonneg_right v (le_of_lt hk)
  have e : 8 / lawRate a b w p * energy a b w h * lawRate a b w p = 8 * energy a b w h := by
    field_simp
  linarith

/-- Variance is positive for a full-support law and a nonconstant h. -/
theorem variance_pos {p : V -> Real} (hp : forall k, 0 < p k) {h : V -> Real} {i j : V}
    (hij : Ne (h i) (h j)) : 0 < variance Finset.univ p h := by
  -- Variance is a sum of nonnegative terms; if it were 0, every term would vanish, forcing
  -- h i = mean = h j (each weight p k is positive), contradicting h i != h j.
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

/-- For nonnegative conductances and a probability law p, an h with Var_p(h) > 0 gives a
positive-entropy normalized density, hence a nonempty rate set. -/
theorem lawRates_nonempty {a b : E -> V} {w : E -> Real} {p : V -> Real}
    (hw : forall e, 0 <= w e) (hp : forall i, 0 <= p i) (hs : Finset.univ.sum p = 1)
    {h : V -> Real} (hv : 0 < variance Finset.univ p h) : (lawRates a b w p).Nonempty := by
  -- The probe gives u = 1 + t (h - mean h), a normalized density with t^2 Var <= 3 H (delta = 1/2).
  obtain ht := finite_probe a b hw (fun i _ => hp i) hs h
    (by norm_num : (0:Real) < 1/2) (by norm_num)
  exact Exists.elim ht fun t ht => Exists.elim ht fun u hu => by
    have tp := hu.1
    have el := hu.2.2.2.2.1
    have pos : 0 < t^2 * variance Finset.univ p h := mul_pos (pow_pos tp 2) hv
    -- From t^2 Var <= 2 (1 + 1/2) H and t^2 Var > 0 we get H > 0 (linear in H and t^2 Var).
    have H : 0 < entropy Finset.univ p u := by nlinarith
    exact Exists.intro _ (Exists.intro u (And.intro hu.2.1 (And.intro H rfl)))

end Connections.EntropyPath
