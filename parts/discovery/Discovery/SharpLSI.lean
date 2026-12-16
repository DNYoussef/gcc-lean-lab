import Discovery.SharpRate

/-! Corollaries of the sharp entropy rate: the standard log-Sobolev form with
constant R/2 (sharp over laws), robustness of the rate under conductance
perturbation, and the single-edge Bobkov-Tetali lower bound, sharp at the
half-half law. Sources: prior-art report
entropy-pa/PRIOR-ART.md, sections 1 to 3 and 5; plan item 1.6 in
PLAN-OPEN-PROBLEMS.md. This file is ASCII only. -/

/-!
References (checked 2026-12-16 at the pages named).

* S. G. Bobkov and P. Tetali, "Modified Logarithmic Sobolev Inequalities in
  Discrete Settings", J. Theoret. Probab. 19 (2006) 289-336,
  doi:10.1007/s10959-006-0016-3 (read in the paper's PDF). Example 3.9
  (pp. 304-305) gives the two-point bound rho_0 >= (a+b)/2 + sqrt(ab), with
  equality when a = b; `single_edge` and `single_edge_half` are that bound in
  conductance form. Proposition 3.6 (p. 300) orders the constants
  rho <= rho_0 <= rho_1 <= rho_2 <= lambda_1; its proof (p. 301) contains
  the inequality behind `sqrt_bound`, 4 E(sqrt u) <= E(u, log u). On p. 303,
  around (3.10) and (3.11), the paper attributes the symmetric two-point
  log-Sobolev constant to Gross and the non-symmetric one to Diaconis and
  Saloff-Coste; those original papers were not opened here.
* Effective resistance and the Dirichlet and Thomson energy principles:
  P. G. Doyle and J. L. Snell, "Random Walks and Electric Networks",
  arXiv:math/0001057 (abstract page and PDF).
* A uniform-in-law bound of the same order with a weaker constant can be
  derived from the capacitary criteria of A. Schlichting and M. Slowik,
  "Poincare and logarithmic Sobolev constants for metastable Markov chains
  via capacitary inequalities", Ann. Appl. Probab. 29 (2019) 3438-3488,
  doi:10.1214/19-AAP1484, arXiv:1705.05135 (abstract page). The derivation
  is ours; see parts/discovery/REFERENCES.md, item 3.
* That R/2 is exactly the best log-Sobolev constant uniform over laws
  (`log_sobolev_iff`) we did not find stated in the sources consulted.
-/
noncomputable section
namespace Discovery.Entropy
open Finset Real Filter GK GK.EntropyMixing

/-- For e > 0 the map t -> sqrt(t^2+e) is 1-Lipschitz:
(sqrt(x^2+e) - sqrt(y^2+e))^2 <= (x-y)^2. -/
private theorem smooth_abs (x y : Real) {e : Real} (he : 0 < e) :
    (Real.sqrt (x^2+e) - Real.sqrt (y^2+e))^2 <= (x-y)^2 := by
  have x0 : 0 <= x^2+e := by positivity
  have y0 : 0 <= y^2+e := by positivity
  have hA := sq_sqrt x0
  have hB := sq_sqrt y0
  have s : (x*y+e)^2 <= (x^2+e)*(y^2+e) := by nlinarith [sq_nonneg (x-y)]
  have key : x*y+e <= Real.sqrt (x^2+e) * Real.sqrt (y^2+e) := by
    rw [<- sqrt_mul x0]
    exact (le_abs_self _).trans (Real.abs_le_sqrt s)
  nlinarith [key, hA, hB]

variable {V E : Type*} [Fintype V] [Fintype E] {a b : E -> V} {w : E -> Real}
  {p : V -> Real} {u : V -> Pos} {C : Real}

omit [Fintype E] in
/-- Oscillation form of the two-point log-Sobolev inequality, for any finite
probability law p and any real f (zeros allowed): 2 Ent_p(f^2) <= osc(f)^2.
Here gap univ p g = sum p phi(g) - phi(sum p g) is the entropy Ent_p(g).
Source: PRIOR-ART.md section 2, ingredient 1 (Gross; Diaconis-Saloff-Coste);
proved from the repo's scalar lemma `gap_control` by smoothing f^2 to f^2+e
and letting e tend to 0. -/
theorem square_control {f : V -> Real} (hp : forall i, 0 <= p i)
    (hs : Finset.univ.sum p = 1) {A : Real}
    (osc : forall i j, (f i - f j)^2 <= A) :
    2 * gap univ p (fun i => f i^2) <= A := by
  let G : Real -> Real := fun e => 2 * gap univ p (fun i => f i^2 + e)
  have c := Real.continuous_mul_log
  have inner (i : V) : Continuous fun e : Real => f i^2 + e :=
    continuous_const.add continuous_id
  have cont : Continuous G :=
    continuous_const.mul ((continuous_finset_sum _ fun i _ =>
      continuous_const.mul (c.comp (inner i))).sub
      (c.comp (continuous_finset_sum _ fun i _ => continuous_const.mul (inner i))))
  have bound (e : Real) (he : 0 < e) : G e <= A :=
    (gap_control (f := fun i => f i^2 + e) (fun i _ => hp i) hs
      (fun i _ => add_pos_of_nonneg_of_pos (sq_nonneg _) he)
      (fun i _ j _ => (smooth_abs (f i) (f j) he).trans (osc i j))).1
  have lim := le_of_tendsto ((cont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0:Real)) bound)
  simpa [G] using lim

/-- Log-Sobolev from pair control: if (h i - h j)^2 <= C E(h) for all h, i, j,
then Ent_p(f^2) <= (C/2) E(f) for every law p and every real f.
Source: PRIOR-ART.md section 1 (note after the theorems). -/
theorem log_sobolev_of (ctrl : Controls a b w C) (hp : forall i, 0 <= p i)
    (hs : Finset.univ.sum p = 1) (f : V -> Real) :
    2 * gap univ p (fun i => f i^2) <= C * energy a b w f :=
  square_control hp hs (fun i j => ctrl f i j)

variable [Nontrivial V]

/-- Standard log-Sobolev inequality with the resistance diameter R: on a
connected conductance network, for every law p and every real f,
Ent_p(f^2) <= (R/2) E(f), with E the conductance Dirichlet form
E(f) = sum_e w_e (f(a e) - f(b e))^2.
Source: PRIOR-ART.md section 1, alpha_LSI(p,w) >= 2/R. -/
theorem log_sobolev (hw : forall e, 0 <= w e) (conn : Connected a b w)
    (hp : forall i, 0 <= p i) (hs : Finset.univ.sum p = 1) (f : V -> Real) :
    2 * gap univ p (fun i => f i^2) <= diameter a b w * energy a b w f :=
  log_sobolev_of (((diameter_spec hw conn).2 _).mpr le_rfl) hp hs f

/-- Sharpness over laws: a constant C >= 0 gives Ent_p(f^2) <= (C/2) E(f) for
every full-support law p and every real f exactly when R <= C. So R/2 is the
best log-Sobolev constant uniform in the law (inf over p of alpha_LSI is 2/R).
The converse direction goes through 4 E(sqrt u) <= E(u, log u) (`sqrt_bound`)
and the existing sharpness theorem `positive_iff`.
Source: PRIOR-ART.md section 1. -/
theorem log_sobolev_iff (hw : forall e, 0 <= w e) (conn : Connected a b w) (hc : 0 <= C) :
    (forall p : V -> Real, (forall k, 0 < p k) -> Finset.univ.sum p = 1 ->
      forall f : V -> Real, 2 * gap univ p (fun i => f i^2) <= C * energy a b w f) <->
    diameter a b w <= C := by
  rw [<- (diameter_spec hw conn).2 C]
  refine Iff.intro (fun H => ?_)
    (fun ctrl p pos hs f => log_sobolev_of ctrl (fun k => (pos k).le) hs f)
  apply (positive_iff a b hw hc).mp
  intro p u pos norm
  have l := H p pos norm.prob (fun i => Real.sqrt (u i).val)
  have sq : (fun i => (Real.sqrt (u i).val)^2) = fun i => (u i).val :=
    funext fun i => sq_sqrt (u i).property.le
  have e : gap univ p (fun i => (u i).val) = entropy univ p u := by
    simp only [gap,phi,norm.mass,log_one,mul_zero,sub_zero,entropy]
  rw [sq,e] at l
  linarith [mul_le_mul_of_nonneg_left (sqrt_bound a b hw u) hc]

section Robust
variable {w0 : E -> Real} {t : Real}

omit [Fintype V] [Nontrivial V] in
private theorem energy_dom (dom : forall e, t * w0 e <= w e) (h : V -> Real) :
    t * energy a b w0 h <= energy a b w h := by
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  linarith [mul_le_mul_of_nonneg_right (dom e) (sq_nonneg (h (a e) - h (b e)))]

omit [Fintype V] [Nontrivial V] in
private theorem prod_dom (dom : forall e, t * w0 e <= w e) (u : V -> Pos) :
    t * prod a b w0 u <= prod a b w u := by
  unfold prod
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  have d := GK.Research.sqrt_dissipation (u (b e)) (u (a e))
  have n : 0 <= ((u (a e)).val - (u (b e)).val) * (log (u (a e)).val - log (u (b e)).val) :=
    le_trans (by positivity) d
  linarith [mul_le_mul_of_nonneg_right (dom e) n]

omit [Fintype V] [Fintype E] [Nontrivial V] in
private theorem connected_dom (ht : 0 < t) (dom : forall e, t * w0 e <= w e)
    (conn : Connected a b w0) : Connected a b w := fun i j =>
  Relation.ReflTransGen.mono
    (fun _ _ h => Exists.elim h fun e hl =>
      Exists.intro e (And.intro ((mul_pos ht hl.1).trans_le (dom e)) hl.2))
    (conn i j)

/-- Conductance robustness, pointwise (plan item 1.6): if every conductance is
at least t > 0 times that of a connected nominal network w0 on the same edge
list, then for every law and density t * 8 Ent <= R0 * D, where R0 is the
nominal resistance diameter and D the entropy production of the perturbed
network w. So the decay rate keeps the fraction t of the nominal guarantee
8/R0. Source: PLAN-OPEN-PROBLEMS.md section 2, item 1.6; proof from
`uniform_upper` plus edge-wise comparison of E(u, log u). -/
theorem robust_pointwise (hw0 : forall e, 0 <= w0 e) (ht : 0 < t)
    (dom : forall e, t * w0 e <= w e) (conn : Connected a b w0)
    (h : Normalized univ p u) :
    t * (8 * entropy univ p u) <= diameter a b w0 * prod a b w u := by
  have rp := (diameter_spec hw0 conn).1
  have u0 := (uniform_upper hw0 rp.le (((diameter_spec hw0 conn).2 _).mpr le_rfl) h).1
  linarith [mul_le_mul_of_nonneg_left u0 ht.le,
    mul_le_mul_of_nonneg_left (prod_dom (a := a) (b := b) dom u) rp.le]

/-- Conductance robustness, infimum form (plan item 1.6): under the same
hypotheses the resistance diameter R of the perturbed network w satisfies
t * R <= R0, and its optimal uniform rate (the infimum of D/H over
all laws and densities, equal to 8/R by `sharp_infimum`) is at least
t * (8 / R0). Proof step (not part of the statement): w is connected, since
every positive nominal edge stays positive. Source: PLAN-OPEN-PROBLEMS.md
section 2, item 1.6. -/
theorem robust_rate (hw0 : forall e, 0 <= w0 e) (ht : 0 < t)
    (dom : forall e, t * w0 e <= w e) (conn : Connected a b w0) :
    t * diameter a b w <= diameter a b w0 /\
      t * (8 / diameter a b w0) <= sInf (rates a b w (fun _ _ => True)) := by
  have hw : forall e, 0 <= w e := fun e => (mul_nonneg ht.le (hw0 e)).trans (dom e)
  have conn' := connected_dom ht dom conn
  have rp0 := (diameter_spec hw0 conn).1
  have rp := (diameter_spec hw conn').1
  have inv : t * (1/t) = 1 := mul_one_div_cancel (ne_of_gt ht)
  have le : t * diameter a b w <= diameter a b w0 := by
    have c : Controls a b w (diameter a b w0 * (1/t)) := fun h i j => by
      have r := ((diameter_spec hw0 conn).2 _).mpr le_rfl h i j
      have k : 0 <= diameter a b w0 * (1/t) := by positivity
      have m := mul_le_mul_of_nonneg_left (energy_dom (a := a) (b := b) dom h) k
      have q : diameter a b w0 * (1/t) * (t * energy a b w0 h) =
          diameter a b w0 * energy a b w0 h := by
        linear_combination (diameter a b w0 * energy a b w0 h) * inv
      linarith
    have d := ((diameter_spec hw conn').2 _).mp c
    have m := mul_le_mul_of_nonneg_left d ht.le
    have q : t * (diameter a b w0 * (1/t)) = diameter a b w0 := by
      linear_combination (diameter a b w0) * inv
    linarith
  refine And.intro le ?_
  rw [sharp_infimum hw conn']
  have diff : 8 / diameter a b w - t * (8 / diameter a b w0) =
      8 * (diameter a b w0 - t * diameter a b w) / (diameter a b w * diameter a b w0) := by
    field_simp
  have z : 0 <= 8 * (diameter a b w0 - t * diameter a b w) /
      (diameter a b w * diameter a b w0) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr le)) (mul_pos rp rp0).le
  linarith
end Robust

section Edge
/-! Single edge: Bobkov-Tetali lower bound, sharp at the half-half law (Bobkov and Tetali 2006, Example 3.9, pp. 304-305,
where the derivation is left as an exercise; PRIOR-ART.md section 3(A)).
Write P = r^2 and Q = s^2 for the two masses and K = (1/r + 1/s)^2. With
t = x/y the claim reduces to bt r s t >= 0, where bt is convex because
t^2 (r^2 t + s^2) bt''(t) = (r t - s)^2, and bt(1) = bt'(1) = 0. -/

/-- The one-variable reduction of the single-edge inequality. -/
private def bt (r s t : Real) : Real :=
  (t-1)*log t - (1/r+1/s)^2*(r^2*phi t - phi (r^2*t+s^2))

/-- Its derivative. -/
private def bt1 (r s t : Real) : Real :=
  log t + 1 - 1/t - (1/r+1/s)^2*r^2*(log t - log (r^2*t+s^2))

private theorem bt1_deriv {r s t : Real} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (bt1 r s) ((r*t-s)^2/(t^2*(r^2*t+s^2))) t := by
  have q : 0 < r^2*t+s^2 := by positivity
  have t0 := ht.ne'
  have q0 := q.ne'
  have r0 := hr.ne'
  have s0 := hs.ne'
  have h1 := Real.hasDerivAt_log t0
  have h2 := (hasDerivAt_const t (1:Real)).div (hasDerivAt_id' t) t0
  have h3 := (((hasDerivAt_id' t).const_mul (r^2)).add_const (s^2)).log q0
  have h : HasDerivAt (bt1 r s) _ t :=
    ((h1.add_const 1).sub h2).sub ((h1.sub h3).const_mul ((1/r+1/s)^2*r^2))
  refine h.congr_deriv ?_
  field_simp
  ring

private theorem bt_deriv {r s t : Real} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (bt r s) (bt1 r s t) t := by
  have q : 0 < r^2*t+s^2 := by positivity
  have t0 := ht.ne'
  have r0 := hr.ne'
  have s0 := hs.ne'
  have h1 := ((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_log t0)
  have h2 := dphi (hasDerivAt_id' t) ht
  have h3 := dphi (((hasDerivAt_id' t).const_mul (r^2)).add_const (s^2)) q
  have h : HasDerivAt (bt r s) _ t :=
    h1.sub (((h2.const_mul (r^2)).sub h3).const_mul ((1/r+1/s)^2))
  refine h.congr_deriv ?_
  unfold bt1
  field_simp
  ring

private theorem bt_nonneg {r s t : Real} (hr : 0 < r) (hs : 0 < s) (hrs : r^2+s^2 = 1)
    (ht : 0 < t) : 0 <= bt r s t := by
  have b1 : bt1 r s 1 = 0 := by simp [bt1, hrs]
  have b0 : bt r s 1 = 0 := by simp [bt, phi, hrs]
  have mono : MonotoneOn (bt1 r s) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (bt1_deriv hr hs (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (bt1_deriv hr hs (Set.mem_Ioi.mp (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have x0 := Set.mem_Ioi.mp (interior_subset hx)
        rw [(bt1_deriv hr hs x0).deriv]
        exact div_nonneg (sq_nonneg _)
          (mul_pos (pow_pos x0 2) (add_pos (mul_pos (pow_pos hr 2) x0) (pow_pos hs 2))).le)
  have one : (0:Real) < 1 := one_pos
  match le_total t 1 with
  | Or.inl h =>
    have anti : AntitoneOn (bt r s) (Set.Icc t 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t 1)
        (fun x hx => (bt_deriv hr hs (ht.trans_le (Set.mem_Icc.mp hx).1)).continuousAt.continuousWithinAt)
        (fun x hx => (bt_deriv hr hs (ht.trans_le (Set.mem_Icc.mp (interior_subset hx)).1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have m := Set.mem_Icc.mp (interior_subset hx)
          have x0 := ht.trans_le m.1
          rw [(bt_deriv hr hs x0).deriv, <- b1]
          exact mono x0 one m.2)
    have k := anti (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    linarith
  | Or.inr h =>
    have up : MonotoneOn (bt r s) (Set.Icc 1 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
        (fun x hx => (bt_deriv hr hs (one.trans_le (Set.mem_Icc.mp hx).1)).continuousAt.continuousWithinAt)
        (fun x hx => (bt_deriv hr hs (one.trans_le (Set.mem_Icc.mp (interior_subset hx)).1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have m := Set.mem_Icc.mp (interior_subset hx)
          have x0 := one.trans_le m.1
          rw [(bt_deriv hr hs x0).deriv, <- b1]
          exact mono one x0 m.1)
    have k := up (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    linarith

/-- Scalar single-edge inequality (Bobkov-Tetali 2006, Example 3.9): for masses
P = r^2, Q = s^2 with P + Q = 1 and a density (x, y) with P x + Q y = 1,
(1/r + 1/s)^2 (P x log x + Q y log y) <= (x - y)(log x - log y). -/
theorem edge_scalar {r s x y : Real} (hr : 0 < r) (hs : 0 < s) (hrs : r^2+s^2 = 1)
    (hx : 0 < x) (hy : 0 < y) (m : r^2*x + s^2*y = 1) :
    (1/r+1/s)^2 * (r^2*(x*log x) + s^2*(y*log y)) <= (x-y)*(log x - log y) := by
  have g := bt_nonneg hr hs hrs (div_pos hx hy)
  have y0 := hy.ne'
  have r0 := hr.ne'
  have s0 := hs.ne'
  have l1 : log (x/y) = log x - log y := Real.log_div hx.ne' y0
  have l2 : r^2*(x/y)+s^2 = 1/y := by
    field_simp
    linarith
  have l3 : log (1/y) = - log y := by rw [one_div, Real.log_inv]
  have eq : y * bt r s (x/y) = (x-y)*(log x - log y) -
      (1/r+1/s)^2*(r^2*x*(log x - log y) + log y) := by
    unfold bt phi
    rw [l2, l1, l3]
    field_simp
    ring
  have g' := mul_nonneg hy.le g
  rw [eq] at g'
  have mm := congrArg (fun q => q * ((1/r+1/s)^2 * log y)) m
  simp only at mm
  linarith

/-- Single edge of conductance c >= 0 between `true` and `false`, any
full-support law p: the entropy production dominates
c (1/sqrt(p true) + 1/sqrt(p false))^2 times the entropy, so the best rate
for the law p is at least c (1/sqrt p + 1/sqrt q)^2 (at p = 1/2 the
bound is 8c). Source: Bobkov and Tetali, J. Theoret.
Probab. 19 (2006), Example 3.9; PRIOR-ART.md section 3(A). -/
theorem single_edge {c : Real} (hc : 0 <= c) {p : Bool -> Real} {u : Bool -> Pos}
    (hp : forall k, 0 < p k) (h : Normalized univ p u) :
    c * (1/Real.sqrt (p true) + 1/Real.sqrt (p false))^2 * entropy univ p u <=
      prod (fun _ : Unit => true) (fun _ => false) (fun _ => c) u := by
  have rt := sq_sqrt (hp true).le
  have rf := sq_sqrt (hp false).le
  have hrs : Real.sqrt (p true)^2 + Real.sqrt (p false)^2 = 1 := by
    rw [rt, rf]
    have pr := h.prob
    rw [Fintype.sum_bool] at pr
    exact pr
  have m : Real.sqrt (p true)^2 * (u true).val + Real.sqrt (p false)^2 * (u false).val = 1 := by
    rw [rt, rf]
    have ms := h.mass
    rw [Fintype.sum_bool] at ms
    exact ms
  have k := edge_scalar (sqrt_pos.mpr (hp true)) (sqrt_pos.mpr (hp false)) hrs
    (u true).property (u false).property m
  rw [rt, rf] at k
  have ep : entropy univ p u = p true * ((u true).val * log (u true).val) +
      p false * ((u false).val * log (u false).val) := Fintype.sum_bool _
  have pp : prod (fun _ : Unit => true) (fun _ => false) (fun _ => c) u =
      c * ((u true).val - (u false).val) * (log (u true).val - log (u false).val) := by
    simp only [prod, Finset.univ_unique, Finset.sum_singleton]
  rw [ep, pp, mul_assoc c, mul_assoc c]
  exact mul_le_mul_of_nonneg_left k hc

/-- Single edge of conductance c > 0, half-half law: the Bobkov-Tetali lower
bound is sharp there, attained in the limit: the infimum of D/H over all densities at p = (1/2, 1/2) is exactly 8c, the value of
c (1/sqrt p + 1/sqrt q)^2 at p = 1/2. Proved from the existing `pair_infimum`
and the single-edge resistance 1/c. Source: Bobkov-Tetali 2006, Example 3.9
("with equality when a = b"); PRIOR-ART.md section 3(A). -/
theorem single_edge_half {c : Real} (hc : 0 < c) :
    sInf (pairRates (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false
      (fun _ => True)) = 8 * c := by
  have hw : forall e : Unit, 0 <= (fun _ : Unit => c) e := fun _ => hc.le
  have path : Linked (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false :=
    Relation.ReflTransGen.single (Exists.intro () (And.intro hc (Or.inl (And.intro rfl rfl))))
  have ne : Not (true = false) := by decide
  rw [pair_infimum hw path ne]
  have spec := resistance_spec hw path ne
  have en (f : Bool -> Real) :
      energy (fun _ : Unit => true) (fun _ => false) (fun _ => c) f = c * (f true - f false)^2 := by
    simp only [energy, Finset.univ_unique, Finset.sum_singleton]
  have upper : resistance (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false <= 1/c := by
    apply (spec.2 _).mp
    intro f
    rw [en, <- mul_assoc, one_div_mul_cancel hc.ne', one_mul]
  have lower : 1/c <= resistance (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false := by
    have ctrl := (spec.2 _).mpr le_rfl (fun k => if k then 1 else 0)
    rw [en] at ctrl
    norm_num at ctrl
    have inv : c * (1/c) = 1 := mul_one_div_cancel hc.ne'
    have k0 : 0 <= 1/c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ctrl k0,
      congrArg (fun z => resistance (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false * z) inv]
  rw [le_antisymm upper lower]
  field_simp
end Edge
end Discovery.Entropy
