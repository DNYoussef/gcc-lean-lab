import Discovery.Resistance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The resistance diameter against the number of vertices and the spectral gap.

What is proved, in plain words. A finite network has vertices V, edges e from a e to b e with
conductance w e >= 0, and energy E(h) = sum_e w e (h (a e) - h (b e))^2. R is the resistance
diameter of `Discovery.Resistance`, p a probability law on V, and g is a Poincare constant when
g Var_p(h) <= E(h) for every h (`Poincare`).
* `poincare_of_diameter`: on a connected network with |V| >= 2, 4/R is a Poincare constant for p.
* `diameter_of_poincare`: if |V| >= 2, every mass is at least m > 0 and g > 0 is a Poincare
  constant, then R <= 2/(m g).
* `card_le_diameter`: on a connected network with n >= 2 vertices and total conductance W,
  n - 1 <= R W.
* `chain_diameter`: with the weights p x P x y / 2 of a stochastic matrix P, W = 1/2 and so
  R >= 2 (n - 1) when the network is connected and n >= 2.
* `resistance_not_enough`: for symmetric chains with uniform law, R <= 3n does not bound the
  Poincare constants away from 0 as n grows.

Idea of the argument. The first item is `uniform_upper` followed by `variance_necessary`. For the
second, keep only the terms of i and j in the variance and use Cauchy-Schwarz. For the third, send
h to the vector of sqrt(w e) (h (a e) - h (b e)). The range has dimension at least n - 1. The
squared lengths of the projections of the unit vectors to it add up to its dimension, and control
of the pair (a e, b e) bounds the e-th one by R w e.

Comparison with the literature. For a chain on n states, 2 (n - 1) is the lower bound (3.54) for the
largest mean commute time in [AldousFill2014, Proposition 3.18, p. 80]. Corollary 3.11 on p. 71
says that commute time is effective resistance times the total weight w, and w = 1 when edge {x, y}
has weight p x P x y. The remark after the proposition gives equality for random walk on the
complete graph. The third item is one half of Foster's theorem [AldousFill2014, Corollary 3.12,
p. 71], there an equality for the sum over edges of conductance times effective resistance; for
simple graphs see also [LevinPeres2017, Exercise 10.20, p. 149]. The second item is
[AldousFill2014, Lemma 4.25, p. 132], since the relaxation time there is the reciprocal of the gap.
Example 4.35 on p. 141 joins two complete graphs on m vertices by a perfect matching and gives
relaxation time m/2. The two-block chain here plays the same part with weaker links spread
over all cross pairs. The library does not prove that its `diameter`, a supremum of quotients,
equals the largest electrical resistance, and it has no commute times. That translation is on paper.

References
[AldousFill2014] D. Aldous and J. A. Fill, "Reversible Markov Chains and Random Walks on Graphs",
  unfinished monograph, 2002, recompiled 2014. https://www.stat.berkeley.edu/~aldous/RWG/book.pdf
[LevinPeres2017] D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, "Markov Chains and
  Mixing Times", second edition, 2017. https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf -/
noncomputable section
namespace Discovery.Entropy
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] {a b : E -> V} {w : E -> Real}
  {p : V -> Real} {C g : Real}

/-- g is a Poincare constant of the network under the weights p: g Var_p(h) <= E(h) for every
potential h. For a reversible chain with stationary law p and E its Dirichlet form, the largest
such g is the spectral gap. -/
def Poincare (a b : E -> V) (w : E -> Real) (p : V -> Real) (g : Real) : Prop :=
  forall h : V -> Real, g * variance univ p h <= energy a b w h

/-- If C controls every pair then 4 Var_p(h) <= C E(h) for every probability law p. -/
theorem variance_of_controls (hw : forall e, 0 <= w e) (hc : 0 <= C) (ctrl : Controls a b w C)
    (hp : forall i, 0 <= p i) (hs : univ.sum p = 1) (h : V -> Real) :
    4 * variance univ p h <= C * energy a b w h :=
  variance_necessary a b hw hc (fun i _ => hp i) hs
    (fun _ n => (uniform_upper hw hc ctrl n).1) h

/-- On a connected network with resistance diameter R, 4/R is a Poincare constant for every
probability law. -/
theorem poincare_of_diameter [Nontrivial V] (hw : forall e, 0 <= w e) (conn : Connected a b w)
    (hp : forall i, 0 <= p i) (hs : univ.sum p = 1) :
    Poincare a b w p (4 / diameter a b w) := by
  intro h
  have d := diameter_spec hw conn
  have k := variance_of_controls hw d.1.le ((d.2 _).mpr le_rfl) hp hs h
  refine le_of_mul_le_mul_left ?_ d.1
  have R0 := d.1.ne'
  rw [show diameter a b w * (4 / diameter a b w * variance univ p h) = 4 * variance univ p h by
    field_simp]
  exact k

/-- For a positive law, a Poincare constant g > 0 controls the pair (i, j) with constant
(1/p i + 1/p j)/g. -/
theorem pair_of_poincare (hg : 0 < g) (hp : forall i, 0 < p i) (gap : Poincare a b w p g)
    (i j : V) : PairControl a b w i j ((1 / p i + 1 / p j) / g) := by
  classical
  intro h
  have pi := hp i
  have pj := hp j
  have E0 : g * variance univ p h <= energy a b w h := gap h
  have var : (h i - h j)^2 <= (1 / p i + 1 / p j) * variance univ p h := by
    by_cases ne : i = j
    . subst ne
      rw [sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (variance_nonneg (fun k _ => (hp k).le) h)
    have two : p i * (h i - mean univ p h)^2 + p j * (h j - mean univ p h)^2 <=
        variance univ p h := by
      rw [<- sum_pair (f := fun k => p k * (h k - mean univ p h)^2) ne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun k _ _ => mul_nonneg (hp k).le (sq_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left two (by positivity))
    -- The two sides differ by (p i x + p j y)^2 / (p i p j), x and y the two deviations.
    have key : (1 / p i + 1 / p j) *
        (p i * (h i - mean univ p h)^2 + p j * (h j - mean univ p h)^2) - (h i - h j)^2 =
        (p i * (h i - mean univ p h) + p j * (h j - mean univ p h))^2 / (p i * p j) := by
      field_simp
      ring
    have pos : 0 <= (p i * (h i - mean univ p h) + p j * (h j - mean univ p h))^2 /
        (p i * p j) := by positivity
    linarith only [key, pos]
  refine le_of_mul_le_mul_left ?_ hg
  rw [show g * ((1 / p i + 1 / p j) / g * energy a b w h) =
    (1 / p i + 1 / p j) * energy a b w h by field_simp]
  have c0 : 0 <= 1 / p i + 1 / p j := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right var hg.le, mul_le_mul_of_nonneg_left E0 c0]

omit [Fintype V] in
/-- A finite control constant for every pair makes the network connected. -/
theorem connected_of_controls (hw : forall e, 0 <= w e) (hc : 0 <= C)
    (ctrl : Controls a b w C) : Connected a b w :=
  fun i j => (link_iff hw).mpr (Exists.intro C (And.intro hc (fun h => ctrl h i j)))

/-- If every mass is at least m > 0 and g > 0 is a Poincare constant, then the resistance
diameter is at most 2/(m g). Connectedness is not assumed: it follows. -/
theorem diameter_of_poincare [Nontrivial V] {m : Real} (hw : forall e, 0 <= w e) (hg : 0 < g)
    (hm : 0 < m) (hp : forall i, m <= p i) (gap : Poincare a b w p g) :
    diameter a b w <= 2 / (m * g) := by
  have ctrl : Controls a b w (2 / (m * g)) := by
    intro h i j
    refine (pair_of_poincare hg (fun k => hm.trans_le (hp k)) gap i j h).trans
      (mul_le_mul_of_nonneg_right ?_ (energy_nonneg a b hw h))
    rw [<- div_div]
    refine div_le_div_of_nonneg_right ?_ hg.le
    have x := one_div_le_one_div_of_le hm (hp i)
    have y := one_div_le_one_div_of_le hm (hp j)
    linarith only [x, y, show 2 / m = 1 / m + 1 / m by ring]
  exact ((diameter_spec hw (connected_of_controls hw (by positivity) ctrl)).2 _).mp ctrl

/-- The weighted edge differences of a potential, as a vector indexed by the edges. -/
private def flow (a b : E -> V) (w : E -> Real) :
    LinearMap (RingHom.id Real) (V -> Real) (EuclideanSpace Real E) where
  toFun h := WithLp.toLp 2 (fun e => Real.sqrt (w e) * (h (a e) - h (b e)))
  map_add' x y := by ext e; simp; ring
  map_smul' c x := by ext e; simp; ring

omit [Fintype V] in
private theorem flow_norm (hw : forall e, 0 <= w e) (h : V -> Real) :
    norm (flow a b w h)^2 = energy a b w h := by
  rw [EuclideanSpace.norm_sq_eq, energy]
  refine sum_congr rfl fun e _ => ?_
  simp [flow, mul_pow, Real.sq_sqrt (hw e)]

/-- If C controls every pair of a network with n vertices and total conductance W, then
n - 1 <= C W. Loops may be listed, and each adds its weight to W. -/
theorem card_le_of_controls (hw : forall e, 0 <= w e) (hc : 0 <= C) (ctrl : Controls a b w C) :
    (Fintype.card V : Real) - 1 <= C * univ.sum w := by
  let U := LinearMap.range (flow a b w)
  let u := stdOrthonormalBasis Real U
  -- Zero energy forces a constant potential, so the range has dimension at least n - 1.
  have dim : Fintype.card V <= Module.finrank Real U + 1 := by
    have ker : LinearMap.ker (flow a b w) <= Submodule.span Real {fun _ : V => (1 : Real)} := by
      intro h hh
      have z : energy a b w h = 0 := by
        rw [<- flow_norm hw, LinearMap.mem_ker.mp hh]
        simp
      rcases isEmpty_or_nonempty V with e|e
      . rw [Subsingleton.elim h 0]
        exact Submodule.zero_mem _
      . refine Submodule.mem_span_singleton.mpr (Exists.intro (h e.some) (funext fun k => ?_))
        have s := ctrl h e.some k
        rw [z, mul_zero] at s
        have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm s (sq_nonneg _))
        simp
        linarith only [this]
    have one := (Submodule.finrank_mono ker).trans
      (finrank_span_le_card (R := Real) ({fun _ : V => (1 : Real)} : Set (V -> Real)))
    have total := LinearMap.finrank_range_add_finrank_ker (flow a b w)
    rw [Module.finrank_fintype_fun_eq_card] at total
    rw [Set.toFinset_singleton, card_singleton] at one
    change Module.finrank Real U + _ = _ at total
    omega
  -- s e is the squared length of the projection of the e-th unit vector to the range.
  let s : E -> Real := fun e => univ.sum fun k => ((u k : EuclideanSpace Real E) e)^2
  have edge (e : E) : s e <= C * w e := by
    let x : U := univ.sum fun k => HSMul.hSMul ((u k : EuclideanSpace Real E) e) (u k)
    have xe : (x : EuclideanSpace Real E) e = s e := by
      simp [x, s, pow_two]
    have xn : norm (x : EuclideanSpace Real E)^2 = s e := by
      rw [<- Submodule.coe_norm, <- real_inner_self_eq_norm_sq, u.orthonormal.inner_sum]
      simp [s, pow_two]
    apply Exists.elim (LinearMap.mem_range.mp x.property)
    intro h hx
    rw [<- hx, flow_norm hw] at xn
    have val : s e = Real.sqrt (w e) * (h (a e) - h (b e)) := by
      rw [<- xe, <- hx]
      rfl
    have sq : s e * s e <= C * w e * s e := by
      calc s e * s e = w e * (h (a e) - h (b e))^2 := by
            rw [val, <- pow_two, mul_pow, Real.sq_sqrt (hw e)]
        _ <= w e * (C * energy a b w h) := mul_le_mul_of_nonneg_left (ctrl h _ _) (hw e)
        _ = C * w e * s e := by rw [xn]; ring
    have s0 : 0 <= s e := sum_nonneg fun _ _ => sq_nonneg _
    rcases s0.eq_or_lt with z | z
    . rw [<- z]
      exact mul_nonneg hc (hw e)
    . exact le_of_mul_le_mul_right sq z
  have total : univ.sum s = Module.finrank Real U := by
    rw [sum_comm]
    have unit (k) : (univ.sum fun e => ((u k : EuclideanSpace Real E) e)^2) = 1 := by
      have n := u.orthonormal.1 k
      rw [Submodule.coe_norm] at n
      have q := EuclideanSpace.norm_sq_eq (u k : EuclideanSpace Real E)
      rw [n] at q
      simpa using q.symm
    simp [unit]
  have bound := sum_le_sum (s := univ) fun e _ => edge e
  rw [total, <- mul_sum] at bound
  have d : (Fintype.card V : Real) <= Module.finrank Real U + 1 := by exact_mod_cast dim
  linarith only [bound, d]

/-- On a connected network with n >= 2 vertices, the resistance diameter times the total
conductance is at least n - 1. -/
theorem card_le_diameter [Nontrivial V] (hw : forall e, 0 <= w e) (conn : Connected a b w) :
    (Fintype.card V : Real) - 1 <= diameter a b w * univ.sum w :=
  have d := diameter_spec hw conn
  card_le_of_controls hw d.1.le ((d.2 _).mpr le_rfl)

/-- Half the flow p x P x y on each ordered pair. The energy with these weights is
(1/2) sum over x and y of p x P x y (h x - h y)^2, the Dirichlet form of a chain with
transition matrix P that is reversible with respect to p. -/
def half (p : V -> Real) (P : V -> V -> Real) : Prod V V -> Real := fun e => p e.1 * P e.1 e.2 / 2

/-- For a probability law p and a stochastic matrix P on n >= 2 states whose network is
connected, the resistance diameter is at least 2 (n - 1). -/
theorem chain_diameter [Nontrivial V] {P : V -> V -> Real} (hp : forall i, 0 <= p i)
    (hs : univ.sum p = 1) (hP : forall x y, 0 <= P x y) (row : forall x, univ.sum (P x) = 1)
    (conn : Connected Prod.fst Prod.snd (half p P)) :
    2 * ((Fintype.card V : Real) - 1) <= diameter Prod.fst Prod.snd (half p P) := by
  have total : univ.sum (half p P) = 1 / 2 := by
    simp only [half, <- sum_div, Fintype.sum_prod_type, <- mul_sum, row, mul_one, hs]
  have k := card_le_diameter (w := half p P)
    (fun e => div_nonneg (mul_nonneg (hp e.1) (hP e.1 e.2)) zero_le_two) conn
  rw [total] at k
  linarith only [k]

section Blocks
variable {m : Nat}

/-- Two blocks of m states. A step goes to each state of the same block with probability
(m - 1)/m^2 and to each state of the other block with probability 1/m^2. -/
def blocks (m : Nat) (x y : Prod Bool (Fin m)) : Real :=
  if x.1 = y.1 then ((m : Real) - 1) / (m : Real)^2 else 1 / (m : Real)^2

/-- The uniform law on the 2m states. -/
def even (m : Nat) (_ : Prod Bool (Fin m)) : Real := 1 / (2 * m)

theorem blocks_nonneg (hm : 0 < m) (x y : Prod Bool (Fin m)) : 0 <= blocks m x y := by
  have : (1 : Real) <= m := by exact_mod_cast hm
  unfold blocks
  split_ifs
  . exact div_nonneg (by linarith) (sq_nonneg _)
  . positivity

theorem blocks_symm (x y : Prod Bool (Fin m)) : blocks m x y = blocks m y x := by
  simp only [blocks, eq_comm]

theorem blocks_row (hm : 0 < m) (x : Prod Bool (Fin m)) : univ.sum (blocks m x) = 1 := by
  have : Not ((m : Real) = 0) := by exact_mod_cast hm.ne'
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases hx : x.1 <;> simp [blocks, hx] <;> field_simp <;> ring

theorem even_sum (hm : 0 < m) : univ.sum (even m) = 1 := by
  have : Not ((m : Real) = 0) := by exact_mod_cast hm.ne'
  simp [even]
  field_simp

private theorem double (f k : Fin m -> Real) (c : Real) :
    (univ.sum fun i => univ.sum fun j => c * (f i - k j)^2) =
      c * (m * (univ.sum fun i => f i^2) - 2 * univ.sum f * univ.sum k +
        m * (univ.sum fun i => k i^2)) := by
  simp only [<- mul_sum, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, <- sum_mul]

/-- The mean over one block. -/
private def avg (h : Prod Bool (Fin m) -> Real) (s : Bool) :=
  (univ.sum fun i => h (s, i)) / m

/-- The sum of squared deviations from the mean in one block. -/
private def dev (h : Prod Bool (Fin m) -> Real) (s : Bool) : Real :=
  univ.sum fun i => (h (s, i) - avg h s)^2

private theorem dev_eq (hm : 0 < m) (h : Prod Bool (Fin m) -> Real) (s : Bool) :
    dev h s = (univ.sum fun i => h (s, i)^2) - (univ.sum fun i => h (s, i))^2 / m := by
  have : Not ((m : Real) = 0) := by exact_mod_cast hm.ne'
  simp only [dev, avg, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, <- sum_mul, <- mul_sum]
  field_simp
  ring

private theorem blocks_energy (hm : 0 < m) (h : Prod Bool (Fin m) -> Real) :
    2 * m * energy Prod.fst Prod.snd (half (even m) (blocks m)) h =
      dev h true + dev h false + (avg h true - avg h false)^2 := by
  have : Not ((m : Real) = 0) := by exact_mod_cast hm.ne'
  rw [dev_eq hm, dev_eq hm]
  simp only [energy, half, even, blocks, avg, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_add_distrib, double, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false]
  field_simp
  ring

/-- The constant 3n, with n = 2m the number of states, controls every pair. -/
theorem blocks_controls (hm : 0 < m) :
    Controls Prod.fst Prod.snd (half (even m) (blocks m)) (3 * (2 * m)) := by
  intro h x y
  rw [mul_assoc, blocks_energy hm]
  have d0 (s : Bool) : 0 <= dev h s := sum_nonneg fun _ _ => sq_nonneg _
  have one (s : Bool) (i : Fin m) : (h (s, i) - avg h s)^2 <= dev h s :=
    single_le_sum (f := fun i => (h (s, i) - avg h s)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have same (s : Bool) (i j : Fin m) : (h (s, i) - h (s, j))^2 <= 3 * dev h s := by
    by_cases ne : i = j
    . rw [ne, sub_self, zero_pow two_ne_zero]
      linarith only [d0 s]
    have two : (h (s, i) - avg h s)^2 + (h (s, j) - avg h s)^2 <= dev h s := by
      rw [<- sum_pair (f := fun k => (h (s, k) - avg h s)^2) ne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    linarith only [two, d0 s, sq_nonneg (h (s, i) + h (s, j) - 2 * avg h s)]
  have cross (i j : Fin m) : (h (true, i) - h (false, j))^2 <=
      3 * (dev h true + dev h false + (avg h true - avg h false)^2) := by
    -- (x + y + z)^2 <= 3 (x^2 + y^2 + z^2)
    nlinarith only [one true i, one false j,
      sq_nonneg ((h (true, i) - avg h true) - (avg h true - avg h false)),
      sq_nonneg ((h (true, i) - avg h true) + (h (false, j) - avg h false)),
      sq_nonneg ((avg h true - avg h false) + (h (false, j) - avg h false))]
  have q := sq_nonneg (avg h true - avg h false)
  cases x with | mk s i =>
  cases y with | mk t j =>
  cases s <;> cases t
  . linarith only [same false i j, d0 true, q]
  . rw [sub_sq_comm]
    exact cross j i
  . exact cross i j
  . linarith only [same true i j, d0 false, q]

/-- Every Poincare constant of the two-block chain is at most 4/n, with n = 2m. -/
theorem blocks_poincare_le (hm : 0 < m)
    (gap : Poincare Prod.fst Prod.snd (half (even m) (blocks m)) (even m) g) :
    g <= 4 / (2 * m) := by
  have m0 : (0 : Real) < m := by exact_mod_cast hm
  -- Test potential: 1 on one block and -1 on the other.
  let h : Prod Bool (Fin m) -> Real := fun x => if x.1 then 1 else -1
  have t := gap h
  have e := blocks_energy hm h
  have mn : mean univ (even m) h = 0 := by
    simp [mean, even, h, Fintype.sum_prod_type]
  have v : variance univ (even m) h = 1 := by
    rw [variance, mn]
    simp [even, h]
    field_simp
  have r : dev h true + dev h false + (avg h true - avg h false)^2 = 4 := by
    simp [dev, avg, h, m0.ne']
    norm_num
  rw [v, mul_one] at t
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * (m : Real) by positivity)
  rw [show 2 * (m : Real) * (4 / (2 * m)) = 4 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left t (show 0 <= 2 * (m : Real) by positivity), e, r]

/-- A bound on the resistance diameter divided by the number n of states does not bound the
spectral gap below, even for symmetric chains with uniform law. For every g > 0 some two-block
chain has resistance diameter at most 3n while g is not a Poincare constant. -/
theorem resistance_not_enough (hg : 0 < g) : Exists fun m : Nat => 0 < m /\
    Connected Prod.fst Prod.snd (half (even m) (blocks m)) /\
    diameter Prod.fst Prod.snd (half (even m) (blocks m)) <=
      3 * Fintype.card (Prod Bool (Fin m)) /\
    Not (Poincare Prod.fst Prod.snd (half (even m) (blocks m)) (even m) g) := by
  apply Exists.elim (exists_nat_gt (2 / g))
  intro m big
  have m0 : (0 : Real) < m := (div_pos two_pos hg).trans big
  have hm : 0 < m := by exact_mod_cast m0
  have : Nonempty (Fin m) := Nonempty.intro (Fin.mk 0 hm)
  have hw (e : Prod (Prod Bool (Fin m)) (Prod Bool (Fin m))) : 0 <= half (even m) (blocks m) e :=
    div_nonneg (mul_nonneg (by unfold even; positivity) (blocks_nonneg hm _ _)) zero_le_two
  have conn := connected_of_controls hw (by positivity) (blocks_controls hm)
  refine Exists.intro m (And.intro hm (And.intro conn (And.intro ?_ ?_)))
  . have d := ((diameter_spec hw conn).2 _).mp (blocks_controls hm)
    simpa using d
  . intro gap
    have k := blocks_poincare_le hm gap
    have x := mul_lt_mul_of_pos_left big hg
    have y := mul_le_mul_of_nonneg_left k m0.le
    rw [show g * (2 / g) = 2 by field_simp] at x
    rw [show (m : Real) * (4 / (2 * m)) = 2 by field_simp; norm_num] at y
    linarith only [x, y]

end Blocks
end Discovery.Entropy
