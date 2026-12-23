import Discovery.Cell

/-! Exact resistance diameter on every finite Sierpiński gasket level.
Two different children communicate both through their common junction and
through the remaining child. The dual test uses weights 2 and 1.

What is proved, in plain words. On the level-n Sierpinski gasket graph with the renormalized energy
`GK.Gasket.graphEnergy u n` (see `Discovery.Gasket` in `Cell.lean` for the notation), any two
vertices v, z born by level n satisfy (u v - u z)^2 <= (2/3) graphEnergy u n, for every field u.
The constant 2/3 cannot be lowered: one harmonic field has energy 6 at every level and differs by
2 between two outer corners (4 = (2/3) 6). So 2/3 is the exact resistance diameter, the same at
every level. `limit_osc` carries the upper bound over to finite-energy fields on the union of the
finite levels.
* `Load` and `SideBound` are the two kinds of dual (test-vector) inequalities. `Load y L E` says
  2 t (3y - L) <= E + (14/3) t^2 for all real t, which is the same as (3y - L)^2 <= (14/3) E.
  `SideBound p q E` says (p - q)^2 <= (2/3) E in the same quadratic-in-t form.
* `weld`: two loads and one side bound combine, by adding the three inequalities with parameters
  t, -t, t, into (y - z)^2 <= (10/9)(A + B + C).
* `load_ab`, ..., `load_cb`: the dual radius estimate `radius` of `Cell.lean`, applied with the
  six ordered corner pairs. For `load_ab` the corner values are shifted by (2t/3, t/3, 0), and the
  resulting load compares 3 u(v) with 2a + b: the dual test with weights 2 and 1.
* `sides`: all three corner differences of a cell obey `SideBound` with the cost of the cell.
* `first_second`, `first_third`, `second_third`: two vertices in different children of w are
  welded through the junction the two children share (weights 2, 1) and through the third child.
* `base`, `cell_bound`: the case n = 0 is three squares; the induction on n splits into nine cases.
* `sharp_osc`, `extremal`, `extremal_energy`, `diameter_exact`, `limit_osc`: the global theorem,
  the extremal field (the harmonic extension of the corner values 1, -1, 0), its constant energy 6,
  the exact constant, and the passage to the limit.

Idea of the argument. A vertex v inside child 1 and a vertex z inside child 2 of the same cell w
(the cases in `cell_bound`) are linked through the junction the two children share and through the
third child. With r the value at the shared junction and p, q the values at the other two
junctions, the first two tests compare 3 u(v) with 2r + p and 3 u(z) with 2r + q (each is a dual
radius estimate inside one child). A third test, a side bound inside the third child, compares p
with q. Adding the three quadratic-in-t inequalities at t, -t, t cancels all three junction
values and leaves (u(v) - u(z))^2 <= (10/9)(sum of the three child costs).
The three child costs add up
to (3/5) of the cost of w (the recursion `cost_next`), which gives the factor 10/9 times
3/5 = 2/3.

Comparison with the literature. For unit edge resistances, [Creffield2021] (section "Resistance
scaling", equation (2)) gives the corner-to-corner resistance (2/3)(5/3)^(j-1) at level j,
with j = 1 the single triangle. Our level n = j - 1 has all conductances multiplied by (5/3)^n,
which divides resistances by that factor, so the corner resistance here is 2/3 at every level.
[CucuringuStrichartz2008] give, for distinct vertices x and y, the formula
1/R(x, y) = min {E(u) : u(x) = 0, u(y) = 1} (formula (1.1), page 319) and the energy scaling.
The corner calculation concerns one pair. The variational formula
applies to each pair separately. To control all pairs in the finite graph, `sharp_osc` uses the dual
tests above. The field in `extremal_energy` realizes the corner bound and
`diameter_exact` proves that 2/3 is the best constant at every level.

References
[Creffield2021] C. E. Creffield, "Fractals on a benchtop: Observing fractal dimension in a
  resistor network", The Physics Teacher 60 (2022), 410-413.
  doi:10.1119/5.0054306. See arXiv:2107.02322v1, "Resistance scaling",
  equation (2). https://arxiv.org/pdf/2107.02322v1
[CucuringuStrichartz2008] M. Cucuringu, R. S. Strichartz, "Infinitesimal resistance metrics on
  Sierpinski gasket type fractals", Analysis 28 (2008) 319-331, doi:10.1524/anly.2008.0917. -/
noncomputable section
namespace Discovery.Gasket
open GK.Gasket GK.EntropyMixing

/-- Dual inequality for a vertex value y against a boundary combination L, with cost E: for all
real t, 2 t (3y - L) <= E + (14/3) t^2. Equivalent to (3y - L)^2 <= (14/3) E, because a quadratic
in t that is nonnegative everywhere has nonpositive discriminant. -/
def Load (y L E : ℝ) : Prop := ∀ t : ℝ, 2*t*(3*y-L) ≤ E + (14/3:ℝ)*t^2

/-- Dual inequality for the difference of two boundary values with cost E: for all real t,
2 t (p - q) <= E + (2/3) t^2, equivalent to (p - q)^2 <= (2/3) E. -/
def SideBound (p q E : ℝ) : Prop := ∀ t : ℝ, 2*t*(p-q) ≤ E + (2/3:ℝ)*t^2

/-- Welding two loads through a side bound. Vertex y sees the corners (r twice, p once), vertex z
sees (r twice, q once), and the side bound compares p and q. Using t = 3 (y - z)/10 in
the three inequalities (at t, at -t, at t) the terms in r, p, q cancel and the sum is
6 t (y - z) <= A + B + C + 10 t^2, that is (9/10)(y - z)^2 <= A + B + C. -/
private theorem weld {y z r p q A B C : ℝ}
    (a : Load y (2*r+p) A) (b : Load z (2*r+q) B) (c : SideBound p q C) :
    (y-z)^2 ≤ (10/9:ℝ)*(A+B+C) := by
  let t := 3*(y-z)/10
  -- Add the three instances: the coefficient of t^2 is 14/3 + 14/3 + 2/3 = 10 and the left
  -- sides add to 2t((3y - 2r - p) - (3z - 2r - q) + (p - q)) = 6 t (y - z).
  have h : 6*t*(y-z) ≤ A+B+C+10*t^2 := by linarith only [a t,b (-t),c t]
  unfold t at h
  -- Substituting t = 3 (y - z)/10 turns this into (9/10)(y - z)^2 <= A + B + C.
  linarith only [h]

/-- Any two of the three boundary corner values of a cell differ by a `SideBound` with the cost of
the cell. From `side` (with t replaced by 5t/3) and the fact that the cost is at least the
boundary energy (`cost_ge`). -/
private theorem sides (u : Data) (n : ℕ) (w : Cell) :
    SideBound (boundary u w).a (boundary u w).b (cost u n w) ∧
    SideBound (boundary u w).a (boundary u w).c (cost u n w) ∧
    SideBound (boundary u w).b (boundary u w).c (cost u n w) := by
  -- With t' = 5t/3, the bound 2 t' (p - q) <= (5/3) E + (2/5) t'^2 of `side` becomes, after
  -- multiplying by 3/5, 2 t (p - q) <= E + (2/3) t^2, and E <= cost.
  refine ⟨?_,?_,?_⟩ <;> intro t <;>
    linarith only [(side (boundary u w) (5*t/3)).1,(side (boundary u w) (5*t/3)).2.1,
      (side (boundary u w) (5*t/3)).2.2,cost_ge u n w]

variable {n : ℕ} {w : Cell} {v z : Vertex}

/-- A vertex v in the level-n subdivision of w satisfies `Load` with L = 2 a + b, where a, b are
the boundary values at the first two corners of w, and the cost of w. This is `radius` with the
shift d = (2t/3, t/3, 0): the corner values are shifted by 2t/3 at a and t/3 at b, and the
resulting load compares 3 u(v) with 2a + b. -/
private theorem load_ab (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).a+(boundary u w).b) (cost u n w) := by
  intro t
  -- The compatibility products t * (2t/3), t * (t/3) and t * 0 are 2t^2/3, t^2/3 and 0, all
  -- nonnegative, each checked by `nlinarith` from t^2 >= 0.
  have h := radius u hv (t := t) (d := ⟨2*t/3,t/3,0⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  -- The shift increases the corner sum by t and changes the boundary energy by
  -- 2t(a - c) + (2/3) t^2. Moving the linear term 2t(a - c) to the left gives 2t(3u(v) - 2a - b).
  -- The coefficient of t^2 on the right is 2 (from `radius`) + 2/3 (energy change) + 2 (the term
  -- -2t^2 coming from the corner sum, moved across) = 14/3.
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

/-- As `load_ab`, with L = 2 a + c and shift d = (2t/3, 0, t/3). -/
private theorem load_ac (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).a+(boundary u w).c) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨2*t/3,0,t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

/-- As `load_ab`, with L = 2 b + a and shift d = (t/3, 2t/3, 0). -/
private theorem load_ba (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).b+(boundary u w).a) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨t/3,2*t/3,0⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

/-- As `load_ab`, with L = 2 b + c and shift d = (0, 2t/3, t/3). -/
private theorem load_bc (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).b+(boundary u w).c) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨0,2*t/3,t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

/-- As `load_ab`, with L = 2 c + a and shift d = (t/3, 0, 2t/3). -/
private theorem load_ca (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).c+(boundary u w).a) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨t/3,0,2*t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

/-- As `load_ab`, with L = 2 c + b and shift d = (0, t/3, 2t/3). -/
private theorem load_cb (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).c+(boundary u w).b) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨0,t/3,2*t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

/-- For v in the level-n subdivision of the first child of w and z in that of the second child,
the squared difference (u v - u z)^2 is at most (2/3) times the level-(n + 1) cost of w. The two
children share the junction opposite c of w
(r = mid.c); v is welded to it with weights 2 (on r) and 1 (on mid.b, the junction toward the
third child), z with weights 2 (on r) and 1 (on mid.a), and the third child supplies the side
bound between mid.b and mid.a. The three child costs add up to (3/5) of the parent's cost. -/
private theorem first_second (u : Data) (hv : inside n w.first v) (hz : inside n w.second z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u (n+1) w := by
  have h := weld (r := (mid u w).c) (p := (mid u w).b) (q := (mid u w).a)
    (load_bc u hv) (load_ac u hz) (sides u n w.third).1
  -- cost_{n+1}(w) = (5/3)(sum of the child costs), so (10/9)(sum) = (2/3) cost_{n+1}(w).
  rw [cost_next]
  linarith only [h]

/-- Vertices in the first and third children: the same welding through the junction they share
(opposite b, r = mid.b), with the side bound supplied by the second child. -/
private theorem first_third (u : Data) (hv : inside n w.first v) (hz : inside n w.third z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u (n+1) w := by
  have h := weld (r := (mid u w).b) (p := (mid u w).c) (q := (mid u w).a)
    (load_cb u hv) (load_ab u hz) (sides u n w.second).2.1
  rw [cost_next]
  linarith only [h]

/-- Vertices in the second and third children: the same welding through the junction they share
(opposite a, r = mid.a), with the side bound supplied by the first child. -/
private theorem second_third (u : Data) (hv : inside n w.second v) (hz : inside n w.third z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u (n+1) w := by
  have h := weld (r := (mid u w).a) (p := (mid u w).c) (q := (mid u w).b)
    (load_ca u hv) (load_ba u hz) (sides u n w.first).2.2
  rw [cost_next]
  linarith only [h]

/-- Level 0: both vertices are corners of the cell. For corner values a, b, c and E the sum of the
three squared side differences, (2/3) E - (a - b)^2 = (a + b - 2c)^2/3 >= 0; the other sides
follow by permuting the corners. -/
private theorem base (u : Data) (hv : inside 0 w v) (hz : inside 0 w z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u 0 w := by
  rw [inside] at hv hz
  -- The three squares witnessing the claim for the three pairs of corners.
  have a := sq_nonneg ((boundary u w).a+(boundary u w).b-2*(boundary u w).c)
  have b := sq_nonneg ((boundary u w).b+(boundary u w).c-2*(boundary u w).a)
  have c := sq_nonneg ((boundary u w).c+(boundary u w).a-2*(boundary u w).b)
  have d := cost_pos u 0 w
  simp only [cost,levelSum,pow_zero,one_mul,energy,boundary] at a b c d ⊢
  -- Nine cases for the pair of corners; equal corners give 0 <= cost, the others the squares.
  rcases hv with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;> linarith only [a,b,c,d]

/-- For any two vertices in the level-n subdivision of a cell, the squared difference of their
field values is at most (2/3) times the cost of that subdivision. Induction on n: level 0 is
`base`. At level n + 1 each vertex lies in one of the three children,
which gives nine cases. Two vertices in the same child follow from the induction hypothesis,
since the child's cost is at most (3/5) of the parent's. Two vertices in different children use
the welding lemmas above, with `sub_sq_comm` to swap the roles when needed. -/
theorem cell_bound (u : Data) (hv : inside n w v) (hz : inside n w z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u n w := by
  induction n generalizing w with
  | zero => exact base u hv hz
  | succ n ih =>
    rw [inside] at hv hz
    -- The three child costs are nonnegative.
    have p := cost_pos u n w.first
    have q := cost_pos u n w.second
    have r := cost_pos u n w.third
    rcases hv with a|a|a <;> rcases hz with b|b|b
    -- Same child (first, first): induction hypothesis; (2/3) c1 <= (10/9)(c1 + c2 + c3).
    · rw [cost_next]; linarith only [p,q,r,ih a b]
    · exact first_second u a b
    · exact first_third u a b
    · rw [sub_sq_comm]; exact first_second u b a
    · rw [cost_next]; linarith only [p,q,r,ih a b]
    · exact second_third u a b
    · rw [sub_sq_comm]; exact first_third u b a
    · rw [sub_sq_comm]; exact second_third u b a
    · rw [cost_next]; linarith only [p,q,r,ih a b]

/-- The sharp oscillation bound on the whole level-n graph: any two vertices born by level n
satisfy (u v - u z)^2 <= (2/3) graphEnergy u n. `root_cover` places both inside the root cell. -/
theorem sharp_osc (u : Data) (n : ℕ) {v z : Vertex} (hv : birth v ≤ n) (hz : birth z ≤ n) :
    (u v-u z)^2 ≤ (2/3:ℝ)*graphEnergy u n :=
  cell_bound u (root_cover hv) (root_cover hz)

/-- One and the same harmonic field witnesses all levels. It is the harmonic extension of the
outer corner values 1, -1, 0. -/
def extremal : Data := extension ⟨1,-1,0⟩

/-- The extremal field has energy 6 at every level n: a harmonic field has constant energy
(`GK.Gasket.IsHarmonic.energy_constant`), equal to the energy of its outer boundary, which is
(1+1)^2 + (-1-0)^2 + (0-1)^2 = 6. -/
theorem extremal_energy (n : ℕ) : graphEnergy extremal n = 6 := by
  unfold extremal
  rw [(extension_harmonic _).energy_constant, boundary_extension]
  norm_num [targets,energy]

/-- Exact constant. For every n and real R, the inequality (u v - u z)^2 <= R graphEnergy u n
holds for all fields and all vertices born by level n iff 2/3 <= R. The "if" direction is
`sharp_osc`. For "only if", test with the extremal field at the outer corners a and b, which gives
4 <= 6 R. -/
theorem diameter_exact (n : ℕ) (R : ℝ) :
    (∀ (u : Data) (v z : Vertex), birth v ≤ n → birth z ≤ n →
      (u v-u z)^2 ≤ R*graphEnergy u n) ↔ 2/3 ≤ R := by
  constructor
  · intro h
    -- The outer corners are born at level 0, so the hypothesis applies at every n.
    have a := h extremal (.outer .a) (.outer .b) (Nat.zero_le _) (Nat.zero_le _)
    rw [extremal_energy] at a
    change ((1:ℝ) - -1)^2 ≤ R*6 at a
    linarith
  · intro h u i j hi hj
    -- (2/3) E <= R E because E >= 0 (the energy is a cost, hence nonnegative).
    exact (sharp_osc u n hi hj).trans (mul_le_mul_of_nonneg_right h (cost_pos u n .root))

/-- The upper bound carries over to the union of the finite levels for fields of finite Dirichlet
energy. For two vertices, take N the larger birth level: the level-N bound applies and its energy
is at most `dirichlet u`. The harmonic field `extremal` has supremum energy 6 and corner
difference 2, so it also attains the bound on the union. -/
theorem limit_osc {u : Data} (hu : FiniteEnergy u) (v z : Vertex) :
    (u v-u z)^2 ≤ (2/3:ℝ)*dirichlet u :=
  (sharp_osc u (max (birth v) (birth z)) (le_max_left _ _) (le_max_right _ _)).trans
    (mul_le_mul_of_nonneg_left (hu.le _) (by norm_num))
end Discovery.Gasket
