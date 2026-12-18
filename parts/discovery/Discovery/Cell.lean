import GKResearchLab.EntropyMixing

/-! Local energy and a sharp radius inequality on the gasket.
A translated boundary is a bookkeeping device for the harmonic extension.
Its cost changes only by the difference of the boundary energies.

What is proved, in plain words. The setting is the Sierpinski gasket graphs of
`GK.Gasket`: a cell w is a triangle with three corner values (`boundary u w`), and its
level-n subdivision has 3^n small triangles. Notation: E(x) = (x.a - x.b)^2 + (x.b - x.c)^2 +
(x.c - x.a)^2 is the energy of three corner values, and `cost u n w` is (5/3)^n times the
sum of E over the 3^n small triangles of w: the renormalized energy of the field u on the
level-n graph inside w (5/3 is the reciprocal of the standard renormalization factor 3/5).
* `inside`, `corners`, `lift_inside`, `root_cover`: bookkeeping showing which vertices
  belong to the level-n subdivision of a cell, and that every vertex born by level n lies
  in the level-n graph of the root.
* `cost_next`, `cost_ge`: the cost obeys a recursion over the three children, and refining
  never lowers it: E(boundary u w) <= cost u n w. The reason is the exact decomposition
  `GK.Gasket.decomposition`: the child energies add up to (3/5) E(parent) plus a nonnegative
  defect.
* `shiftCost`, `shift_next`: `shiftCost` adds to the cost the change in boundary energy from
  boundary u w to boundary u w + d. `shift_next` distributes that change among the children by
  extending d harmonically to the junctions (`left`, `middle`, `right`), which preserves the
  defect (`add_defect`).
* `side`: a one-edge bound 2 t (x.a - x.b) <= (5/3) E(x) + (2/5) t^2, and its two siblings.
* `radius`: for a vertex v of the level-n subdivision of w and a shift d with
  t*d.a, t*d.b, t*d.c nonnegative (`Compatible`), 2 t (3 u(v) - total(boundary w + d)) <= shiftCost u n w d
  + 2 t^2. This is the dual (test-vector) estimate used by `Discovery.Diameter`. For example,
  with zero shift write A = 3 u(v) - total(boundary u w): the inequality holds for every real
  t, and t = A/2 gives A^2 <= 2 cost u n w, a pointwise estimate on differences of values.

Idea of the argument for `radius`. Induct on n. At n = 0 the vertex is a corner;
write the translated corner values as r, s, q with r = u(v) + d_v. The slack is
(r-s-t)^2 + (r-q-t)^2 + (s-q)^2 + 6 t d_v, nonnegative because of the compatibility condition
on d. Otherwise v lies in one child; apply the induction
hypothesis there with parameter 3t/5 and the harmonic shift of d; multiplying that
inequality by 5/3 puts its shifted cost on the parent's scale and restores the coefficient
2t on the left. Then bound the change from the child corner sum to the parent corner sum
by two edge terms with `side`, using the other two children. The numbers
work: the coefficient of t^2 is (5/3) * 2 * (3/5)^2 + 2 * (2/5) = 6/5 + 4/5 = 2, and the
energy terms recombine into (5/3) times the children's costs, which is `shift_next`.

Comparison with the literature. Harmonic subdivision multiplies the unscaled sum of triangle
energies by 3/5, so the renormalization multiplier is 5/3. [CucuringuStrichartz2008] give the
resistance factor r_i = 3/5 for the standard energy on the gasket ("all r_i = 3/5", page 320)
and, for distinct points x, y, the resistance metric through 1/R(x, y) = min {E(u) : u(x) = 0,
u(y) = 1} (Section 1, formula (1.1), page 319). The cited section gives the resistance
definition and the energy scaling. We found no statement of the radius estimate, of the
shifted-cost recursion or of the exact resistance diameter in the sources consulted, and no
published proof of the radius estimate was read, so no route comparison is made.

References
[CucuringuStrichartz2008] M. Cucuringu, R. S. Strichartz, "Infinitesimal resistance metrics
  on Sierpinski gasket type fractals", Analysis 28 (2008) 319-331, doi:10.1524/anly.2008.0917. -/
noncomputable section
namespace Discovery.Gasket
open GK.Gasket GK.EntropyMixing

/-- Vertex v belongs to the level-n subdivision of cell w. At level 0 it is one of the three
corners of w; at level n + 1 it belongs to the level-n subdivision of one of the three
children. -/
def inside : ℕ → Cell → Vertex → Prop
  | 0, w, v => v = (vertices w).a ∨ v = (vertices w).b ∨ v = (vertices w).c
  | n+1, w, v => inside n w.first v ∨ inside n w.second v ∨ inside n w.third v

/-- The three corners of a cell lie in its level-n subdivision for every n. -/
theorem corners (n : ℕ) (w : Cell) :
    inside n w (vertices w).a ∧ inside n w (vertices w).b ∧ inside n w (vertices w).c := by
  induction n generalizing w with
  | zero => simp [inside]
  | succ n ih =>
    -- Each corner of w is a corner of one child: a of the first, b of the second, c of the
    -- third. By the induction hypothesis it is inside that child at level n.
    simp only [inside]
    exact ⟨.inl (ih w.first).1,.inr (.inl (ih w.second).2.1),.inr (.inr (ih w.third).2.2)⟩

/-- A vertex inside cell w at level n is inside the root at level n + depth w: the cell w is
reached from the root by depth w subdivisions, each adding one level. -/
theorem lift_inside {n : ℕ} {w : Cell} {v : Vertex} (h : inside n w v) :
    inside (n+depth w) .root v := by
  -- Induct on the address of w. A vertex inside a child at level n is inside the parent at
  -- level n + 1, and the depth count n + (depth w + 1) = (n + 1) + depth w.
  induction w generalizing n with
  | root => exact h
  | first w ih =>
    rw [depth,show n+(depth w+1) = (n+1)+depth w by omega]
    exact ih (by rw [inside]; exact .inl h)
  | second w ih =>
    rw [depth,show n+(depth w+1) = (n+1)+depth w by omega]
    exact ih (by rw [inside]; exact .inr (.inl h))
  | third w ih =>
    rw [depth,show n+(depth w+1) = (n+1)+depth w by omega]
    exact ih (by rw [inside]; exact .inr (.inr h))

/-- Every vertex born by level n lies in the level-n subdivision of the root. Outer corners
are corners of the root. A junction of cell w (born at level depth w + 1 <= n) is a corner of
the first or second child of w, so it is inside w at level n - depth w, and `lift_inside`
brings that to the root. -/
theorem root_cover {n : ℕ} {v : Vertex} (h : birth v ≤ n) : inside n .root v := by
  cases v with
  | outer i =>
    cases i
    · exact (corners n .root).1
    · exact (corners n .root).2.1
    · exact (corners n .root).2.2
  -- A junction of cell w is born at level depth w + 1 <= n; write n = k + 1 + depth w.
  | junction w i =>
    change depth w + 1 ≤ n at h
    let k := n - (depth w+1)
    have en : n = k+1+depth w := by unfold k; omega
    -- Lift from w to the root, then say the junction is a corner of a child of w:
    -- opposite a: corner c of the second child; opposite b: corner c of the first child;
    -- opposite c: corner b of the first child.
    rw [en]
    apply lift_inside
    rw [inside]
    cases i
    · exact .inr (.inl (corners k w.second).2.2)
    · exact .inl (corners k w.first).2.2
    · exact .inl (corners k w.first).2.1

/-- The renormalized Dirichlet energy of u on the level-n subdivision of cell w:
(5/3)^n times the sum over the 3^n small triangles of the energy of their corner values. -/
def cost (u : Data) (n : ℕ) (w : Cell) : ℝ :=
  (5/3:ℝ)^n * levelSum (fun k => energy (boundary u k)) n w

/-- The cost recursion: one more level multiplies by 5/3 and sums the three children's costs.
The proof expands `cost` and `levelSum` and rearranges powers of 5/3. -/
theorem cost_next (u : Data) (n : ℕ) (w : Cell) :
    cost u (n+1) w = (5/3:ℝ)*(cost u n w.first + cost u n w.second + cost u n w.third) := by
  simp only [cost,levelSum,pow_succ]
  ring

/-- Refining never lowers the renormalized energy: E(boundary u w) <= cost u n w for all n.
Induction on n. By `GK.Gasket.decomposition` the three children's corner energies sum to
(3/5) E(parent) plus a nonnegative defect, so (5/3) times their sum is at least E(parent). -/
theorem cost_ge (u : Data) (n : ℕ) (w : Cell) : energy (boundary u w) ≤ cost u n w := by
  induction n generalizing w with
  | zero => simp [cost,levelSum]
  | succ n ih =>
    rw [cost_next]
    -- The children's corner energies sum to at least (3/5) E(w): they are `refined` of the
    -- parent boundary and the junction values, and refinement adds a nonnegative defect.
    have h : (3/5:ℝ)*energy (boundary u w) ≤ energy (boundary u w.first) +
        energy (boundary u w.second) + energy (boundary u w.third) := by
      change _ ≤ refined (boundary u w) (mid u w)
      rw [decomposition]
      exact le_add_of_nonneg_right (defect_nonneg _ _)
    -- cost_{n+1}(w) = (5/3)(sum of children costs) >= (5/3)(sum of children energies)
    -- >= (5/3)(3/5) E(w), using the induction hypothesis on each child.
    linarith only [h,ih w.first,ih w.second,ih w.third]

/-- The cost is nonnegative (it is at least a Dirichlet energy, `cost_ge`). -/
theorem cost_pos (u : Data) (n : ℕ) (w : Cell) : 0 ≤ cost u n w :=
  (GK.Gasket.energy_nonneg _).trans (cost_ge u n w)

/-- Componentwise sum of two triples of values (translation of a boundary). -/
def plus (x d : Values) : Values := ⟨x.a+d.a,x.b+d.b,x.c+d.c⟩
/-- The sum of the three corner values. -/
def total (x : Values) : ℝ := x.a+x.b+x.c
/-- `shiftCost` replaces the original boundary energy in the cost of cell w by the energy of the
shifted boundary boundary u w + d: the cost of u, minus the energy of boundary u w, plus the
energy of boundary u w + d. It does not move the interior values; in the recursion
(`shift_next`) the shift d is extended harmonically to the junctions and the resulting
corner shifts are passed to the children. -/
def shiftCost (u : Data) (n : ℕ) (w : Cell) (d : Values) : ℝ :=
  cost u n w - energy (boundary u w) + energy (plus (boundary u w) d)

/-- The shift passed to the first child: its corners are a, and the harmonic extension's c and b
values of d (the junctions opposite c and b). -/
def left (d : Values) : Values := ⟨d.a,(harmonic d).c,(harmonic d).b⟩
/-- The shift passed to the second child: harmonic c, then b, then harmonic a of d. -/
def middle (d : Values) : Values := ⟨(harmonic d).c,d.b,(harmonic d).a⟩
/-- The shift passed to the third child: harmonic b, harmonic a, then c of d. -/
def right (d : Values) : Values := ⟨(harmonic d).b,(harmonic d).a,d.c⟩

/-- The energy of the translated boundary is at most the shifted cost, because the cost
is at least the energy of the true boundary (`cost_ge`). -/
theorem shift_ge (u : Data) (n : ℕ) (w : Cell) (d : Values) :
    energy (plus (boundary u w) d) ≤ shiftCost u n w d :=
  le_add_of_nonneg_left (sub_nonneg.mpr (cost_ge u n w))

/-- Translating the boundary by d and the junction values by the harmonic extension of d
leaves the defect unchanged: the difference between junction values and the harmonic
extension of the boundary is the same, since `harmonic` is linear. -/
private theorem add_defect (x y d : Values) :
    defect (plus x d) (plus y (harmonic d)) = defect x y := by
  have eq : diff (plus y (harmonic d)) (harmonic (plus x d)) = diff y (harmonic x) := by
    ext <;> simp only [diff,plus,harmonic] <;> ring
  unfold defect
  rw [eq]

set_option maxHeartbeats 800000 in
/-- The shifted cost obeys the same recursion as the cost, with the shift handed to the
children as (left d, middle d, right d). Proof: the children's boundary energies sum to
(3/5) E(parent) + defect, and the same for the translated boundaries with the same defect
(`add_defect`), so the defects cancel in the difference defining `shiftCost`. -/
theorem shift_next (u : Data) (n : ℕ) (w : Cell) (d : Values) :
    shiftCost u (n+1) w d = (5/3:ℝ)*(shiftCost u n w.first (left d) +
      shiftCost u n w.second (middle d) + shiftCost u n w.third (right d)) := by
  -- Unshifted: children's energies = (3/5) E(parent) + defect (`decomposition`).
  have dec : energy (boundary u w.first) + energy (boundary u w.second) +
      energy (boundary u w.third) = (3/5:ℝ)*energy (boundary u w) +
        defect (boundary u w) (mid u w) := decomposition (boundary u w) (mid u w)
  -- Shifted: the same identity for the translated boundaries, with the same defect.
  have shifted : energy (plus (boundary u w.first) (left d)) +
      energy (plus (boundary u w.second) (middle d)) +
      energy (plus (boundary u w.third) (right d)) =
      (3/5:ℝ)*energy (plus (boundary u w) d) + defect (boundary u w) (mid u w) := by
    change refined (plus (boundary u w) d) (plus (mid u w) (harmonic d)) = _
    rw [decomposition,add_defect]
  -- `cost_next` expands the parent cost into the three child costs. Subtracting the two
  -- boundary-energy identities cancels the defects, leaving a linear equality.
  unfold shiftCost
  rw [cost_next]
  linarith only [dec,shifted]

/-- Any side can be bounded against the three-edge energy. For values x and any real t:
2 t (x.a - x.b) <= (5/3) E(x) + (2/5) t^2, and likewise for the pairs (a, c) and (b, c).
Reason: with u = x.a - x.b and v = x.a + x.b - 2 x.c, E(x) = (3/2) u^2 + (1/2) v^2, and
2 t u <= (5/2) u^2 + (2/5) t^2 because (5 u - 2 t)^2 >= 0. -/
theorem side (x : Values) (t : ℝ) :
    2*t*(x.a-x.b) ≤ (5/3:ℝ)*energy x + (2/5:ℝ)*t^2 ∧
    2*t*(x.a-x.c) ≤ (5/3:ℝ)*energy x + (2/5:ℝ)*t^2 ∧
    2*t*(x.b-x.c) ≤ (5/3:ℝ)*energy x + (2/5:ℝ)*t^2 := by
  unfold energy
  refine ⟨?_,?_,?_⟩
  -- With u the chosen corner difference and v the sum of those two corners minus twice the
  -- third, E = (3/2)u^2 + (1/2)v^2 and the slack of the bound is (5u - 2t)^2/10 + 5v^2/6.
  · linarith only [sq_nonneg (5*(x.a-x.b)-2*t),sq_nonneg (x.a+x.b-2*x.c)]
  · linarith only [sq_nonneg (5*(x.a-x.c)-2*t),sq_nonneg (x.a+x.c-2*x.b)]
  · linarith only [sq_nonneg (5*(x.b-x.c)-2*t),sq_nonneg (x.b+x.c-2*x.a)]

/-- A boundary shift d is compatible with t when each of t * d.a, t * d.b and t * d.c is
nonnegative. -/
def Compatible (t : ℝ) (d : Values) := 0 ≤ t*d.a ∧ 0 ≤ t*d.b ∧ 0 ≤ t*d.c

/-- Compatibility passes to the children with t replaced by 3t/5. Every entry of the three
child shifts is d.a, d.b, d.c or a harmonic value, that is a combination of the entries of d
with nonnegative weights 1/5, 2/5, 2/5, so multiplying by 3t/5 keeps the sign. -/
private theorem propagate {d : Values} {t : ℝ} (h : Compatible t d) :
    Compatible (3*t/5) (left d) ∧ Compatible (3*t/5) (middle d) ∧
      Compatible (3*t/5) (right d) := by
  obtain ⟨a,b,c⟩ := h
  simp only [Compatible,left,middle,right,harmonic]
  -- Split into the nine sign conditions; each is a nonnegative combination of t d.a, t d.b, t d.c.
  repeat' apply And.intro
  all_goals linarith only [a,b,c]

set_option maxHeartbeats 800000 in
/-- Dual radius estimate after any compatible harmonic boundary shift. For a vertex v inside
the level-n subdivision of w, t real and d with t*d.a, t*d.b, t*d.c all nonnegative:
2 t (3 u(v) - total(boundary w + d)) <= shiftCost u n w d + 2 t^2.
Induct on n; the children carry 3t/5 and the harmonic shifts, and `side` handles the other two
children (the coefficient of t^2 is (5/3) * 2 * (3/5)^2 + 2 * (2/5) = 6/5 + 4/5 = 2). -/
theorem radius (u : Data) {n : ℕ} {w : Cell} {v : Vertex} (hv : inside n w v)
    {t : ℝ} {d : Values} (hd : Compatible t d) :
    2*t*(3*u v-total (plus (boundary u w) d)) ≤ shiftCost u n w d + 2*t^2 := by
  induction n generalizing w d t with
  | zero =>
    -- Level 0: the cost is the energy of the boundary, so shiftCost = E(boundary + d).
    have eq : shiftCost u 0 w d = energy (plus (boundary u w) d) := by
      simp [shiftCost,cost,levelSum]
    rw [eq]
    -- x = the translated corner values. We bound 2 t (3 u(v) - total x) using the energy of x.
    let x := plus (boundary u w) d
    -- For any three numbers: 2 t (2r - s - q) <= (r-s)^2 + (s-q)^2 + (q-r)^2 + 2 t^2.
    -- This is (r-s-t)^2 + (r-q-t)^2 + (s-q)^2 >= 0 expanded.
    have sum : ∀ r s q : ℝ, 2*t*(2*r-s-q) ≤
        (r-s)^2+(s-q)^2+(q-r)^2+2*t^2 := by
      intro r s q
      linarith only [sq_nonneg (r-s-t),sq_nonneg (r-q-t),sq_nonneg (s-q)]
    have a := sum x.a x.b x.c
    have b := sum x.b x.c x.a
    have c := sum x.c x.a x.b
    -- The sign hypotheses t d_i >= 0. Since x = u + d, 3 u(v) - total x = 2 x_v - x_s - x_q - 3 d_v,
    -- so the extra term -6 t d_v is nonpositive.
    obtain ⟨pa,pb,pc⟩ := hd
    simp only [energy,total]
    simp only [x,plus,boundary] at a b c ⊢
    rw [inside] at hv
    -- v is one of the three corners; in each case combine the matching instance of `sum` with
    -- the sign condition.
    rcases hv with rfl|rfl|rfl <;> linarith only [a,b,c,pa,pb,pc]
  | succ n ih =>
    -- Inductive step. The shifts passed to the three children are compatible with 3t/5.
    -- A, B, C are the translated boundaries of the first, second and third child.
    obtain ⟨hA,hB,hC⟩ := propagate hd
    let A := plus (boundary u w.first) (left d)
    let B := plus (boundary u w.second) (middle d)
    let C := plus (boundary u w.third) (right d)
    -- Each child's translated boundary energy is at most its shifted cost (`shift_ge`).
    have eA := shift_ge u n w.first (left d)
    have eB := shift_ge u n w.second (middle d)
    have eC := shift_ge u n w.third (right d)
    -- Rewrite the right side as (5/3) times the sum of the children's shifted costs, plus 2 t^2.
    rw [shift_next]
    rw [inside] at hv
    rcases hv with h|h|h
    -- v in the first child: the induction hypothesis for A at 3t/5; the corner totals differ
    -- by two edge terms (B.a - B.b) + (C.a - C.c), each bounded by `side` at t and the
    -- shifted costs of B and C.
    · have diff : total A-total (plus (boundary u w) d) = B.a-B.b+(C.a-C.c) := by
        simp only [A,B,C,total,plus,boundary_first,boundary_second,boundary_third,left,middle,right]
        ring
      have k := ih h hA
      change 2*(3*t/5)*(3*u v-total A) ≤ _ at k
      change energy B ≤ _ at eB
      change energy C ≤ _ at eC
      linarith only [k,(side B t).1,(side C t).2.1,eB,eC,congrArg (fun z => t*z) diff]
    -- v in the second child: the change in total is (A.b - A.a) + (C.b - C.c). Apply `side`
    -- at -t for the A edge and at t for the C edge.
    · have diff : total B-total (plus (boundary u w) d) = A.b-A.a+(C.b-C.c) := by
        simp only [A,B,C,total,plus,boundary_first,boundary_second,boundary_third,left,middle,right]
        ring
      have k := ih h hB
      change 2*(3*t/5)*(3*u v-total B) ≤ _ at k
      change energy A ≤ _ at eA
      change energy C ≤ _ at eC
      linarith only [k,(side A (-t)).1,(side C t).2.2,eA,eC,congrArg (fun z => t*z) diff]
    -- v in the third child: the change is (A.c - A.a) + (B.c - B.b); both edge differences
    -- are reversed, so apply `side` at -t for each.
    · have diff : total C-total (plus (boundary u w) d) = A.c-A.a+(B.c-B.b) := by
        simp only [A,B,C,total,plus,boundary_first,boundary_second,boundary_third,left,middle,right]
        ring
      have k := ih h hC
      change 2*(3*t/5)*(3*u v-total C) ≤ _ at k
      change energy A ≤ _ at eA
      change energy B ≤ _ at eB
      linarith only [k,(side A (-t)).2.1,(side B (-t)).2.2,eA,eB,congrArg (fun z => t*z) diff]
end Discovery.Gasket
