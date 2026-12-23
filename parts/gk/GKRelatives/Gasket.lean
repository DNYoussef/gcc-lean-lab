import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet energy on the Sierpiński gasket graphs

Each cell has three child cells and introduces exactly three new junctions.
A junction is indexed by its parent cell and the opposite corner. The same
vertex occurs in both incident children. A single field on this countable
vertex set therefore restricts compatibly to every graph approximation.

An edge contributes the square of its endpoint difference, counted once.
The graph Laplacian here is the sum of neighbor values minus degree times
the central value. Its normalization is independent of the energy scaling.

Prescribe the three outer values. What should the new junctions read?
Opposite a, give a weight 1/5 and each of b and c weight 2/5. Cycle
the labels for the other junctions. Section 2 and Figure 2 of [Cao2020]
give this minimizing rule and iterate it on cells. Their displayed sum
runs over unequal indices i and j. Counting ordered pairs would double
our energy, leaving the minimizer and the scaling ratio unchanged.

Here the key identity is `decomposition`. With the boundary held fixed,
the three child energies together give 3/5 of the old energy plus a
penalty for deviations from the rule. This penalty detects even a common
shift of all three junctions. Multiplying by 5/3 per level compensates
for the loss, so each deviation makes a permanent contribution.

We work on the union of graph vertices. Bounded renormalized energy gives
a real limit. It equals the outer energy precisely for the recursively
defined extension. We also bound differences along small edges. We do
not construct a continuous function on the full planar gasket here.

## References
[Cao2020] S. Cao, S. Li, R. S. Strichartz and P. Talwai, "A trace theorem
for Sobolev spaces on the Sierpinski gasket", Communications on Pure and
Applied Analysis 19 (2020), 3901-3916, doi:10.3934/cpaa.2020159.
-/

noncomputable section
open Filter Set Topology
namespace GK.Gasket

/-! ## Local variational calculus -/

/-- Three labelled positions keep the same corner order for vertices, values and fluxes. -/
@[ext] structure Tri (α : Type) where
  a : α
  b : α
  c : α

/-- A real reading at each of the three labelled positions. -/
abbrev Values := Tri ℝ

/-- One triangle's unrenormalized Dirichlet energy. -/
def energy (x : Values) : ℝ :=
  (x.a - x.b)^2 + (x.b - x.c)^2 + (x.c - x.a)^2

/-- Each edge contributes a nonnegative square, so their sum is nonnegative. -/
theorem energy_nonneg (x : Values) : 0 ≤ energy x := by unfold energy; positivity

/-- Zero energy means all three readings agree. No positive square can be cancelled by another edge. -/
theorem energy_eq_zero (x : Values) : energy x = 0 ↔ x.a = x.b ∧ x.b = x.c := by
  unfold energy
  constructor
  · intro h
    -- Both displayed differences must have zero square because the remaining squares are nonnegative.
    constructor <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
      linarith [sq_nonneg (x.a-x.b), sq_nonneg (x.b-x.c), sq_nonneg (x.c-x.a)]
  -- Conversely equal readings make every difference zero.
  · rintro ⟨h,k⟩
    simp [h,k]

/-- New values opposite a, b, c, respectively, under harmonic extension. -/
def harmonic (x : Values) : Values :=
  ⟨(x.a + 2*x.b + 2*x.c)/5, (2*x.a + x.b + 2*x.c)/5, (2*x.a + 2*x.b + x.c)/5⟩

/-- Sum the three child energies using x at the old corners and y at the junctions. The first child
keeps corner a and touches the junctions opposite c and b. -/
def refined (x y : Values) : ℝ :=
  energy ⟨x.a, y.c, y.b⟩ + energy ⟨y.c, x.b, y.a⟩ + energy ⟨y.b, y.a, x.c⟩

/-- Pair matching components and add. Pairing a triple with itself gives its squared length. -/
def dot (x y : Values) := x.a*y.a + x.b*y.b + x.c*y.c

/-- Subtract component by component to measure deviations from proposed junction values. -/
def diff (x y : Values) : Values := ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩

/-- The all-zero triple represents the displacement at the three outer corners when their readings are
held fixed. -/
def zeroValues : Values := ⟨0,0,0⟩

/-- Energy penalty for prescribing y at the three junctions. -/
def defect (x y : Values) :=
  let d := diff y (harmonic x)
  energy d + 2 * dot d d

/-- The penalty is the sum of an energy and twice a squared length, both nonnegative. -/
theorem defect_nonneg (x y : Values) : 0 ≤ defect x y := by
  let d := diff y (harmonic x)
  -- Write the self-pairing as three squares. Each is nonnegative.
  have h : 0 ≤ dot d d := by
    simp only [dot, ← sq]
    positivity
  -- The remaining energy term cannot decrease the total.
  exact add_nonneg (energy_nonneg d) (mul_nonneg (by norm_num) h)

/-- Only the prescribed harmonic triple has zero penalty. The squared length forces even a constant
deviation to vanish. -/
theorem defect_zero (x y : Values) : defect x y = 0 ↔ y = harmonic x := by
  constructor
  · let d := diff y (harmonic x)
    intro h
    -- Expose the three deviation squares while keeping the nonnegative energy together.
    change energy d + 2 * dot d d = 0 at h
    simp only [dot, ← sq] at h
    -- Isolate each square in turn. Twice that square is at most zero, so the deviation vanishes.
    have ha : d.a = 0 := by
      apply sq_eq_zero_iff.mp
      linarith [energy_nonneg d, sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]
    have hb : d.b = 0 := by
      apply sq_eq_zero_iff.mp
      linarith [energy_nonneg d, sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]
    have hc : d.c = 0 := by
      apply sq_eq_zero_iff.mp
      linarith [energy_nonneg d, sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]
    -- All three zero differences together identify the junction triple.
    exact Tri.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb) (sub_eq_zero.mp hc)
  -- Conversely the prescribed choice leaves only zeros in the penalty.
  · rintro rfl
    simp [defect, diff, dot, energy]

/-- Exact loss formula. The harmonic part retains 3/5 of the initial energy. -/
theorem decomposition (x y : Values) :
    refined x y = (3/5) * energy x + defect x y := by
  -- Write y as the harmonic triple plus a deviation. Each harmonic junction equals its four
  -- neighbors' average, so all terms linear in the deviations cancel. The quadratic penalty remains
  -- for arbitrary y.
  unfold refined defect
  dsimp [energy, diff, dot, harmonic]
  ring

/-- The harmonic choice removes the whole penalty, leaving three fifths of the boundary energy. -/
@[simp] theorem harmonic_energy (x : Values) :
    refined x (harmonic x) = (3/5) * energy x := by
  rw [decomposition, (defect_zero x _).mpr rfl, add_zero]

/-- For fixed outer readings every other choice adds a nonnegative penalty. -/
theorem harmonic_min (x y : Values) : refined x (harmonic x) ≤ refined x y := by
  rw [harmonic_energy, decomposition]
  exact le_add_of_nonneg_right (defect_nonneg x y)

/-- Tying the harmonic energy forces zero penalty, hence equality at every junction, and conversely. -/
theorem harmonic_unique (x y : Values) :
    refined x y = refined x (harmonic x) ↔ y = harmonic x := by
  rw [harmonic_energy, decomposition, add_eq_left, defect_zero]

/-! ## First variation and boundary flux -/

/-- Graph Laplacian at the new interior junctions. -/
def laplacian (x y : Values) : Values :=
  ⟨x.b+x.c+y.b+y.c-4*y.a, x.a+x.c+y.a+y.c-4*y.b, x.a+x.b+y.a+y.b-4*y.c⟩

/-- Outward flux at the old vertices of a refined triangle. -/
def flux (x y : Values) : Values :=
  ⟨2*x.a-y.b-y.c, 2*x.b-y.a-y.c, 2*x.c-y.a-y.b⟩

/-- At each old corner before subdivision, sum its two differences from the other corners. -/
def coarseFlux (x : Values) : Values :=
  ⟨2*x.a-x.b-x.c, 2*x.b-x.a-x.c, 2*x.c-x.a-x.b⟩

/-- Collect the squared edge differences by vertex. The boundary contributes outward flux and the
interior contributes the negative Laplacian, each paired with its values. -/
theorem green (x y : Values) :
    refined x y = dot x (flux x y) - dot y (laplacian x y) := by
  dsimp [refined, energy, dot, flux, laplacian]
  ring

/-- The Dirichlet-to-Neumann map is restored by the same 5/3 factor. -/
theorem flux_renormalization (x : Values) :
    let z := flux x (harmonic x)
    (⟨5/3*z.a, 5/3*z.b, 5/3*z.c⟩ : Values) = coarseFlux x := by
  dsimp [flux, harmonic, coarseFlux]
  apply Tri.ext <;> dsimp <;> ring

/-- The three junctions follow the harmonic rule exactly when all three neighbor equations hold
simultaneously. Each equation sets one reading equal to its four neighbors' average. -/
theorem laplacian_zero (x y : Values) :
    laplacian x y = zeroValues ↔ y = harmonic x := by
  constructor
  · intro h
    -- Read the three neighbor equations separately.
    have ha := congrArg Tri.a h
    have hb := congrArg Tri.b h
    have hc := congrArg Tri.c h
    dsimp [laplacian, zeroValues] at ha hb hc
    -- Adding the equations equates the junction sum to the outer sum. Add the first junction reading
    -- to both sides of its equation. Five times that reading is now the junction sum plus the outer
    -- readings at b and c. Cycle for the other two.
    apply Tri.ext <;> dsimp [harmonic] <;> linarith
  · rintro rfl
    -- Substitution in the opposite direction cancels all four-neighbor residuals.
    apply Tri.ext <;> dsimp [laplacian, harmonic, zeroValues] <;> ring

/-- Move the junction values along direction d by parameter t to probe the rate of energy change. -/
def perturb (y d : Values) (t : ℝ) : Values :=
  ⟨y.a+t*d.a, y.b+t*d.b, y.c+t*d.c⟩

/-- Vary only the junction data. The derivative is minus twice the
inner product with the interior graph Laplacian. -/
theorem first_variation (x y d : Values) :
    HasDerivAt (fun t => refined x (perturb y d t)) (-2 * dot d (laplacian x y)) 0 := by
  -- A squared edge difference becomes a quadratic in t. Its quadratic coefficient uses only the
  -- changes, zero at the boundary.
  let C := -2 * dot d (laplacian x y)
  let D := refined zeroValues d
  -- Differentiate the proposed quadratic. Only its linear coefficient survives at zero.
  have hs : HasDerivAt (fun t : ℝ => refined x y + t*C + t^2*D) C 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const C).const_add (refined x y)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const D))
  -- Check the expansion for every t. Grouping linear terms by junction produces minus twice its
  -- Laplacian paired with the displacement.
  apply hs.congr_of_eventuallyEq
  filter_upwards with t
  dsimp [perturb, C, D, refined, energy, dot, laplacian, zeroValues]
  ring


/-! ## Graph addresses and compatible fields -/

/-- Three names index both outer vertices and the opposite junctions of a cell. -/
inductive Corner where
  | a | b | c
deriving DecidableEq

/-- Finite cell addresses, with children formed by appending a letter. -/
inductive Cell where
  | root
  | first (parent : Cell)
  | second (parent : Cell)
  | third (parent : Cell)
deriving DecidableEq

/-- Every new vertex is born in the interior of one old edge. -/
inductive Vertex where
  | outer (i : Corner)
  | junction (parent : Cell) (opposite : Corner)
deriving DecidableEq

/-- Assign a single real value to each vertex, including those shared by children. -/
abbrev Data := Vertex → ℝ

/-- Select a component by its corner name, as needed to define a field vertex by vertex. -/
def atCorner (x : Values) : Corner → ℝ
  | .a => x.a
  | .b => x.b
  | .c => x.c

/-- The vertices of the child cells are shared, including the junctions.
For example the first and second children share the vertex opposite c. -/
def vertices : Cell → Tri Vertex
  | .root => ⟨.outer .a, .outer .b, .outer .c⟩
  | .first w => ⟨(vertices w).a, .junction w .c, .junction w .b⟩
  | .second w => ⟨.junction w .c, (vertices w).b, .junction w .a⟩
  | .third w => ⟨.junction w .b, .junction w .a, (vertices w).c⟩

/-- Read the field at the three existing corners of a cell. -/
def boundary (u : Data) (w : Cell) : Values :=
  ⟨u (vertices w).a, u (vertices w).b, u (vertices w).c⟩

/-- Read its three junctions in order of the opposite corners. -/
def mid (u : Data) (w : Cell) : Values :=
  ⟨u (.junction w .a), u (.junction w .b), u (.junction w .c)⟩

/-- The first child keeps corner a and uses the junctions opposite c and b. -/
theorem boundary_first (u : Data) (w : Cell) :
    boundary u (.first w) = ⟨(boundary u w).a, (mid u w).c, (mid u w).b⟩ := rfl

/-- In order, the second child's corners are the junction opposite c, the old corner b and the junction
opposite a. -/
theorem boundary_second (u : Data) (w : Cell) :
    boundary u (.second w) = ⟨(mid u w).c, (boundary u w).b, (mid u w).a⟩ := rfl

/-- The third child keeps c after the junctions opposite b and a. -/
theorem boundary_third (u : Data) (w : Cell) :
    boundary u (.third w) = ⟨(mid u w).b, (mid u w).a, (boundary u w).c⟩ := rfl

/-- Recursive harmonic values on the corners of any cell. -/
def targets (x : Values) : Cell → Values
  | .root => x
  | .first w =>
    ⟨(targets x w).a, (harmonic (targets x w)).c, (harmonic (targets x w)).b⟩
  | .second w =>
    ⟨(harmonic (targets x w)).c, (targets x w).b, (harmonic (targets x w)).a⟩
  | .third w =>
    ⟨(harmonic (targets x w)).b, (harmonic (targets x w)).a, (targets x w).c⟩

/-- Use the prescribed values on the outside. At each junction use the harmonic rule on the recursively
computed corners of its parent cell. -/
def extension (x : Values) : Data
  | .outer i => atCorner x i
  | .junction w i => atCorner (harmonic (targets x w)) i

/-- The extension assigns exactly the three harmonic values computed from the parent targets. -/
@[simp] theorem mid_extension (x : Values) (w : Cell) :
    mid (extension x) w = harmonic (targets x w) := rfl

/-- Reading back the extension at the corners of any cell recovers the targets used in its construction.
-/
@[simp] theorem boundary_extension (x : Values) (w : Cell) :
    boundary (extension x) w = targets x w := by
  -- At the root the values are prescribed. Each child inherits one correct corner and takes the other
  -- two from the parent's harmonic junctions.
  induction w with
  | root => rfl
  | first w ih => rw [boundary_first, ih, mid_extension, targets]
  | second w ih => rw [boundary_second, ih, mid_extension, targets]
  | third w ih => rw [boundary_third, ih, mid_extension, targets]

/-- Cellwise harmonicity at every scale. -/
def IsHarmonic (u : Data) : Prop := ∀ w, mid u w = harmonic (boundary u w)

/-- Apply the one-cell characterization at every address. Harmonicity means zero Laplacian at each
cell's three junctions in that refinement. -/
theorem harmonic_iff_laplacian (u : Data) :
    IsHarmonic u ↔ ∀ w, laplacian (boundary u w) (mid u w) = zeroValues := by
  simp only [IsHarmonic, laplacian_zero]

/-- The extension follows the rule on every cell because the targets agree with the actual boundary
readings. -/
theorem extension_harmonic (x : Values) : IsHarmonic (extension x) := by
  intro w
  rw [mid_extension, boundary_extension]

/-- Every harmonic field is determined by its three outer values. Propagate those values to each cell
and then read off each vertex. -/
theorem IsHarmonic.unique {u : Data} (hu : IsHarmonic u) :
    u = extension (boundary u .root) := by
  -- First follow each address. The parent's boundary fixes the junctions by harmonicity and hence
  -- fixes every child boundary.
  have hb (w : Cell) : boundary u w = targets (boundary u .root) w := by
    induction w with
    | root => rfl
    | first w ih => rw [boundary_first, hu w, ih, targets]
    | second w ih => rw [boundary_second, hu w, ih, targets]
    | third w ih => rw [boundary_third, hu w, ih, targets]
  -- The outer values already agree. A junction is determined by its parent and opposite label.
  funext v
  cases v with
  | outer i => cases i <;> rfl
  | junction w i =>
    -- Select that label in the equality of the two harmonic triples.
    have hm := congrArg (fun y => atCorner y i) ((hu w).trans (congrArg harmonic (hb w)))
    cases i <;> exact hm

/-! ## Renormalized graph energies -/

/-- Sum over descendants at relative depth n of cell w. -/
def levelSum (f : Cell → ℝ) : ℕ → Cell → ℝ
  | 0, w => f w
  | n+1, w => levelSum f n (.first w) + levelSum f n (.second w) + levelSum f n (.third w)

/-- Regroup by the last subdivision. Sum the three children of every parent exactly n subdivisions below
w. -/
theorem levelSum_next (f : Cell → ℝ) (n : ℕ) (w : Cell) :
    levelSum f (n+1) w = levelSum (fun v => f (.first v) + f (.second v) + f (.third v)) n w := by
  -- For one subdivision this is the defining sum. For a deeper level regroup separately in each of
  -- the three subtrees.
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (ih (.first w)) (ih (.second w))) (ih (.third w))

/-- If every cell contributes a nonnegative amount then adding the three branches preserves
nonnegativity at every depth. -/
theorem levelSum_nonneg {f : Cell → ℝ} (hf : ∀ w, 0 ≤ f w) (n : ℕ) (w : Cell) :
    0 ≤ levelSum f n w := by
  induction n generalizing w with
  | zero => exact hf w
  | succ n ih => exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)

/-- A common scalar and addition pass through a level sum by distributivity on the three branches. -/
theorem levelSum_linear (f g : Cell → ℝ) (r : ℝ) (n : ℕ) (w : Cell) :
    levelSum (fun v => r * f v + g v) n w = r * levelSum f n w + levelSum g n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    -- After expanding each subtree, collect the three terms carrying the common factor r.
    simp only [levelSum, ih]
    ring

/-- Vanishing of all level sums of a nonnegative function forces it to
vanish at each individual cell, regardless of its depth. -/
theorem levelSum_zero {f : Cell → ℝ} (hf : ∀ w, 0 ≤ f w)
    (h : ∀ n, levelSum f n .root = 0) (w : Cell) : f w = 0 := by
  -- Propagate vanishing from the root to every subtree at every relative depth.
  have hz (v : Cell) (n : ℕ) : levelSum f n v = 0 := by
    induction v generalizing n with
    | root => exact h n
    | first w ih | second w ih | third w ih =>
      -- One level farther down in the parent, the three nonnegative branch totals add to zero. Each
      -- must be zero.
      have hi := ih (n+1)
      rw [levelSum] at hi
      linarith [levelSum_nonneg hf n (.first w), levelSum_nonneg hf n (.second w),
        levelSum_nonneg hf n (.third w)]
  -- Relative depth zero isolates just the requested cell.
  exact hz w 0

/-- The depth-n graph has one triangle for each word of length n. -/
def rawEnergy (u : Data) (n : ℕ) : ℝ :=
  levelSum (fun w => energy (boundary u w)) n .root

/-- Sum the local penalties over the parents at depth n before applying the scale factor. -/
def levelDefect (u : Data) (n : ℕ) : ℝ :=
  levelSum (fun w => defect (boundary u w) (mid u w)) n .root

/-- Group children by parent to split the next raw energy into three fifths of the old total and the
level penalty. -/
theorem rawEnergy_next (u : Data) (n : ℕ) :
    rawEnergy u (n+1) = (3/5) * rawEnergy u n + levelDefect u n := by
  -- Move the final subdivision inside the sum and collect the two totals into a single sum.
  unfold rawEnergy levelDefect
  rw [levelSum_next, ← levelSum_linear]
  -- The resulting equality is the one-cell energy decomposition at each address.
  apply congrArg (fun f => levelSum f n .root)
  funext w
  exact decomposition (boundary u w) (mid u w)

/-- Compensate for each harmonic refinement by multiplying the raw total by 5/3 once per level. -/
def graphEnergy (u : Data) (n : ℕ) := (5/3 : ℝ)^n * rawEnergy u n

/-- At depth zero the single root contributes its ordinary energy with factor one. -/
@[simp] theorem graphEnergy_zero (u : Data) :
    graphEnergy u 0 = energy (boundary u .root) := by simp [graphEnergy, rawEnergy, levelSum]

/-- The renormalized increment equals (5/3)^(n+1) times the sum of junction penalties at depth n. -/
theorem graphEnergy_next (u : Data) (n : ℕ) :
    graphEnergy u (n+1) = graphEnergy u n + (5/3 : ℝ)^(n+1) * levelDefect u n := by
  -- The extra factor 5/3 cancels the 3/5 on the old energy, leaving the full new scale on the
  -- penalty.
  unfold graphEnergy
  rw [rawEnergy_next, pow_succ]
  ring

/-- Renormalized energies never decrease. Each increment is a positive multiple of a sum of nonnegative
penalties. -/
theorem graphEnergy_mono (u : Data) : Monotone (graphEnergy u) := by
  -- Compare consecutive depths using the exact increment.
  apply monotone_nat_of_le_succ
  intro n
  rw [graphEnergy_next]
  -- The scale factor is positive and every local defect is nonnegative.
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (levelSum_nonneg (fun w => defect_nonneg (boundary u w) (mid u w)) n .root))

/-- For a harmonic field every penalty is zero. Renormalized energy therefore stays at its initial
value. -/
theorem IsHarmonic.energy_constant {u : Data} (hu : IsHarmonic u) (n : ℕ) :
    graphEnergy u n = energy (boundary u .root) := by
  -- Each cell contributes zero defect by harmonicity. Adding three such subtree sums still gives
  -- zero.
  have hzero (k : ℕ) (w : Cell) :
      levelSum (fun v => defect (boundary u v) (mid u v)) k w = 0 := by
    induction k generalizing w with
    | zero => exact (defect_zero _ _).mpr (hu w)
    | succ k ih => simp only [levelSum, ih, add_zero]
  -- Start at the root and use the vanishing increment at every step.
  induction n with
  | zero => exact graphEnergy_zero u
  | succ n ih => rw [graphEnergy_next, ih, levelDefect, hzero, mul_zero, add_zero]

/-- Finite-energy domain on the union of graph vertices. -/
def FiniteEnergy (u : Data) : Prop := BddAbove (range (graphEnergy u))

/-- Use with a proof of FiniteEnergy to interpret this real supremum. -/
def dirichlet (u : Data) := ⨆ n, graphEnergy u n

/-- Boundedness and monotonicity give convergence of the graph energies to their real supremum. -/
theorem FiniteEnergy.tendsto {u : Data} (hu : FiniteEnergy u) :
    Tendsto (graphEnergy u) atTop (𝓝 (dirichlet u)) :=
  tendsto_atTop_ciSup (graphEnergy_mono u) hu

/-- For a finite-energy field the supremum bounds each graph energy from above. -/
theorem FiniteEnergy.le {u : Data} (hu : FiniteEnergy u) (n : ℕ) :
    graphEnergy u n ≤ dirichlet u := le_ciSup hu n

/-- The outer energy bounds every level of a harmonic field because all levels have that same energy. -/
theorem IsHarmonic.finite {u : Data} (hu : IsHarmonic u) : FiniteEnergy u := by
  refine ⟨energy (boundary u .root), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hu.energy_constant n).le

/-- The constant sequence of harmonic energies converges to the outer energy, so its limit must be that
value. -/
theorem IsHarmonic.dirichlet_eq {u : Data} (hu : IsHarmonic u) :
    dirichlet u = energy (boundary u .root) := by
  apply tendsto_nhds_unique hu.finite.tendsto
  rw [show graphEnergy u = (fun _ => energy (boundary u .root)) from funext hu.energy_constant]
  exact tendsto_const_nhds

/-- Dirichlet principle. No finite-energy continuation can do better than
the prescribed outer boundary energy. -/
theorem minimum {u : Data} (hu : FiniteEnergy u) :
    energy (boundary u .root) ≤ dirichlet u := by
  simpa only [graphEnergy_zero] using hu.le 0

/-- For a finite-energy field, equality with the outer energy is equivalent to following the harmonic
rule in every cell. -/
theorem minimizer_iff {u : Data} (hu : FiniteEnergy u) :
    dirichlet u = energy (boundary u .root) ↔ IsHarmonic u := by
  refine ⟨fun h => ?_, IsHarmonic.dirichlet_eq⟩
  -- Every level lies between the root value and the supremum. Equality at the ends pins down every
  -- level.
  have hc (n : ℕ) : graphEnergy u n = energy (boundary u .root) := by
    refine le_antisymm ((hu.le n).trans_eq h) ?_
    rw [← graphEnergy_zero]
    exact graphEnergy_mono u (Nat.zero_le n)
  -- Consecutive values agree, and the factor multiplying the level penalty is strictly positive.
  have hz (n : ℕ) : levelDefect u n = 0 := by
    have hh := graphEnergy_next u n
    rw [hc, hc, eq_comm, add_eq_left] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  -- Nonnegative local penalties cannot cancel. Their individual vanishing determines the junctions.
  intro w
  exact (defect_zero _ _).mp
    (levelSum_zero (fun v => defect_nonneg (boundary u v) (mid u v)) hz w)

/-- The unique minimizer for fixed boundary values is the recursively
constructed harmonic extension. -/
theorem unique_extension {u : Data} (hu : FiniteEnergy u) {x : Values}
    (hx : boundary u .root = x) :
    dirichlet u = dirichlet (extension x) ↔ u = extension x := by
  subst x
  -- Equal fields have equal energies. For the converse reduce the extension's energy to its root
  -- value.
  refine ⟨fun h => ?_, fun he => congrArg dirichlet he⟩
  rw [(extension_harmonic _).dirichlet_eq, boundary_extension, targets] at h
  -- Equality now forces harmonicity, which determines the entire field.
  exact ((minimizer_iff hu).mp h).unique


/-! ## Control of oscillation on small cells -/

/-- Count the child choices from the root so a relative depth can be converted to an absolute one. -/
def depth : Cell → ℕ
  | .root => 0
  | .first w | .second w | .third w => depth w + 1

/-- With nonnegative contributions a subtree sum is bounded by the whole level at the corresponding
absolute depth. -/
theorem subtree_le {f : Cell → ℝ} (hf : ∀ w, 0 ≤ f w) (w : Cell) (n : ℕ) :
    levelSum f n w ≤ levelSum f (n + depth w) .root := by
  induction w generalizing n with
  | root => exact le_rfl
  | first w ih | second w ih | third w ih =>
    -- Apply the parent's bound one level deeper to keep the same absolute depth.
    have hi := ih (n+1)
    rw [levelSum] at hi
    -- Reassociate the depth count and discard the two nonnegative sibling sums.
    rw [depth, show n + (depth w + 1) = n+1+depth w by omega]
    linarith [levelSum_nonneg hf n (.first w), levelSum_nonneg hf n (.second w),
      levelSum_nonneg hf n (.third w)]

/-- For finite energy, a single cell's raw energy is bounded by the limiting energy times three fifths
raised to the cell depth. -/
theorem FiniteEnergy.cell_bound {u : Data} (hu : FiniteEnergy u) (w : Cell) :
    energy (boundary u w) ≤ (3/5 : ℝ)^depth w * dirichlet u := by
  -- At relative depth zero, the subtree bound compares this one cell to its full raw level.
  have h : energy (boundary u w) ≤ rawEnergy u (depth w) := by
    simpa only [levelSum, zero_add, rawEnergy] using
      subtree_le (fun v => energy_nonneg (boundary u v)) w 0
  refine h.trans ?_
  -- Scale the supremum bound down by the positive reciprocal factor to recover the raw total.
  have h' := mul_le_mul_of_nonneg_left (hu.le (depth w))
    (show 0 ≤ (3/5 : ℝ)^depth w by positivity)
  rw [graphEnergy, ← mul_assoc, ← mul_pow] at h'
  norm_num at h'
  exact h'

/-- Any two corners give either zero difference or one of the three edge differences up to sign. Its
square is bounded by the full energy. -/
theorem edge_le_energy (x : Values) (i j : Corner) :
    (atCorner x i - atCorner x j)^2 ≤ energy x := by
  unfold energy
  cases i <;> cases j <;> simp only [atCorner] <;>
    nlinarith [sq_nonneg (x.a-x.b), sq_nonneg (x.b-x.c), sq_nonneg (x.c-x.a)]

/-- The squared difference on any depth-n edge is bounded by (3/5)^n
times the limiting energy. -/
theorem FiniteEnergy.edge_bound {u : Data} (hu : FiniteEnergy u) (w : Cell) (i j : Corner) :
    (atCorner (boundary u w) i - atCorner (boundary u w) j)^2 ≤
      (3/5 : ℝ)^depth w * dirichlet u :=
  (edge_le_energy _ _ _).trans (hu.cell_bound w)

/-- The chosen cells need not form a nested chain. -/
theorem FiniteEnergy.cell_tendsto_zero {u : Data} (hu : FiniteEnergy u) (w : ℕ → Cell)
    (hw : ∀ n, depth (w n) = n) :
    Tendsto (fun n => energy (boundary u (w n))) atTop (𝓝 0) := by
  -- The geometric factor tends to zero since 3/5 lies strictly between zero and one.
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)).mul_const (dirichlet u)
  rw [zero_mul] at h
  -- Each chosen energy lies between zero and the decaying bound at its specified depth.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => energy_nonneg _) (fun n => by simpa only [hw] using hu.cell_bound (w n))

end GK.Gasket
