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
-/

noncomputable section
open Filter Set Topology
namespace GK.Gasket

/-! ## Local variational calculus -/

@[ext] structure Tri (α : Type) where
  a : α
  b : α
  c : α

abbrev Values := Tri ℝ

/-- One triangle's unrenormalized Dirichlet energy. -/
def energy (x : Values) : ℝ :=
  (x.a - x.b)^2 + (x.b - x.c)^2 + (x.c - x.a)^2

theorem energy_nonneg (x : Values) : 0 ≤ energy x := by unfold energy; positivity

theorem energy_eq_zero (x : Values) : energy x = 0 ↔ x.a = x.b ∧ x.b = x.c := by
  unfold energy
  constructor
  · intro h
    constructor <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
      linarith [sq_nonneg (x.a-x.b), sq_nonneg (x.b-x.c), sq_nonneg (x.c-x.a)]
  · rintro ⟨h,k⟩
    simp [h,k]

/-- New values opposite a, b, c, respectively, under harmonic extension. -/
def harmonic (x : Values) : Values :=
  ⟨(x.a + 2*x.b + 2*x.c)/5, (2*x.a + x.b + 2*x.c)/5, (2*x.a + 2*x.b + x.c)/5⟩

def refined (x y : Values) : ℝ :=
  energy ⟨x.a, y.c, y.b⟩ + energy ⟨y.c, x.b, y.a⟩ + energy ⟨y.b, y.a, x.c⟩

def dot (x y : Values) := x.a*y.a + x.b*y.b + x.c*y.c

def diff (x y : Values) : Values := ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩

def zeroValues : Values := ⟨0,0,0⟩

/-- Energy penalty for prescribing y at the three junctions. -/
def defect (x y : Values) :=
  let d := diff y (harmonic x)
  energy d + 2 * dot d d

theorem defect_nonneg (x y : Values) : 0 ≤ defect x y := by
  let d := diff y (harmonic x)
  have h : 0 ≤ dot d d := by
    simp only [dot, ← sq]
    positivity
  exact add_nonneg (energy_nonneg d) (mul_nonneg (by norm_num) h)

theorem defect_zero (x y : Values) : defect x y = 0 ↔ y = harmonic x := by
  constructor
  · let d := diff y (harmonic x)
    intro h
    change energy d + 2 * dot d d = 0 at h
    simp only [dot, ← sq] at h
    have ha : d.a = 0 := by
      apply sq_eq_zero_iff.mp
      linarith [energy_nonneg d, sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]
    have hb : d.b = 0 := by
      apply sq_eq_zero_iff.mp
      linarith [energy_nonneg d, sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]
    have hc : d.c = 0 := by
      apply sq_eq_zero_iff.mp
      linarith [energy_nonneg d, sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]
    exact Tri.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb) (sub_eq_zero.mp hc)
  · rintro rfl
    simp [defect, diff, dot, energy]

/-- Exact loss formula. The harmonic part retains 3/5 of the initial energy. -/
theorem decomposition (x y : Values) :
    refined x y = (3/5) * energy x + defect x y := by
  unfold refined defect
  dsimp [energy, diff, dot, harmonic]
  ring

@[simp] theorem harmonic_energy (x : Values) :
    refined x (harmonic x) = (3/5) * energy x := by
  rw [decomposition, (defect_zero x _).mpr rfl, add_zero]

theorem harmonic_min (x y : Values) : refined x (harmonic x) ≤ refined x y := by
  rw [harmonic_energy, decomposition]
  exact le_add_of_nonneg_right (defect_nonneg x y)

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

def coarseFlux (x : Values) : Values :=
  ⟨2*x.a-x.b-x.c, 2*x.b-x.a-x.c, 2*x.c-x.a-x.b⟩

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

theorem laplacian_zero (x y : Values) :
    laplacian x y = zeroValues ↔ y = harmonic x := by
  constructor
  · intro h
    have ha := congrArg Tri.a h
    have hb := congrArg Tri.b h
    have hc := congrArg Tri.c h
    dsimp [laplacian, zeroValues] at ha hb hc
    apply Tri.ext <;> dsimp [harmonic] <;> linarith
  · rintro rfl
    apply Tri.ext <;> dsimp [laplacian, harmonic, zeroValues] <;> ring

def perturb (y d : Values) (t : ℝ) : Values :=
  ⟨y.a+t*d.a, y.b+t*d.b, y.c+t*d.c⟩

/-- Vary only the junction data. The derivative is minus twice the
inner product with the interior graph Laplacian. -/
theorem first_variation (x y d : Values) :
    HasDerivAt (fun t => refined x (perturb y d t)) (-2 * dot d (laplacian x y)) 0 := by
  let C := -2 * dot d (laplacian x y)
  let D := refined zeroValues d
  have hs : HasDerivAt (fun t : ℝ => refined x y + t*C + t^2*D) C 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const C).const_add (refined x y)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const D))
  apply hs.congr_of_eventuallyEq
  filter_upwards with t
  dsimp [perturb, C, D, refined, energy, dot, laplacian, zeroValues]
  ring


/-! ## Graph addresses and compatible fields -/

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

abbrev Data := Vertex → ℝ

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

def boundary (u : Data) (w : Cell) : Values :=
  ⟨u (vertices w).a, u (vertices w).b, u (vertices w).c⟩

def mid (u : Data) (w : Cell) : Values :=
  ⟨u (.junction w .a), u (.junction w .b), u (.junction w .c)⟩

theorem boundary_first (u : Data) (w : Cell) :
    boundary u (.first w) = ⟨(boundary u w).a, (mid u w).c, (mid u w).b⟩ := rfl

theorem boundary_second (u : Data) (w : Cell) :
    boundary u (.second w) = ⟨(mid u w).c, (boundary u w).b, (mid u w).a⟩ := rfl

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

def extension (x : Values) : Data
  | .outer i => atCorner x i
  | .junction w i => atCorner (harmonic (targets x w)) i

@[simp] theorem mid_extension (x : Values) (w : Cell) :
    mid (extension x) w = harmonic (targets x w) := rfl

@[simp] theorem boundary_extension (x : Values) (w : Cell) :
    boundary (extension x) w = targets x w := by
  induction w with
  | root => rfl
  | first w ih => rw [boundary_first, ih, mid_extension, targets]
  | second w ih => rw [boundary_second, ih, mid_extension, targets]
  | third w ih => rw [boundary_third, ih, mid_extension, targets]

/-- Cellwise harmonicity at every scale. -/
def IsHarmonic (u : Data) : Prop := ∀ w, mid u w = harmonic (boundary u w)

theorem harmonic_iff_laplacian (u : Data) :
    IsHarmonic u ↔ ∀ w, laplacian (boundary u w) (mid u w) = zeroValues := by
  simp only [IsHarmonic, laplacian_zero]

theorem extension_harmonic (x : Values) : IsHarmonic (extension x) := by
  intro w
  rw [mid_extension, boundary_extension]

theorem IsHarmonic.unique {u : Data} (hu : IsHarmonic u) :
    u = extension (boundary u .root) := by
  have hb (w : Cell) : boundary u w = targets (boundary u .root) w := by
    induction w with
    | root => rfl
    | first w ih => rw [boundary_first, hu w, ih, targets]
    | second w ih => rw [boundary_second, hu w, ih, targets]
    | third w ih => rw [boundary_third, hu w, ih, targets]
  funext v
  cases v with
  | outer i => cases i <;> rfl
  | junction w i =>
    have hm := congrArg (fun y => atCorner y i) ((hu w).trans (congrArg harmonic (hb w)))
    cases i <;> exact hm

/-! ## Renormalized graph energies -/

/-- Sum over descendants at relative depth n of cell w. -/
def levelSum (f : Cell → ℝ) : ℕ → Cell → ℝ
  | 0, w => f w
  | n+1, w => levelSum f n (.first w) + levelSum f n (.second w) + levelSum f n (.third w)

theorem levelSum_next (f : Cell → ℝ) (n : ℕ) (w : Cell) :
    levelSum f (n+1) w = levelSum (fun v => f (.first v) + f (.second v) + f (.third v)) n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (ih (.first w)) (ih (.second w))) (ih (.third w))

theorem levelSum_nonneg {f : Cell → ℝ} (hf : ∀ w, 0 ≤ f w) (n : ℕ) (w : Cell) :
    0 ≤ levelSum f n w := by
  induction n generalizing w with
  | zero => exact hf w
  | succ n ih => exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)

theorem levelSum_linear (f g : Cell → ℝ) (r : ℝ) (n : ℕ) (w : Cell) :
    levelSum (fun v => r * f v + g v) n w = r * levelSum f n w + levelSum g n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [levelSum, ih]
    ring

/-- Vanishing of all level sums of a nonnegative function forces it to
vanish at each individual cell, regardless of its depth. -/
theorem levelSum_zero {f : Cell → ℝ} (hf : ∀ w, 0 ≤ f w)
    (h : ∀ n, levelSum f n .root = 0) (w : Cell) : f w = 0 := by
  have hz (v : Cell) (n : ℕ) : levelSum f n v = 0 := by
    induction v generalizing n with
    | root => exact h n
    | first w ih | second w ih | third w ih =>
      have hi := ih (n+1)
      rw [levelSum] at hi
      linarith [levelSum_nonneg hf n (.first w), levelSum_nonneg hf n (.second w),
        levelSum_nonneg hf n (.third w)]
  exact hz w 0

/-- The depth-n graph has one triangle for each word of length n. -/
def rawEnergy (u : Data) (n : ℕ) : ℝ :=
  levelSum (fun w => energy (boundary u w)) n .root

def levelDefect (u : Data) (n : ℕ) : ℝ :=
  levelSum (fun w => defect (boundary u w) (mid u w)) n .root

theorem rawEnergy_next (u : Data) (n : ℕ) :
    rawEnergy u (n+1) = (3/5) * rawEnergy u n + levelDefect u n := by
  unfold rawEnergy levelDefect
  rw [levelSum_next, ← levelSum_linear]
  apply congrArg (fun f => levelSum f n .root)
  funext w
  exact decomposition (boundary u w) (mid u w)

def graphEnergy (u : Data) (n : ℕ) := (5/3 : ℝ)^n * rawEnergy u n

@[simp] theorem graphEnergy_zero (u : Data) :
    graphEnergy u 0 = energy (boundary u .root) := by simp [graphEnergy, rawEnergy, levelSum]

/-- The exact renormalized increment is the sum of all junction penalties. -/
theorem graphEnergy_next (u : Data) (n : ℕ) :
    graphEnergy u (n+1) = graphEnergy u n + (5/3 : ℝ)^(n+1) * levelDefect u n := by
  unfold graphEnergy
  rw [rawEnergy_next, pow_succ]
  ring

theorem graphEnergy_mono (u : Data) : Monotone (graphEnergy u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [graphEnergy_next]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (levelSum_nonneg (fun w => defect_nonneg (boundary u w) (mid u w)) n .root))

theorem IsHarmonic.energy_constant {u : Data} (hu : IsHarmonic u) (n : ℕ) :
    graphEnergy u n = energy (boundary u .root) := by
  have hzero (k : ℕ) (w : Cell) :
      levelSum (fun v => defect (boundary u v) (mid u v)) k w = 0 := by
    induction k generalizing w with
    | zero => exact (defect_zero _ _).mpr (hu w)
    | succ k ih => simp only [levelSum, ih, add_zero]
  induction n with
  | zero => exact graphEnergy_zero u
  | succ n ih => rw [graphEnergy_next, ih, levelDefect, hzero, mul_zero, add_zero]

/-- Finite-energy domain on the union of graph vertices. -/
def FiniteEnergy (u : Data) : Prop := BddAbove (range (graphEnergy u))

/-- Use with a proof of FiniteEnergy to interpret this real supremum. -/
def dirichlet (u : Data) := ⨆ n, graphEnergy u n

theorem FiniteEnergy.tendsto {u : Data} (hu : FiniteEnergy u) :
    Tendsto (graphEnergy u) atTop (𝓝 (dirichlet u)) :=
  tendsto_atTop_ciSup (graphEnergy_mono u) hu

theorem FiniteEnergy.le {u : Data} (hu : FiniteEnergy u) (n : ℕ) :
    graphEnergy u n ≤ dirichlet u := le_ciSup hu n

theorem IsHarmonic.finite {u : Data} (hu : IsHarmonic u) : FiniteEnergy u := by
  refine ⟨energy (boundary u .root), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hu.energy_constant n).le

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

theorem minimizer_iff {u : Data} (hu : FiniteEnergy u) :
    dirichlet u = energy (boundary u .root) ↔ IsHarmonic u := by
  refine ⟨fun h => ?_, IsHarmonic.dirichlet_eq⟩
  have hc (n : ℕ) : graphEnergy u n = energy (boundary u .root) := by
    refine le_antisymm ((hu.le n).trans_eq h) ?_
    rw [← graphEnergy_zero]
    exact graphEnergy_mono u (Nat.zero_le n)
  have hz (n : ℕ) : levelDefect u n = 0 := by
    have hh := graphEnergy_next u n
    rw [hc, hc, eq_comm, add_eq_left] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  intro w
  exact (defect_zero _ _).mp
    (levelSum_zero (fun v => defect_nonneg (boundary u v) (mid u v)) hz w)

/-- The unique minimizer for fixed boundary values is the recursively
constructed harmonic extension. -/
theorem unique_extension {u : Data} (hu : FiniteEnergy u) {x : Values}
    (hx : boundary u .root = x) :
    dirichlet u = dirichlet (extension x) ↔ u = extension x := by
  subst x
  refine ⟨fun h => ?_, fun he => congrArg dirichlet he⟩
  rw [(extension_harmonic _).dirichlet_eq, boundary_extension, targets] at h
  exact ((minimizer_iff hu).mp h).unique


/-! ## Control of oscillation on small cells -/

def depth : Cell → ℕ
  | .root => 0
  | .first w | .second w | .third w => depth w + 1

theorem subtree_le {f : Cell → ℝ} (hf : ∀ w, 0 ≤ f w) (w : Cell) (n : ℕ) :
    levelSum f n w ≤ levelSum f (n + depth w) .root := by
  induction w generalizing n with
  | root => exact le_rfl
  | first w ih | second w ih | third w ih =>
    have hi := ih (n+1)
    rw [levelSum] at hi
    rw [depth, show n + (depth w + 1) = n+1+depth w by omega]
    linarith [levelSum_nonneg hf n (.first w), levelSum_nonneg hf n (.second w),
      levelSum_nonneg hf n (.third w)]

theorem FiniteEnergy.cell_bound {u : Data} (hu : FiniteEnergy u) (w : Cell) :
    energy (boundary u w) ≤ (3/5 : ℝ)^depth w * dirichlet u := by
  have h : energy (boundary u w) ≤ rawEnergy u (depth w) := by
    simpa only [levelSum, zero_add, rawEnergy] using
      subtree_le (fun v => energy_nonneg (boundary u v)) w 0
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left (hu.le (depth w))
    (show 0 ≤ (3/5 : ℝ)^depth w by positivity)
  rw [graphEnergy, ← mul_assoc, ← mul_pow] at h'
  norm_num at h'
  exact h'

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
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)).mul_const (dirichlet u)
  rw [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => energy_nonneg _) (fun n => by simpa only [hw] using hu.cell_bound (w n))

end GK.Gasket
