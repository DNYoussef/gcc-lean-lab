import GKResearchLab.UniformScore

/-!
# Cheapest connections through sorted points

For sorted locations, the path joining consecutive labels attains minimum
total transformed length even among connected multigraphs. Two different
labels may occupy the same location. A general comparison is the theorem on
safe edges in Jessica Su, Stanford CS161, Lecture 15, Minimum Spanning Trees, Section 1.2,
https://web.stanford.edu/class/archive/cs/cs161/cs161.1168/lecture15.pdf
At a cut between a prefix and the rest of a complete graph on the sorted
labels, the edge between consecutive labels has minimum weight across the cut.
This remains true with ties because the length transform is nondecreasing.

Here `path_le` works directly by contraction. The removed edge costs at
least as much as the last consecutive gap, and contracting it cannot increase
the cost of any retained edge. The induction bounds every connected competitor.
The last theorem applies the spacing result to prefixes of one independent
uniform sequence. For the role of the normalization see the discussion of
Schweinhart's Counterexample 4 in GKLogMetric.lean.
-/

open GK.LogMetric Set
noncomputable section
namespace GapVolume
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Finite undirected multigraph on 0 through n, storing the lower endpoint first.
    Connectivity says every predicate constant on edges is constant on vertices. -/
def Connects (n : Nat) (edges : Finset Nat) (u v : Nat -> Nat) : Prop :=
  And (forall e, Membership.mem edges e -> And (u e <= v e) (v e <= n))
    (forall P : Nat -> Prop, P 0 ->
      (forall e, Membership.mem edges e -> Iff (P (u e)) (P (v e))) ->
      forall k, k <= n -> P k)

/-- Sum the cost of each edge label once, including parallel edges. -/
def cost (x : Nat -> Real) (edges : Finset Nat) (u v : Nat -> Nat) :=
  edges.sum (fun e => rho (x (v e)) (x (u e)))

/-- Cost of the n consecutive gaps among the first n + 1 sorted locations. -/
def pathCost (n : Nat) (x : Nat -> Real) : Real :=
  (Finset.range n).sum (fun i => phi (spacing x i))

/-- Following consecutive indices connects every vertex to zero. -/
lemma path_connects (n : Nat) : Connects n (Finset.range n) id Nat.succ := by
  constructor
  case left =>
    intro e he
    exact And.intro (Nat.le_succ _) (Finset.mem_range.mp he)
  case right =>
    intro P p0 h k
    induction k with
    | zero => exact fun _ => p0
    | succ k ih =>
      intro hk
      exact (h k (Finset.mem_range.mpr hk)).mp (ih (by omega))

/-- Contract the last vertex to its rightmost different neighbor. Every
    remaining incident edge shortens or stays the same length. -/
theorem path_le (n : Nat) (x : Nat -> Real) (m : MonotoneOn x (Iic n))
    (edges : Finset Nat) (u v : Nat -> Nat) (g : Connects n edges u v) :
    pathCost n x <= cost x edges u v := by
  induction n generalizing edges u v with
  | zero =>
    simp only [pathCost, Finset.range_zero, Finset.sum_empty, cost]
    exact Finset.sum_nonneg fun _ _ => rho_nonneg _ _
  | succ n ih =>
    -- Exclude loops. Otherwise the final vertex could be its own proposed neighbor.
    let inc := edges.filter (fun e => And (u e <= n) (v e = n + 1))
    have live : inc.Nonempty := by
      by_contra empty
      have bad := g.2 (fun k => k <= n) (Nat.zero_le _) (by
        intro e he
        have h := g.1 e he
        have hne : Not (And (u e <= n) (v e = n+1)) :=
          fun p => empty (Exists.intro e (Finset.mem_filter.mpr (And.intro he p)))
        omega) (n+1) le_rfl
      omega
    obtain h := Finset.exists_max_image inc u live
    cases h with
    | intro a prop =>
    have ha := prop.1
    have hmax := prop.2
    have info := Finset.mem_filter.mp ha
    -- Contract to the greatest adjacent index below the final one.
    let c := fun i => if i = n+1 then u a else i
    have ca : c (u a) = c (v a) := by simp [c, info.2.2]
    have bounds (e : Nat) (he : Membership.mem edges e) :
        And (c (u e) <= c (v e)) (c (v e) <= n) := by
      have h := g.1 e he
      have last (p : And (u e <= n) (v e = n+1)) :=
        hmax e (Finset.mem_filter.mpr (And.intro he p))
      unfold c
      split_ifs <;> constructor <;> omega
    have small : Connects n (edges.erase a) (Function.comp c u) (Function.comp c v) := by
      constructor
      case left => exact fun e he => bounds e (Finset.mem_of_mem_erase he)
      case right =>
        intro P h0 he k hk
        have h := g.2 (fun i => P (c i)) (by simpa [c] using h0) (by
          intro e h
          by_cases heq : e = a
          case pos => subst e; simp only [ca]
          case neg => exact he e (Finset.mem_erase.mpr (And.intro heq h))) k (by omega)
        simpa [c, show Not (k = n+1) by omega] using h
    have mon (i j : Nat) (h : i <= j) (h' : j <= n+1) : x i <= x j :=
      m (show i <= n+1 by omega) h' h
    have m' : MonotoneOn x (Iic n) := m.mono (Iic_subset_Iic.mpr (Nat.le_succ n))
    have dec : cost x (edges.erase a) (Function.comp c u) (Function.comp c v) <=
        cost x (edges.erase a) u v := by
      apply Finset.sum_le_sum
      intro e he
      have h := g.1 e (Finset.mem_of_mem_erase he)
      have b := bounds e (Finset.mem_of_mem_erase he)
      simp only [Function.comp_apply, rho, abs_of_nonneg
        (sub_nonneg.mpr (mon _ _ b.1 (by omega))),
        abs_of_nonneg (sub_nonneg.mpr (mon _ _ h.1 h.2))]
      apply phi_mono (sub_nonneg.mpr (mon _ _ b.1 (by omega)))
      by_cases eq : u e = n + 1
      case pos => simp [eq, show v e = n + 1 by omega]
      case neg =>
        have h1 : c (u e) = u e := if_neg eq
        have h2 : c (v e) <= v e := by unfold c; split <;> omega
        rw [h1]
        linarith [mon _ _ h2 h.2]
    -- The removed edge spans at least the last gap, even with repeated locations.
    have last : phi (spacing x n) <= rho (x (v a)) (x (u a)) := by
      rw [rho, info.2.2, spacing, abs_of_nonneg (sub_nonneg.mpr (mon _ _ (by omega) le_rfl))]
      exact phi_mono (sub_nonneg.mpr (mon _ _ (by omega) le_rfl))
        (sub_le_sub_left (mon _ _ info.2.1 (by omega)) _)
    have r := add_le_add ((ih m' _ _ _ small).trans dec) last
    unfold cost at r
    rw [Finset.sum_erase_add _ _ info.1] at r
    rw [pathCost, Finset.sum_range_succ]
    exact r

/-- Costs attainable on the labels from zero through n. -/
def costs (n : Nat) (x : Nat -> Real) : Set Real :=
  {r | Exists fun edges => Exists fun u => Exists fun v =>
    And (Connects n edges u v) (r = cost x edges u v)}

/-- Consecutive edges attain the least cost. Several minimizers may exist. -/
theorem least_path (n : Nat) (x : Nat -> Real) (m : MonotoneOn x (Iic n)) :
    IsLeast (costs n x) (pathCost n x) := by
  constructor
  case left =>
    refine Exists.intro (Finset.range n) (Exists.intro id (Exists.intro Nat.succ
      (And.intro (path_connects n) ?_)))
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have g := m (show i <= n by omega) (show i+1 <= n by omega) (Nat.le_succ i)
    simp only [id_eq, rho, spacing, abs_of_nonneg (sub_nonneg.mpr g)]
  case right =>
    intro r h
    cases h with
    | intro e h =>
    cases h with
    | intro u h =>
    cases h with
    | intro v h =>
    rw [h.2]
    exact path_le n x m e u v h.1

/-- Minimum total transformed length over connected finite multigraphs on sorted sample indices,
    normalized as in `score`. The path through consecutive indices attains the bound by
    `least_path`. The value for an empty sample is zero. -/
def minLength {n : Nat} (x : Row n) : Real :=
  Real.sqrt n * sInf (costs (n - 1) (extend (sorted x))) / n

/-- With the normalization built into both quantities, the minimum equals the gap score. -/
theorem minLength_eq {n : Nat} (x : Row n) :
    minLength x = score n (spacing (extend (sorted x))) := by
  cases n with
  | zero => simp [minLength, score]
  | succ n =>
    have mono : MonotoneOn (extend (sorted x)) (Iic n) := by
      intro i hi j hj h
      change i <= n at hi
      change j <= n at hj
      have a : i < n+1 := by omega
      have b : j < n+1 := by omega
      simp only [extend, dif_pos a, dif_pos b]
      exact Tuple.monotone_sort x (show Fin.mk i a <= Fin.mk j b from h)
    rw [minLength, Nat.succ_sub_one, (least_path n _ mono).csInf_eq]
    simp only [score, Nat.succ_sub_one, pathCost, scaled, Finset.mul_sum]

open MeasureTheory Set Filter
/-- No proposed function L is an almost sure limit for the normalized minimum
on prefixes of an independent sequence of uniform points in the unit interval. -/
theorem iid_minLength {W : Type} [MeasurableSpace W] {mu : Measure W}
    [IsProbabilityMeasure mu] (x : Nat -> W -> Real)
    (hi : ProbabilityTheory.iIndepFun x mu)
    (hu : forall i, MeasurePreserving (x i) mu (volume.restrict (Icc 0 1)))
    (L : W -> Real) :
    Not (Filter.Eventually (fun a => Tendsto (fun n =>
        minLength (fun i : Fin n => x i.val a)) atTop (nhds (L a))) (ae mu)) := by
  simp only [minLength_eq]
  exact iid_score x hi hu L

end GapVolume
