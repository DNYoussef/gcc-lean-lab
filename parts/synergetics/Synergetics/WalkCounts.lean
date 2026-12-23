import Std

/-!
# Scalar walk counts on the finite FCC truncated octahedron

Coordinates are raw integers. Outside the cluster the count is zero, even
at time zero. Thus a walk that ever leaves the cluster is discarded.
Only the count at one length is used to distinguish sites.

From an interior site there are twelve choices at each step until
the boundary cuts off some continuation. By `full_iff` all choices
survive exactly when the starting site has enough clearance from
every face. Each move can spend one unit of clearance at a coordinate
face and two at a face defined by the sum of absolute coordinates.

The rooted counts in [FuhlbruckEtAl2024], p. 3, use the same starting
point convention. Their Theorem 2.1(2) on p. 6 gives trees where even
all lengths together fail to distinguish some automorphism orbits.
Here `Separates` tests one length against the sorted absolute
coordinates of sites in this particular cluster.

For positive scale, `lower_bound` rules out every earlier length.
At the proposed length `full_at_depth` identifies the only key with
the maximum count. Smaller counts could still coincide. The remaining
claim in `Conjecture` is separation at that length for every scale.

References
[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690
-/

set_option autoImplicit false
namespace Synergetics.FCC

/-- An integer coordinate triple, whether or not it belongs to the cluster. -/
abbrev Point := Int × Int × Int
/-- Three nonnegative integers used to record the sorted absolute coordinates of a site. -/
abbrev Key := Nat × Nat × Nat

/-- Translate a site by a displacement in the integer grid. -/
def shift (p d : Point) : Point := (p.1+d.1, p.2.1+d.2.1, p.2.2+d.2.2)

/-- Change two distinct coordinates by one in either direction, keeping the third fixed. -/
def moves : List Point :=
  [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),
   (1,0,1),(1,0,-1),(-1,0,1),(-1,0,-1),
   (0,1,1),(0,1,-1),(0,-1,1),(0,-1,-1)]

/-- The list gives twelve possible first steps before boundary tests. -/
theorem moves_length : moves.length = 12 := rfl
/-- No displacement receives extra weight from repetition in the list. -/
theorem moves_distinct : moves.Nodup := by decide

/-- Sum of absolute coordinates, used to test the sloping faces. -/
def mass (p : Point) : Nat := p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs
/-- Largest absolute coordinate, used to test the coordinate faces. -/
def peak (p : Point) : Nat := max p.1.natAbs (max p.2.1.natAbs p.2.2.natAbs)
/-- Smallest absolute coordinate, including zero. -/
def low (p : Point) : Nat := min p.1.natAbs (min p.2.1.natAbs p.2.2.natAbs)

/-- Descending absolute coordinates uniquely label signed-permutation orbits. -/
def key (p : Point) : Key := (peak p, mass p - peak p - low p, low p)
/-- Read a triple of natural numbers as nonnegative integer coordinates. -/
def point (k : Key) : Point := (k.1, k.2.1, k.2.2)

/-- Parity selects one FCC coset. Odd m has no site at the origin. -/
def Inside (m : Nat) (p : Point) : Prop :=
  peak p ≤ 2*m ∧ mass p ≤ 3*m ∧ mass p % 2 = m % 2

-- Membership reduces to integer comparisons and a parity test.
instance (m : Nat) (p : Point) : Decidable (Inside m p) := by
  unfold Inside
  infer_instance

/-- A buffer t steps wide to every face, in the metric of FCC moves. -/
def Buffered (m t : Nat) (p : Point) : Prop :=
  peak p + t ≤ 2*m ∧ mass p + 2*t ≤ 3*m ∧ mass p % 2 = m % 2

/-- Count paths of exactly the given length from a site, discarding every path that leaves the cluster.
-/
def walks (m : Nat) : Nat → Point → Nat
  | 0, p => if Inside m p then 1 else 0
  | t+1, p => if Inside m p then (moves.map fun d => walks m t (shift p d)).sum else 0

/-- Round three halves of the scale down to a whole number of steps. -/
def depth (m : Nat) : Nat := 3*m/2

/-- At this length equal counts at two sites force equal sorted absolute coordinates. -/
def Separates (m t : Nat) : Prop :=
  ∀ p q, Inside m p → Inside m q → walks m t p = walks m t q → key p = key q

/-- The proposed length separates sites by key and every shorter length fails. -/
def Sharp (m : Nat) : Prop :=
  Separates m (depth m) ∧ ∀ t, t < depth m → ¬ Separates m t

/-- The assertion of sharpness at every positive integer scale. -/
def Conjecture : Prop := ∀ m, 0 < m → Sharp m

/-- A sum reaches its uniform upper bound exactly when every listed term reaches its bound. -/
private theorem count_bound (l : List Point) (f : Point → Nat) (k : Nat)
    (h : ∀ d, f d ≤ k) :
    (l.map f).sum ≤ k*l.length ∧
    ((l.map f).sum = k*l.length ↔ ∀ d ∈ l, f d = k) := by
  -- A deficit in either the first term or the tail prevents equality in the sum.
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ,
      List.mem_cons, or_imp, forall_and, forall_eq]
    rw [← ih.2]
    have := h d
    omega

/-- Each of the t steps offers at most twelve choices. -/
theorem walks_le (m t : Nat) (p : Point) : walks m t p ≤ 12^t := by
  -- Apply the uniform sum bound to the twelve shorter counts at neighboring sites.
  induction t generalizing p with
  | zero => simp only [walks, Nat.pow_zero]; split <;> omega
  | succ t ih =>
    rw [walks, Nat.pow_succ]
    split
    · exact (count_bound moves (fun d => walks m t (shift p d)) (12^t)
        (fun _ => ih _)).1
    · exact Nat.zero_le _

/-- Changing signs leaves the coordinate sum unchanged modulo two. -/
private theorem mass_parity (p : Point) :
    (mass p : Int) % 2 = (p.1 + p.2.1 + p.2.2) % 2 := by
  unfold mass
  omega

/-- A displacement of mass two preserves the parity class. -/
private theorem mass_shift (p d : Point) (h : mass d = 2) :
    mass (shift p d) % 2 = mass p % 2 := by
  -- Compare both masses with the signed coordinate sums before reducing modulo two.
  have a := mass_parity p
  have b := mass_parity d
  have c := mass_parity (shift p d)
  simp only [shift] at c ⊢
  omega

/-- The largest absolute coordinate after translation is at most the sum of the two peaks. -/
private theorem peak_le_shift (p d : Point) :
    peak (shift p d) ≤ peak p + peak d := by
  -- Bound each translated coordinate by its own triangle inequality and then by the two peaks.
  have hx := Int.natAbs_add_le p.1 d.1
  have hy := Int.natAbs_add_le p.2.1 d.2.1
  have hz := Int.natAbs_add_le p.2.2 d.2.2
  simp only [shift, peak]
  exact Nat.max_le.mpr ⟨Nat.le_trans hx (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
    Nat.max_le.mpr ⟨Nat.le_trans hy (Nat.add_le_add (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_max_right _ _)) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))),
      Nat.le_trans hz (Nat.add_le_add (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩⟩

/-- A step preserves parity and increases peak by at most one and mass by at most two. -/
private theorem move_bounds (p d : Point) (hd : d ∈ moves) :
    peak (shift p d) ≤ peak p + 1 ∧ mass (shift p d) ≤ mass p + 2 ∧
    mass (shift p d) % 2 = mass p % 2 := by
  -- Check the size of each displacement once, independently of the starting point.
  have h : peak d ≤ 1 ∧ mass d = 2 := by
    have H : ∀ u ∈ moves, peak u ≤ 1 ∧ mass u = 2 := by
      simp only [moves, List.mem_cons, List.not_mem_nil, or_false]
      intro u hu
      rcases hu with h|h|h|h|h|h|h|h|h|h|h|h <;> subst u <;> decide
    exact H d hd
  refine ⟨Nat.le_trans (peak_le_shift _ _) (Nat.add_le_add_left h.1 _), ?_, mass_shift p d h.2⟩
  -- Add the three absolute value bounds to control the mass increase.
  have hx := Int.natAbs_add_le p.1 d.1
  have hy := Int.natAbs_add_le p.2.1 d.2.1
  have hz := Int.natAbs_add_le p.2.2 d.2.2
  rw [← h.2]
  simp only [mass, shift]
  omega

/-- Choose the unit sign that increases absolute value, choosing positive at zero. -/
private def outward (x : Int) : Int := if x < 0 then -1 else 1

/-- An outward move increases absolute value by exactly one. -/
private theorem outward_abs (x : Int) : (x + outward x).natAbs = x.natAbs + 1 := by
  unfold outward
  split <;> omega

/-- One more step of clearance means that the site is inside and all twelve neighbors keep the old
clearance. -/
theorem buffer_iff (m t : Nat) (p : Point) :
    Buffered m (t+1) p ↔ Inside m p ∧ ∀ d ∈ moves, Buffered m t (shift p d) := by
  constructor
  -- The one-step bounds leave the required clearance in every direction.
  · intro h
    constructor
    · unfold Buffered at h
      unfold Inside
      omega
    · intro d hd
      have := move_bounds p d hd
      unfold Buffered at *
      omega
  · rintro ⟨h, next⟩
    obtain ⟨x,y,z⟩ := p
    -- Two outward moves cover all three coordinates and both realize the largest possible mass
    -- increase.
    have a := next (outward x, outward y, 0) (by
      unfold outward
      split <;> split <;> decide)
    have b := next (outward x, 0, outward z) (by
      unfold outward
      split <;> split <;> decide)
    simp only [Buffered, Inside, shift, peak, mass, outward_abs, Int.add_zero] at h a b ⊢
    omega

/-- Exact equality criterion, including all faces and parity. -/
theorem full_iff (m t : Nat) (p : Point) :
    walks m t p = 12^t ↔ Buffered m t p := by
  induction t generalizing p with
  | zero => simp [walks, Inside, Buffered]
  | succ t ih =>
    -- Compare the clearance recursion with equality in the sum over the twelve first steps.
    rw [walks, buffer_iff]
    by_cases hp : Inside m p
    · rw [if_pos hp, and_iff_right hp, Nat.pow_succ]
      exact (count_bound moves (fun d => walks m t (shift p d)) (12^t)
        (fun d => walks_le _ _ _)).2.trans
          (forall_congr' fun d => forall_congr' fun _ => ih (shift p d))
    -- An outside site has zero walks, whereas the unrestricted count is positive.
    · rw [if_neg hp]
      have : 0 < 12^(t+1) := Nat.pow_pos (by decide)
      simp [hp, Nat.ne_of_lt this]

/-- One witness per parity, also covering m = 1. -/
theorem early_collision {m t : Nat} (hm : 0 < m) (ht : t < depth m) :
    ∃ p q, Inside m p ∧ Inside m q ∧ key p ≠ key q ∧
      walks m t p = 12^t ∧ walks m t q = 12^t := by
  unfold depth at ht
  -- Use the origin and a face diagonal for even scales, then an axis point and a cube corner for odd
  -- scales.
  by_cases h : m % 2 = 0
  · refine ⟨(0,0,0), (1,1,0), ?_, ?_, by decide, (full_iff ..).mpr ?_, (full_iff ..).mpr ?_⟩
    all_goals simp only [Inside, Buffered, peak, mass]; omega
  · refine ⟨(1,0,0), (1,1,1), ?_, ?_, by decide, (full_iff ..).mpr ?_, (full_iff ..).mpr ?_⟩
    all_goals simp only [Inside, Buffered, peak, mass]; omega

/-- Before the proposed length two different keys attain the same maximum count. -/
theorem lower_bound {m t : Nat} (hm : 0 < m) (ht : t < depth m) :
    ¬ Separates m t := by
  obtain ⟨p,q,hp,hq,hne,a,b⟩ := early_collision hm ht
  exact fun hs => hne (hs p q hp hq (a.trans b.symm))

/-- At exactly the proposed time the unique orbit with full walk count is
the origin for even m and the unit axial orbit for odd m. -/
theorem full_at_depth {m : Nat} (hm : 0 < m) (p : Point) :
    walks m (depth m) p = 12^(depth m) ↔ key p = (m % 2, 0, 0) := by
  -- At this length the mass bound leaves only zero or one unit according to parity.
  rw [full_iff]
  simp only [depth, Buffered, key, peak, mass, low, Prod.mk.injEq]
  omega

/-- At positive scale it remains to establish separation at the proposed length. -/
theorem sharp_iff {m : Nat} (hm : 0 < m) :
    Sharp m ↔ Separates m (depth m) :=
  ⟨And.left, fun hs => ⟨hs, fun _ => lower_bound hm⟩⟩

end Synergetics.FCC
