import Synergetics.WalkCounts

/-!
# Signed permutations and the weighted orbit recurrence

All twelve directions are mapped separately. A repeated target contributes
once for every direction leading to it.

At the origin for a positive even scale all twelve moves give
the same sorted key. They contribute twelve terms. Counting that
key just once would change even the one-step answer.

This is the weight in an equitable quotient [DalyEtAl2019], p. 725,
Definition 5 and Remark 6. Each site in one orbit has the same
number of neighbors in any chosen target orbit. Here `symmetry` deduces count
invariance from preservation of moves, translations and membership. The proofs of
`walks_neg`, `walks_xy` and `walks_yz` check these hypotheses for the generators.
Sorting absolute coordinates supplies a representative. In `quotient_correct` the resulting
recursion gives the full count even at a wall. Equality of keys
implies equality of counts. The converse would require a separate
argument at the length of interest.

References
[DalyEtAl2019] Kathleen Daly, Colin Gavin, Gabriel Montes de Oca, Diana Ochoa, Elizabeth
Stanhope and Sam Stewart.
Orbigraphs: A graph-theoretic analog to Riemannian orbifolds.
Involve 12, 721-736, 2019. doi:10.2140/involve.2019.12.721
-/

set_option autoImplicit false
namespace Synergetics.FCC

/-- Reordering a list of natural numbers preserves its sum. -/
theorem perm_sum {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  -- A neighboring swap preserves the sum, and composing permutations preserves the equality.
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A map preserving moves, translations and membership preserves every walk count. -/
theorem symmetry (g : Point → Point) (hg : (moves.map g).Perm moves)
    (hs : ∀ p d, shift (g p) (g d) = g (shift p d))
    (m : Nat) (hi : ∀ p, Inside m (g p) ↔ Inside m p) (t : Nat) (p : Point) :
    walks m t (g p) = walks m t p := by
  -- At length zero only membership matters.
  induction t generalizing p with
  | zero => simp only [walks, hi]
  | succ t ih =>
    rw [walks, walks]
    simp only [hi]
    split
    -- Reindex by the permutation of moves, then move the transformation through each shift.
    · rw [← perm_sum (hg.map (fun d => walks m t (shift (g p) d)))]
      simp only [List.map_map, Function.comp_apply, Function.comp_def, hs, ih]
    · rfl

/-- Reflect the first coordinate in the plane where it is zero. -/
def flipX (p : Point) : Point := (-p.1,p.2.1,p.2.2)

/-- Reflection permutes the twelve directions. -/
theorem flip_moves : (moves.map flipX).Perm moves := by decide

/-- Changing the sign of the first coordinate leaves all counts unchanged. -/
theorem walks_neg (m t : Nat) (x y z : Int) :
    walks m t (-x,y,z) = walks m t (x,y,z) := by
  exact symmetry flipX flip_moves
    (by intros; simp only [shift, flipX, Int.neg_add]) m
    (by intro; simp only [Inside, peak, mass, flipX, Int.natAbs_neg]) t (x,y,z)

/-- Exchange the first two coordinates without changing the count. -/
theorem walks_xy (m t : Nat) (x y z : Int) :
    walks m t (y,x,z) = walks m t (x,y,z) := by
  exact symmetry (fun p => (p.2.1,p.1,p.2.2)) (by decide) (by intros; rfl) m
    (by intro; simp only [Inside, mass, peak, Nat.max_le, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, and_assoc, and_comm, and_left_comm]) t (x,y,z)

/-- Exchange the final two coordinates without changing the count. -/
theorem walks_yz (m t : Nat) (x y z : Int) :
    walks m t (x,z,y) = walks m t (x,y,z) := by
  exact symmetry (fun p => (p.1,p.2.2,p.2.1)) (by decide) (by intros; rfl) m
    (by intro; simp only [Inside, mass, peak, Nat.max_le, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, and_assoc, and_comm, and_left_comm]) t (x,y,z)

/-- Reflect a negative first coordinate to make it nonnegative. -/
private theorem abs_first (m t : Nat) (x y z : Int) :
    walks m t (x,y,z) = walks m t (x.natAbs,y,z) := by
  -- Choose the original coordinate or its reflection according to its sign.
  rcases Int.natAbs_eq x with h | h
  · exact congrArg (fun a => walks m t (a,y,z)) h
  · exact (congrArg (fun a => walks m t (a,y,z)) h).trans (walks_neg ..)

/-- Replace each coordinate by its absolute value without changing any count. -/
private theorem walks_abs (m t : Nat) (x y z : Int) :
    walks m t (x,y,z) = walks m t (x.natAbs,y.natAbs,z.natAbs) := by
  -- Bring each coordinate to the first position in turn, take its absolute value and restore the
  -- order.
  rw [abs_first m t x, walks_xy m t y, abs_first m t y, walks_xy m t _ (↑y.natAbs),
    walks_yz m t _ z, walks_xy m t z, abs_first m t z, walks_xy m t _ (↑z.natAbs),
    walks_yz m t _ _ (↑z.natAbs)]

/-- Sort a nonnegative triple in descending order using coordinate exchanges. -/
private theorem sorted_walks (m t a b c : Nat) :
    walks m t (a,b,c) = walks m t (point (max a (max b c),
      a+b+c - max a (max b c) - min a (min b c), min a (min b c))) := by
  -- Each of the six possible orders needs only the two adjacent exchanges.
  have cases : (a ≥ b ∧ b ≥ c) ∨ (a ≥ c ∧ c ≥ b) ∨ (b ≥ a ∧ a ≥ c) ∨
      (b ≥ c ∧ c ≥ a) ∨ (c ≥ a ∧ a ≥ b) ∨ (c ≥ b ∧ b ≥ a) := by omega
  rcases cases with h | h | h | h | h | h
  -- Recover the middle coordinate by removing the maximum and minimum from the sum.
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (a,b,c) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; rfl
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (a,c,b) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact (walks_yz ..).symm
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (b,a,c) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact (walks_xy ..).symm
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (b,c,a) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact ((walks_xy m t a b c).symm.trans (walks_yz ..).symm)
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (c,a,b) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact ((walks_yz m t a b c).symm.trans (walks_xy ..).symm)
  -- Reverse all three positions using three adjacent exchanges.
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (c,b,a) := by simp only [Prod.mk.injEq]; omega
    rw [eq]
    exact ((walks_xy m t a b c).symm.trans
      ((walks_yz m t b a c).symm.trans (walks_xy ..).symm))

/-- Every site has the same counts as its nonnegative sorted representative. -/
theorem walks_repr (m t : Nat) (p : Point) :
    walks m t p = walks m t (point (key p)) := by
  obtain ⟨x,y,z⟩ := p
  exact (walks_abs m t x y z).trans (sorted_walks _ _ _ _ _)

/-- Equal keys suffice for equal walk counts at every length. -/
theorem orbit_invariant {p q : Point} (m t : Nat) (h : key p = key q) :
    walks m t p = walks m t q := by
  rw [walks_repr m t p, h, ← walks_repr]

/-- A valid key is ordered and satisfies both face bounds and the chosen parity. -/
def Canonical (m : Nat) (k : Key) : Prop :=
  k.2.2 ≤ k.2.1 ∧ k.2.1 ≤ k.1 ∧ k.1 ≤ 2*m ∧
  k.1+k.2.1+k.2.2 ≤ 3*m ∧ (k.1+k.2.1+k.2.2)%2 = m%2

-- The ordered triple, face bounds and parity give a finite membership test.
instance (m : Nat) (k : Key) : Decidable (Canonical m k) := by
  unfold Canonical
  infer_instance

/-- The key passes all the canonical tests exactly when the site is inside. -/
theorem key_valid (m : Nat) (p : Point) : Canonical m (key p) ↔ Inside m p := by
  -- Sorting preserves the sum and puts the middle coordinate between the two extremes.
  have bounds (a b c : Nat) :
      min a (min b c) ≤ a+b+c-max a (max b c)-min a (min b c) ∧
      a+b+c-max a (max b c)-min a (min b c) ≤ max a (max b c) ∧
      max a (max b c) + (a+b+c-max a (max b c)-min a (min b c)) +
        min a (min b c) = a+b+c := by omega
  have h := bounds p.1.natAbs p.2.1.natAbs p.2.2.natAbs
  simp only [Canonical, Inside, key, peak, low, mass, h.1, h.2.1, h.2.2, true_and]

/-- Reading a canonical key as a site and sorting it again recovers the key. -/
theorem key_point {m : Nat} {k : Key} (hk : Canonical m k) : key (point k) = k := by
  -- The order inequalities identify the maximum and minimum directly.
  obtain ⟨a,b,c⟩ := k
  simp only [Canonical, point, key, mass, peak, low, Int.natAbs_natCast, Prod.mk.injEq] at hk ⊢
  omega

/-- A canonical key represents a site of the cluster. -/
theorem point_valid {m : Nat} {k : Key} (hk : Canonical m k) : Inside m (point k) := by
  rw [← key_valid, key_point hk]
  exact hk

/-- Count from the representative by mapping every direction separately to its next key. -/
def quotient (m : Nat) : Nat → Key → Nat
  | 0, k => if Canonical m k then 1 else 0
  | t+1, k => if Canonical m k then
      (moves.map fun d => quotient m t (key (shift (point k) d))).sum else 0

/-- One value per orbit suffices at all times, even for sites near a wall. -/
theorem quotient_correct (m t : Nat) (p : Point) :
    quotient m t (key p) = walks m t p := by
  induction t generalizing p with
  | zero => simp only [walks, quotient, key_valid]
  | succ t ih =>
    -- Outside the cluster both recurrences vanish. Inside, use the common representative.
    by_cases hp : Inside m p
    · have hk := (key_valid m p).mpr hp
      -- Keep one term per move when applying the induction hypothesis to the shorter walks.
      rw [walks_repr m (t+1) p, walks, if_pos (point_valid hk), quotient, if_pos hk]
      simp only [ih]
    · simp only [walks, quotient, key_valid, if_neg hp]

end Synergetics.FCC
