import Synergetics.WalkCounts

/-!
# Signed permutations and the weighted orbit recurrence

All twelve directions are mapped separately. A repeated target contributes
once for every direction leading to it.
-/

set_option autoImplicit false
namespace Synergetics.FCC

theorem perm_sum {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem symmetry (g : Point → Point) (hg : (moves.map g).Perm moves)
    (hs : ∀ p d, shift (g p) (g d) = g (shift p d))
    (m : Nat) (hi : ∀ p, Inside m (g p) ↔ Inside m p) (t : Nat) (p : Point) :
    walks m t (g p) = walks m t p := by
  induction t generalizing p with
  | zero => simp only [walks, hi]
  | succ t ih =>
    rw [walks, walks]
    simp only [hi]
    split
    · rw [← perm_sum (hg.map (fun d => walks m t (shift (g p) d)))]
      simp only [List.map_map, Function.comp_apply, Function.comp_def, hs, ih]
    · rfl

def flipX (p : Point) : Point := (-p.1,p.2.1,p.2.2)

theorem flip_moves : (moves.map flipX).Perm moves := by decide

theorem walks_neg (m t : Nat) (x y z : Int) :
    walks m t (-x,y,z) = walks m t (x,y,z) := by
  exact symmetry flipX flip_moves
    (by intros; simp only [shift, flipX, Int.neg_add]) m
    (by intro; simp only [Inside, peak, mass, flipX, Int.natAbs_neg]) t (x,y,z)

theorem walks_xy (m t : Nat) (x y z : Int) :
    walks m t (y,x,z) = walks m t (x,y,z) := by
  exact symmetry (fun p => (p.2.1,p.1,p.2.2)) (by decide) (by intros; rfl) m
    (by intro; simp only [Inside, mass, peak, Nat.max_le, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, and_assoc, and_comm, and_left_comm]) t (x,y,z)

theorem walks_yz (m t : Nat) (x y z : Int) :
    walks m t (x,z,y) = walks m t (x,y,z) := by
  exact symmetry (fun p => (p.1,p.2.2,p.2.1)) (by decide) (by intros; rfl) m
    (by intro; simp only [Inside, mass, peak, Nat.max_le, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, and_assoc, and_comm, and_left_comm]) t (x,y,z)

private theorem abs_first (m t : Nat) (x y z : Int) :
    walks m t (x,y,z) = walks m t (x.natAbs,y,z) := by
  rcases Int.natAbs_eq x with h | h
  · exact congrArg (fun a => walks m t (a,y,z)) h
  · exact (congrArg (fun a => walks m t (a,y,z)) h).trans (walks_neg ..)

private theorem walks_abs (m t : Nat) (x y z : Int) :
    walks m t (x,y,z) = walks m t (x.natAbs,y.natAbs,z.natAbs) := by
  rw [abs_first m t x, walks_xy m t y, abs_first m t y, walks_xy m t _ (↑y.natAbs),
    walks_yz m t _ z, walks_xy m t z, abs_first m t z, walks_xy m t _ (↑z.natAbs),
    walks_yz m t _ _ (↑z.natAbs)]

private theorem sorted_walks (m t a b c : Nat) :
    walks m t (a,b,c) = walks m t (point (max a (max b c),
      a+b+c - max a (max b c) - min a (min b c), min a (min b c))) := by
  have cases : (a ≥ b ∧ b ≥ c) ∨ (a ≥ c ∧ c ≥ b) ∨ (b ≥ a ∧ a ≥ c) ∨
      (b ≥ c ∧ c ≥ a) ∨ (c ≥ a ∧ a ≥ b) ∨ (c ≥ b ∧ b ≥ a) := by omega
  rcases cases with h | h | h | h | h | h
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
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (c,b,a) := by simp only [Prod.mk.injEq]; omega
    rw [eq]
    exact ((walks_xy m t a b c).symm.trans
      ((walks_yz m t b a c).symm.trans (walks_xy ..).symm))

theorem walks_repr (m t : Nat) (p : Point) :
    walks m t p = walks m t (point (key p)) := by
  obtain ⟨x,y,z⟩ := p
  exact (walks_abs m t x y z).trans (sorted_walks _ _ _ _ _)

theorem orbit_invariant {p q : Point} (m t : Nat) (h : key p = key q) :
    walks m t p = walks m t q := by
  rw [walks_repr m t p, h, ← walks_repr]

def Canonical (m : Nat) (k : Key) : Prop :=
  k.2.2 ≤ k.2.1 ∧ k.2.1 ≤ k.1 ∧ k.1 ≤ 2*m ∧
  k.1+k.2.1+k.2.2 ≤ 3*m ∧ (k.1+k.2.1+k.2.2)%2 = m%2

instance (m : Nat) (k : Key) : Decidable (Canonical m k) := by
  unfold Canonical
  infer_instance

theorem key_valid (m : Nat) (p : Point) : Canonical m (key p) ↔ Inside m p := by
  have bounds (a b c : Nat) :
      min a (min b c) ≤ a+b+c-max a (max b c)-min a (min b c) ∧
      a+b+c-max a (max b c)-min a (min b c) ≤ max a (max b c) ∧
      max a (max b c) + (a+b+c-max a (max b c)-min a (min b c)) +
        min a (min b c) = a+b+c := by omega
  have h := bounds p.1.natAbs p.2.1.natAbs p.2.2.natAbs
  simp only [Canonical, Inside, key, peak, low, mass, h.1, h.2.1, h.2.2, true_and]

theorem key_point {m : Nat} {k : Key} (hk : Canonical m k) : key (point k) = k := by
  obtain ⟨a,b,c⟩ := k
  simp only [Canonical, point, key, mass, peak, low, Int.natAbs_natCast, Prod.mk.injEq] at hk ⊢
  omega

theorem point_valid {m : Nat} {k : Key} (hk : Canonical m k) : Inside m (point k) := by
  rw [← key_valid, key_point hk]
  exact hk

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
    by_cases hp : Inside m p
    · have hk := (key_valid m p).mpr hp
      rw [walks_repr m (t+1) p, walks, if_pos (point_valid hk), quotient, if_pos hk]
      simp only [ih]
    · simp only [walks, quotient, key_valid, if_neg hp]

end Synergetics.FCC
