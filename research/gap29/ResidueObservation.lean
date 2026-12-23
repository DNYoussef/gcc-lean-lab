import GCCSiteCounts

/-! Gap29-Lean supplies the exact classification. Which records
suffice to recognize the exceptional scale without observing it directly? -/
set_option autoImplicit false
namespace CrossMath.Cluster

def squareAt29 (n : Nat) := Exists fun q : Rat =>
  ((sites (n+29)).ncard : Rat) / ((sites n).ncard : Rat) = q^2

private theorem same_counts {m i j : Nat} (h : Nat.ModEq (3*m) i j) :
    Nat.ModEq m (siteCount i) (siteCount j) := by
  apply Nat.ModEq.mul_left_cancel' (by decide : Ne (3:Nat) 0)
  unfold siteCount
  rw [lattice_polynomial, lattice_polynomial]
  exact ((((h.pow 3).mul_left 10).add ((h.pow 2).mul_left 15)).add
    (h.mul_left 11)).add_right 3

/-- A finite menu of positive moduli fails even if an observer can read
the scale and the entire sequence of future counts modulo each one. -/
theorem finite_residues (s : Finset Nat) (pos : forall m, Membership.mem s m -> 0 < m)
    (N : Nat) :
    squareAt29 10 /\ Exists fun n : Nat => N < n /\ Not (squareAt29 n) /\
      forall m, Membership.mem s m -> Nat.ModEq m n 10 /\
        forall d : Nat, Nat.ModEq m (siteCount (n+d)) (siteCount (10+d)) := by
  let P := s.prod fun m => m
  have hp : 0 < P := Finset.prod_pos pos
  let n := 10 + 3 * P * (N+1)
  have big : N+1 <= 3 * P * (N+1) := Nat.le_mul_of_pos_left _ (by positivity)
  refine And.intro ((site_gap29 10).mpr rfl) (Exists.intro n
    (And.intro (by unfold n; omega) (And.intro ?_ ?_)))
  . intro hit
    have eq := (site_gap29 n).mp hit
    unfold n at eq
    omega
  intro m hm
  have dvd : Dvd.dvd m P := Finset.dvd_prod_of_mem (fun k => k) hm
  have d : Dvd.dvd (3*m) (3 * P * (N+1)) :=
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 3 dvd) _
  have h : Nat.ModEq (3*m) n 10 := by
    simpa only [n, add_zero] using d.modEq_zero_nat.add_left 10
  exact And.intro (h.of_mul_left 3) (fun k => same_counts (h.add_right k))

/-- Given the scale modulo eleven, a single threshold bit suffices. -/
theorem one_more_bit (n : Nat) :
    squareAt29 n <-> n % 11 = 10 /\ n <= 10 := by
  unfold squareAt29
  rw [site_gap29]
  omega

end CrossMath.Cluster

#print axioms CrossMath.Cluster.finite_residues
#print axioms CrossMath.Cluster.one_more_bit
