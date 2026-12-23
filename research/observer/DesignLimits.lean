import InverseDesign
import CausalDesign
import PackingDesign

/-! Compare measurements in the same real two-level disk. The objective
is a worst-case erasure guarantee, not the packing distance in eight
dimensions. Settings retain their source labels even when repeated. -/
set_option autoImplicit false
noncomputable section
namespace Observer.DesignLimits
open Directional PackingDesign QuantumInfo.Born Finset
open Synergetics.RationalTrig Synergetics.RationalTrig.Kissing

/-- At zero noise the 240-direction schedule attains the universal
limit, including when arbitrary wrong entries are allowed. -/
theorem optimal_exact (e t : Nat) {d : Real} (hd : 0 < d) (lim : d <= 1) :
    (Exists fun x : Slot -> Real => Exists fun z : Slot -> Real =>
      (forall i, disk (x i) (z i)) /\ quantum univ x z (fun _ => 0) e t d) <->
      e + 2*t < 239 := by
  constructor
  . intro design
    apply Exists.elim design
    intro x h
    apply Exists.elim h
    intro z k
    have q := (quantum_iff _ _ _ _ _ _ k.1 (fun _ => le_rfl) hd lim).mp k.2
    have n := Inverse.necessary univ x z _ e t hd (fun _ => le_rfl) q
    rw [card_univ,Fintype.card_fin] at n
    omega
  intro k
  exact Exists.intro weakX (Exists.intro weakZ
    (And.intro weak_disk ((weak_exact e t hd lim).mpr k)))

/-- Equal replication of two sharp axes. This allows the same 119
erasures even at error radius 0.30 and axial distance one. -/
theorem balanced :
    Exists fun m : Slot -> Bool => forall r : Real, 0 <= r -> r <= 3/10 ->
      quantum univ (first m) (second m) (fun _ => r) 119 0 1 := by
  have n : 120 <= (univ : Finset Slot).card := by simp [Slot]
  apply Exists.elim (exists_subset_card_eq n)
  intro s hs
  let m := fun i => decide (Membership.mem s i)
  have left : slots univ m true = s := by ext; simp [slots,m]
  have right : slots univ m false = SDiff.sdiff univ s := by ext; simp [slots,m]
  refine Exists.intro m ?_
  intro r hr hi
  have er : (fun _ : Slot => r) = error m r r := by funext i; simp [error]
  rw [er,tomography_iff _ _ _ _ hr hr zero_lt_one le_rfl,left,right,
    card_sdiff_of_subset hs.1,card_univ,Fintype.card_fin,hs.2]
  refine And.intro (by decide) (And.intro (by decide) ?_)
  linarith only [mul_self_le_mul_self hr hi]

/-- The fixed second moment limits every unscaled projection. At
radius 0.30, 84 slots each exceeding 0.60 would exceed total energy 30. -/
theorem projection_fails (c : Code) {u v : Vec}
    (hu : q u = 1) (hv : q v = 1) (orth : dotProduct u v = 0) :
    Not (quantum univ (proj c u) (proj c v) (fun _ => 3/10) 83 0 1) := by
  intro h
  have good := (quantum_iff _ _ _ _ _ _ (physical c hu hv orth)
    (by intro; norm_num) zero_lt_one le_rfl).mp h 1 0 (by norm_num)
  let s := univ.filter (fun i => 2*(3/10:Real) < abs (proj c u i))
  have many : 84 <= s.card := by
    simpa [s,clears] using good
  have moment : univ.sum (fun i => (proj c u i)^2) = 30 := by
    simpa only [hu,mul_one] using (optimal_even_moments c.p c.unit c.sep (by simp) u).1
  have enough : s.sum (fun _ => (3/5:Real)^2) <= univ.sum (fun i => (proj c u i)^2) := by
    refine le_trans (b := s.sum (fun i => (proj c u i)^2)) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _))
    apply sum_le_sum
    intro i hi
    have large : (3/5:Real) <= abs (proj c u i) := by linarith [(mem_filter.mp hi).2]
    simpa only [<- sq,sq_abs] using mul_self_le_mul_self (by norm_num) large
  rw [sum_const,nsmul_eq_mul,moment] at enough
  have count : (84:Real) <= (s.card : Real) := by exact_mod_cast many
  linarith

end Observer.DesignLimits
