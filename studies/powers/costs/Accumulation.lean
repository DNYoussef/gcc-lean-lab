import Ordinary

namespace Accumulation
noncomputable section
open Ordinary (Box S)

-- The even coefficient is halved for the predictor. The odd coefficient
-- multiplies the slope at that predicted state for the full update.
def run (c : Nat -> Real) : Nat -> Real
  | 0 => 1
  | j+1 =>
    let y := run c j
    y + c (2*j+1) * Ordinary.power (y + (c (2*j) / 2) * Ordinary.power y)

variable {l u a b d e p q L U j : Nat} {c : Nat -> Real}

theorem start (c : Nat -> Real) : Box S S (run c 0) := by simp [run, Box]

-- Both factors are scaled by S. Clear one extra S and the divisor k.
theorem weighted {k : Nat} {y z v : Real}
    (h : Box l u y) (hz : Box a b z) (hv : Box p q v) (hk : 0 < k)
    (lo : k*S*L <= k*S*l+a*p) (hi : k*S*u+b*q <= k*S*U) :
    Box L U (y + (z / k) * v) := by
  have kp : 0 < (k:Real) := by exact_mod_cast hk
  have sp : 0 < (S:Real) := by norm_num [S]
  have scale := mul_pos kp sp
  have lower : (k:Real)*S*L <= (k:Real)*S*l+(a:Real)*p := by exact_mod_cast lo
  have upper : (k:Real)*S*u+(b:Real)*q <= (k:Real)*S*U := by exact_mod_cast hi
  have eq : (k:Real)*S*((y+(z/k)*v)*S) = (k:Real)*S*(y*S)+(z*S)*(v*S) := by
    field_simp
  have zn : 0 <= z*S := le_trans (Nat.cast_nonneg a) hz.1
  have vn : 0 <= v*S := le_trans (Nat.cast_nonneg p) hv.1
  constructor
  next =>
    apply le_of_mul_le_mul_left _ scale
    rw [eq]
    exact lower.trans (add_le_add (mul_le_mul_of_nonneg_left h.1 scale.le)
      (mul_le_mul hz.1 hv.1 (Nat.cast_nonneg p) zn))
  next =>
    apply le_of_mul_le_mul_left _ scale
    rw [eq]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.2 scale.le)
      (mul_le_mul hz.2 hv.2 vn (Nat.cast_nonneg b))).trans upper

theorem step (p q m n r s L U : Nat) (h : Box l u (run c j))
    (ha : Box a b (c (2*j))) (hd : Box d e (c (2*j+1)))
    (cert : 0 < l /\ 0 < m /\
      p^5*u^3 <= S^8 /\ S^8 <= q^5*l^3 /\
      2*S*m <= 2*S*l+a*p /\ 2*S*u+b*q <= 2*S*n /\
      r^5*n^3 <= S^8 /\ S^8 <= s^5*m^3 /\
      S*L <= S*l+d*r /\ S*u+e*s <= S*U) :
    Box L U (run c (j+1)) := by
  have hl := cert.1
  have hm := cert.2.1
  have f := cert.2.2
  have lp := f.1
  have uq := f.2.1
  have g := f.2.2
  have lm := g.1
  have un := g.2.1
  have t := g.2.2
  have lr := t.1
  have us := t.2.1
  have low := t.2.2.1
  have high := t.2.2.2
  have first := Ordinary.root h hl lp uq
  have mid : Box m n (run c j + (c (2*j) / 2) * Ordinary.power (run c j)) := by
    simpa only [Nat.cast_ofNat] using weighted h ha first (by decide : 0 < 2) lm un
  have second := Ordinary.root mid hm lr us
  have last := weighted (L := L) (U := U) h hd second (by decide : 0 < 1)
    (by simpa only [one_mul] using low) (by simpa only [one_mul] using high)
  simpa only [Nat.cast_one, div_one, run] using last

end
end Accumulation

#print axioms Accumulation.start
#print axioms Accumulation.weighted
#print axioms Accumulation.step
