import Points
import Mathlib.Tactic.Ring

namespace PrimitiveRows
open Points

variable {a b c d : ZRow}

private theorem flip (x y : ZRow) : edge y x = edge x y := by
  unfold edge
  rw [show det y x = -det x y by unfold det; ring, Int.natAbs_neg]

/- If two incident edges vanish, each coordinate of their common row
   annihilates the opposite determinant modulo p. -/
private theorem incident (ha : primitive a) (h : clear a b c) :
    Nat.Coprime (edge a b) (edge a c) := by
  apply Nat.coprime_of_dvd
  intro p hp hb hc
  apply h p hp
  refine And.intro hb (And.intro hc ?_)
  have coord (x y z : Int) (e : x * det b c = det a c * y - det a b * z) :
      Dvd.dvd p (x.natAbs * edge b c) := by
    unfold edge
    rw [<- Int.natAbs_mul, <- Int.natCast_dvd, e]
    refine (Int.natCast_dvd.mpr hc).elim fun u hu => ?_
    refine (Int.natCast_dvd.mpr hb).elim fun v hv => ?_
    exact Exists.intro (u*y-v*z) (by rw [hu, hv]; ring)
  have first := coord a.1 b.1 c.1 (by unfold det; ring)
  have second := coord a.2 b.2 c.2 (by unfold det; ring)
  rcases hp.dvd_mul.mp first with h1 | done
  . rcases hp.dvd_mul.mp second with h2 | done
    . have both := Nat.dvd_gcd h1 h2
      rw [Nat.Coprime.gcd_eq_one ha] at both
      exact (hp.not_dvd_one both).elim
    exact done
  exact done

private theorem triangle (ha : primitive a) (hb : primitive b) (hc : primitive c)
    (h : clear a b c) :
    Nat.Coprime (edge a b) (edge a c) /\ Nat.Coprime (edge a b) (edge b c) /\
      Nat.Coprime (edge a c) (edge b c) := by
  refine And.intro (incident ha h) (And.intro ?_ ?_)
  . rw [flip b a]
    apply incident hb
    intro p hp e
    rw [flip a b] at e
    exact h p hp (And.intro e.1 (And.intro e.2.2 e.2.1))
  rw [flip c a, flip c b]
  apply incident hc
  intro p hp e
  rw [flip a c, flip b c] at e
  exact h p hp (And.intro e.2.2 (And.intro e.1 e.2.1))

theorem pairwise (h : Good a b c d) :
    Nat.Coprime (X a b c d) (Y a b c d) /\
    Nat.Coprime (X a b c d) (Z a b c d) /\
    Nat.Coprime (Y a b c d) (Z a b c d) := by
  have abc := triangle h.pa h.pb h.pc h.abc
  have abd := triangle h.pa h.pb h.pd h.abd
  have acd := triangle h.pa h.pc h.pd h.acd
  have bcd := triangle h.pb h.pc h.pd h.bcd
  constructor
  . exact (abc.1.mul_right abd.2.1).mul_left (acd.2.1.symm.mul_right bcd.2.2.symm)
  constructor
  . exact (abd.1.mul_right abc.2.1).mul_left (acd.2.2.symm.mul_right bcd.2.1.symm)
  exact (acd.1.mul_right abc.2.2).mul_left (abd.2.2.symm.mul_right bcd.1.symm)

#print axioms pairwise

end PrimitiveRows
