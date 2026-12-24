import Points
import Mathlib.Data.Nat.GCD.Basic

namespace CanonicalRows
open Points

private theorem clear_of_unit {a b : ZRow} (hab : edge a b = 1) (c : ZRow) :
    clear a b c := by
  intro p hp h
  exact hp.not_dvd_one (by rw [<- hab]; exact h.1)

theorem from_sum {u v : Nat} (hu : 0 < u) (hv : 0 < v) (hc : Nat.Coprime u v) :
    Exists fun a : ZRow => Exists fun b : ZRow => Exists fun c : ZRow =>
    Exists fun d : ZRow => Good a b c d /\ height a b c d = u+v /\
      product a b c d = u*v*(u+v) := by
  let a : ZRow := (1, 0)
  let b : ZRow := (0, 1)
  let c : ZRow := (1, 1)
  let d : ZRow := (Int.ofNat (u+v), u)
  have ab : edge a b = 1 := rfl
  have ac : edge a c = 1 := rfl
  have bc : edge b c = 1 := rfl
  have ad : edge a d = u := by simp [edge, det, a, d]
  have bd : edge b d = u + v := by simp [edge, det, b, d]; omega
  have cd : edge c d = v := by simp [edge, det, c, d]
  refine Exists.intro a (Exists.intro b (Exists.intro c (Exists.intro d ?_)))
  constructor
  next =>
    refine { pa := by unfold primitive; decide
             pb := by unfold primitive; decide
             pc := by unfold primitive; decide
             pd := ?_
             ab := by decide
             ac := by decide
             ad := by rw [ad]; exact hu
             bc := by decide
             bd := by rw [bd]; omega
             cd := by rw [cd]; exact hv
             abc := clear_of_unit ab c
             abd := clear_of_unit ab d
             acd := clear_of_unit ac d
             bcd := clear_of_unit bc d }
    exact Nat.coprime_self_add_left.mpr hc.symm
  simp only [height, product, X, Y, Z, ab, ac, bc, ad, bd, cd, one_mul, mul_one]
  constructor
  next => omega
  ac_rfl

end CanonicalRows

#print axioms CanonicalRows.from_sum
