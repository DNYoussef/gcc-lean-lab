import Connections.Jitterbug.NonOverlap

/-! A common circumradius as a measurement of the prescribed jitterbug
path. Section 1033.123 is tested only on its cuboctahedron-to-octahedron
leg. The 24 bars, six extra pairs and the radii are different observables. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Radius
open Connections.Jitterbug CrossMath.Rigidity CrossMath.Struts

def radiusSq (t : Real) : Real :=
  (1-t)^2 + long (1-t)^2

theorem common (t : Real) (i : Fin 12) :
    jitter t i 0 ^ 2 + jitter t i 1 ^ 2 + jitter t i 2 ^ 2 = radiusSq t := by
  fin_cases i <;> norm_num [jitter, config, radiusSq, Matrix.cons_val_two] <;> ring

theorem gap_formula {t : Real} (h0 : 0 <= t) (h1 : t <= 1) :
    radiusSq t = 2 - (long (1-t) - (1-t))^2 := by
  unfold radiusSq
  have h := long_rel (a := 1-t) (by nlinarith)
  linarith

/-- The radius alone orders the frames along this leg. -/
theorem decreases {s t : Real} (hs : 0 <= s) (hst : s < t) (ht : t <= 1) :
    radiusSq t < radiusSq s := by
  have hs1 : s <= 1 := by linarith
  have ht0 : 0 <= t := by linarith
  have h : Real.sqrt (4-3*(1-s)^2) <= Real.sqrt (4-3*(1-t)^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hp : 0 <= long (1-s) - (1-s) :=
    sub_nonneg.mpr (le_long (by linarith) (by linarith))
  have hlt : long (1-s) - (1-s) < long (1-t) - (1-t) := by
    unfold long
    linarith
  rw [gap_formula ht0 ht, gap_formula hs hs1]
  nlinarith

theorem endpoints : radiusSq 0 = 2 /\ radiusSq 1 = 1 := by
  norm_num [radiusSq, long_one, long_zero]

theorem radius_ico :
    radiusSq icoTime = 1 + Real.goldenRatio / 2 := by
  have ha : 1 - icoTime = Real.sqrt 2 / 2 := by unfold icoTime; ring
  have h := long_rel (a := 1 - icoTime) (by
    rw [ha]
    nlinarith [sqrt_two_facts.1])
  unfold radiusSq
  rw [ha, long_ico] at h
  rw [ha, long_ico]
  have sq := sqrt_two_facts.1
  linear_combination h + Real.goldenRatio / 4 * sq

/-- A radius measurement tests all 66 equal-ball constraints on this path.
The ball diameter is the common bar length, and touching is allowed. -/
theorem overlap_test {t : Real} (h0 : 0 <= t) (h1 : t <= 1) :
    NonOverlap (jitter t) <-> 1 + Real.goldenRatio / 2 <= radiusSq t := by
  rw [nonOverlap_iff h0 h1, <- radius_ico]
  constructor
  . intro h
    rcases h.eq_or_lt with he | hl
    . exact le_of_eq (congrArg radiusSq he.symm)
    . exact (decreases h0 hl icoTime_mem.2).le
  . intro h
    exact le_of_not_gt (fun hl => (decreases icoTime_mem.1 hl h1).not_ge h)

theorem bars_blind {s t : Real} (hs : 0 <= s) (hst : s < t) (ht : t <= 1) :
    radiusSq t < radiusSq s /\
    forall k : Fin 24, lengthSq (jitter t) (unbraced k).1 (unbraced k).2 =
      lengthSq (jitter s) (unbraced k).1 (unbraced k).2 := by
  refine And.intro (decreases hs hst ht) ?_
  intro k
  rw [jitter_bar (by linarith) ht, jitter_bar hs (by linarith)]

end Fuller.Radius

#print axioms Fuller.Radius.common
#print axioms Fuller.Radius.decreases
#print axioms Fuller.Radius.endpoints
#print axioms Fuller.Radius.radius_ico
#print axioms Fuller.Radius.overlap_test
#print axioms Fuller.Radius.bars_blind
