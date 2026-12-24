import Carse.Core

noncomputable section
namespace FloorGap
open Carse.Core Carse.Alignment.RatchetAndCore

def claims : Claims := Claims.mk (2/5) (2/5) 0 (2/5) (2/5) (2/5)
def split : Split := Split.mk (2/5) (2/5) (1/5)

theorem attainable : Safe 1 (1/5) claims split := by
  norm_num [Safe, InCore3, claims, split]

theorem ordinary : Five 1 claims.c claims := by
  apply (feasible 1 claims.c claims).mp
  exact Exists.intro split (by norm_num [Safe, InCore3, claims, split])

theorem pair_passes : (1/4 : Real) < 1 - claims.ab := by
  norm_num [claims]

theorem solos_fail : 1 - claims.a - claims.b < (1/4 : Real) := by
  norm_num [claims]

theorem floor_gap : Not (Exists fun p => Safe 1 (1/4) claims p) := by
  intro h
  have bounds := (floorIff 1 (1/4) claims).mp ((feasible 1 (1/4) claims).mp h)
  exact (not_le_of_gt solos_fail) bounds.2.2

theorem pair_suffices (V f : Real) (v : Claims)
    (ordinaryCore : Five V v.c v) (h : v.a + v.b <= v.ab) :
    (Exists fun p => Safe V f v p) <-> f <= V - v.ab := by
  rw [feasible, floorIff]
  constructor
  . intro tests
    exact tests.2.1
  . intro pair
    exact And.intro ordinaryCore (And.intro pair (by linarith))

end FloorGap
#print axioms FloorGap.attainable
#print axioms FloorGap.ordinary
#print axioms FloorGap.pair_passes
#print axioms FloorGap.solos_fail
#print axioms FloorGap.floor_gap
#print axioms FloorGap.pair_suffices
