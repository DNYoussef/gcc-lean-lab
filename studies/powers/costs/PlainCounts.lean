import Ordinary
import TimePowers

namespace PlainCounts
open Ordinary
open TimePowers (exactY target)

-- Scaled by S = 10^9. Each row gives bounds for the initial power,
-- midpoint state, midpoint power and next state. Ordinary.step checks
-- both fifth-power comparisons and both advances in integer arithmetic.
theorem enclosure3 : Box 1061376437 1061376440 (endpoint 3) := by
  have h0 := start 3
  have h1 := Ordinary.step 1000000000 1000000001 1010416666 1010416667
    993801617 993801618 1020704200 1020704201 h0 (by decide)
  have h2 := Ordinary.step 987779613 987779615 1030993570 1030993572
    981852896 981852898 1041159468 1041159470 h1 (by decide)
  have h3 := Ordinary.step 976089515 976089517 1051327067 1051327070
    970414532 970414535 1061376437 1061376440 h2 (by decide)
  exact h3

theorem enclosure5 : Box 1061377982 1061377987 (endpoint 5) := by
  have h0 := start 5
  have h1 := Ordinary.step 1000000000 1000000001 1006250000 1006250001
    996268648 996268650 1012453358 1012453359 h0 (by decide)
  have h2 := Ordinary.step 992601631 992601633 1018657118 1018657120
    988970153 988970155 1024815484 1024815486 h1 (by decide)
  have h3 := Ordinary.step 985400078 985400080 1030974234 1030974237
    981863944 981863947 1037088783 1037088786 h2 (by decide)
  have h4 := Ordinary.step 978386467 978386469 1043203698 1043203702
    974941434 974941438 1049275550 1049275554 h3 (by decide)
  have h5 := Ordinary.step 971552485 971552488 1055347753 1055347758
    968194575 968194578 1061377982 1061377987 h4 (by decide)
  exact h5

theorem fail3 : exactY < 1000000 * |endpoint 3 - exactY| := by
  have h := enclosure3
  norm_num [Box, S] at h
  linarith only [target.1, h.2, neg_le_abs (endpoint 3 - exactY)]

theorem pass5 : 1000000 * |endpoint 5 - exactY| <= exactY := by
  have h := enclosure5
  norm_num [Box, S] at h
  have low : endpoint 5 <= exactY := by linarith only [target.1, h.2]
  rw [abs_of_nonpos (sub_nonpos.mpr low)]
  linarith only [target.2, h.1]

end PlainCounts

#print axioms PlainCounts.fail3
#print axioms PlainCounts.pass5
