import CopyGap
import SoftDisagreement

/- Scalar identities for a finite direct sum with strictly positive block norms. -/
namespace DirectSumGap
open Finset Real CrossMath.Maslov SoftDisagreement
variable {A : Type} {s : Finset A} {theta w : Real} {F : A -> Real}
    (hs : s.Nonempty) (ht : 0 < theta) (pos : forall i, Membership.mem s i -> 0 < F i)

include ht pos in
private theorem term (i : A) (hi : Membership.mem s i) :
    exp (theta * log (F i) / (theta/2)) = (F i)^2 := by
  rw [show theta * log (F i) / (theta/2) = log (F i) + log (F i) by field_simp; ring,
    exp_add, exp_log (pos i hi), sq]

include ht pos in
private theorem partition :
    s.sum (fun i => exp (theta * log (F i) / (theta/2))) = s.sum (fun i => (F i)^2) :=
  sum_congr rfl (term ht pos)

include hs ht pos in
theorem norm_score :
    finiteSoft s (fun i => theta * log (F i)) (theta/2) =
      theta * log (sqrt (s.sum fun i => (F i)^2)) := by
  have h := sum_pos (s := s) (f := fun i => (F i)^2)
    (fun i hi => sq_pos_of_pos (pos i hi)) hs
  rw [finiteSoft, partition ht pos, log_sqrt h.le]
  ring

include ht pos in
theorem norm_weight (i : A) (hi : Membership.mem s i) :
    weight s (theta/2) (fun j => theta * log (F j)) i =
      (F i)^2 / s.sum (fun j => (F j)^2) := by
  rw [weight, term ht pos i hi, partition ht pos]

variable (hw : 0 < w) (x z : A -> Real)

include hs ht pos hw in
theorem decomposition :
    let r := weight s (w+theta/2) z
    let g := weight s w x
    let f := fun i => (F i)^2 / s.sum (fun j => (F j)^2)
    CopyGap.gap (finiteSoft s x w) (finiteSoft s z (w+theta/2))
      (sqrt (s.sum fun i => (F i)^2)) theta =
      s.sum (fun i => r i * CopyGap.gap (x i) (z i) (F i) theta) +
      w * D s r g + theta/2 * D s r f := by
  dsimp only [CopyGap.gap]
  rw [<- norm_score hs ht pos, gap_identity hs hw (half_pos ht)]
  congr 2
  unfold D
  apply sum_congr rfl
  intro i hi
  rw [norm_weight ht pos i hi]

include hs ht pos hw in
theorem zero_iff (bound : forall i, Membership.mem s i -> z i <= x i + theta * log (F i)) :
    let r := weight s (w+theta/2) z
    CopyGap.gap (finiteSoft s x w) (finiteSoft s z (w+theta/2))
      (sqrt (s.sum fun i => (F i)^2)) theta = 0 <->
    forall i, Membership.mem s i ->
      And (z i = x i + theta * log (F i))
        (And (r i = weight s w x i) (r i = (F i)^2 / s.sum (fun j => (F j)^2))) := by
  dsimp only [CopyGap.gap]
  rw [<- norm_score hs ht pos]
  refine Iff.trans (gap_zero_iff hs hw (half_pos ht) x _ z bound) ?_
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [norm_weight ht pos i hi]

#print axioms norm_score
#print axioms norm_weight
#print axioms decomposition
#print axioms zero_iff
end DirectSumGap

