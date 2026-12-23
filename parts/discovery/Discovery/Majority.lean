/- Majority stage of experiments/snapshot-ring/sim.py:bit, after thresholding.
   None is an erasure. The error budget counts retained votes on the wrong
   side. This does not verify the physical threshold or floating point. -/
namespace Discovery.Ring

def majorityBit (xs : List (Option Bool)) : Option Bool :=
  let kept := xs.length - xs.count none
  let twice := 2 * xs.count (some true)
  if kept < twice then some true else if twice < kept then some false else none

private theorem vote_partition (xs : List (Option Bool)) :
    xs.count none + xs.count (some false) + xs.count (some true) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    match x with
    | none | some false | some true =>
      simp
      omega

/-- With at most e erasures and t wrong votes, each channel recovers
its intended bit whenever it has strictly more than e + 2*t trials. -/
theorem majorityBit_correct (xs : List (Option Bool)) (bit : Bool) (e t : Nat)
    (missing : xs.count none <= e) (wrong : xs.count (some (!bit)) <= t)
    (budget : e + 2 * t < xs.length) : majorityBit xs = some bit := by
  have h := vote_partition xs
  unfold majorityBit
  cases bit <;> simp only [Bool.not_false, Bool.not_true] at wrong
  next => rw [if_neg (by omega), if_pos (by omega)]
  next => rw [if_pos (by omega)]

example : majorityBit [some true, none, some false] = none := by decide
example : majorityBit [some true, none, some false, some false] = some false := by decide

example : majorityBit [] = none := by decide
example : majorityBit [none, none] = none := by decide
example : majorityBit [some true, none, some false, some true] = some true := by decide

end Discovery.Ring
