import Std

/- A Fuller Explanation, chapter 13, Figure 13-9. This tests the reading
   "one sign in each octant". The short axis stays distinguished.
   Unobserved internal states of the AAB pieces have no representation
   in this test. -/
set_option autoImplicit false

namespace Fuller.Coupler

-- Four sites in each of two rings. Each nibble is a cyclic sign word.
-- A quarter turn advances each site by one. Rotation by a half turn
-- about a horizontal axis exchanges rings and reverses their order.
def turn (n : Nat) := 2 * (n % 8) + n / 8
def reverse4 (n : Nat) := n%2 + 8*(n/2%2) + 4*(n/4%2) + 2*(n/8)
def rotate (n : Nat) := turn (n%16) + 16 * turn (n/16)
def flip (n : Nat) := reverse4 (n/16) + 16 * reverse4 (n%16)
def ring (n : Nat) := [n, rotate n, rotate (rotate n), rotate (rotate (rotate n))]
def orbit (n : Nat) := ring n ++ ring (flip n)
def representative (n : Nat) := (orbit n).foldl min n
def classes := (List.range 256).filter fun n => representative n == n
def ones (n : Nat) := n%2 + n/2%2 + n/4%2 + n/8
def count (n : Nat) := ones (n%16) + ones (n/16)
def byCount (k : Nat) := (classes.filter fun n => count n == k).length

-- Reflect across the equatorial plane. Exchange octants across the
-- plane and interchange the two mirror labels in every octant.
def mirror (n : Nat) := 255 - (n/16 + 16 * (n%16))
def partner (n : Nat) := representative (mirror n)
def selfMirror := classes.filter fun n => partner n == n

set_option maxHeartbeats 3000000 in
theorem complete :
    (List.range 256).all (fun n =>
      (orbit n).all fun m => m < 256 && count m == count n &&
        representative m == representative n && partner m == partner n) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem census :
    classes.length = 43 /\ (List.range 9).map byCount = [1,1,6,7,13,7,6,1,1] := by
  decide +kernel

theorem noFourPerCount :
    Not (forall k : Nat, k <= 8 -> byCount k = 4) := by
  intro h
  have impossible : Ne (byCount 0) 4 := by decide +kernel
  exact impossible (h 0 (by decide))

set_option maxHeartbeats 3000000 in
theorem reflected :
    classes.all (fun n => partner (partner n) == n && classes.contains (partner n)) = true /\
    selfMirror.length = 9 /\ selfMirror.all (fun n => count n == 4) = true /\
    (classes.filter fun n => n < partner n).length = 17 := by
  decide +kernel

-- Changing every sign without moving any position is a different test.
theorem complementCount :
    (classes.filter fun n => representative (255-n) == n).length = 11 := by
  decide +kernel

end Fuller.Coupler
