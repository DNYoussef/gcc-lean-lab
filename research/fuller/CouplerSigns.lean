import Belief

/-! Eight binary signs on two square layers. Codes 0 through 255 use
four low bits for one layer and four high bits for the other, in the
same cyclic order when seen from above. Only sign labels are counted.
The counts test minimality against the listed images. They do not
prove that the lists describe complete group orbits. -/
set_option autoImplicit false
namespace Fuller.Coupler

def quarter (a : Nat) := 2 * (a % 8) + a / 8
def turn (x : Nat) := quarter (x % 16) + 16 * quarter (x / 16)
def swap (x : Nat) := x / 16 + 16 * (x % 16)
def reverseFour (a : Nat) :=
  8 * (a % 2) + 4 * (a / 2 % 2) + 2 * (a / 4 % 2) + a / 8

/-- A half turn about a horizontal axis reverses order and exchanges layers. -/
def flip (x : Nat) := reverseFour (x / 16) + 16 * reverseFour (x % 16)
def around (x : Nat) := [x, turn x, turn (turn x), turn (turn (turn x))]
def proper (x : Nat) := around x ++ around (flip x)
def mirrors (x : Nat) := proper x ++ proper (swap x)
def handed (x : Nat) := proper x ++ proper (255 - swap x)

/-- Alternative model with one cyclic list of eight positions. -/
def step (x : Nat) := 2 * (x % 128) + x / 128
def ringFour (x : Nat) := [x, step x, step (step x), step (step (step x))]
def necklace (x : Nat) := ringFour x ++ ringFour (swap x)

def reps (moves : Nat -> List Nat) :=
  (List.range 256).filter fun x => (moves x).all fun y => decide (x <= y)

def weight (x : Nat) := ((List.range 8).map fun i => x / 2^i % 2).sum
def profile (moves : Nat -> List Nat) :=
  (List.range 9).map fun n => ((reps moves).filter fun x => weight x == n).length

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem rotations : (reps proper).length = 43 /\
    profile proper = [1,1,6,7,13,7,6,1,1] := by decide +kernel

theorem reflections : (reps mirrors).length = 34 /\
    profile mirrors = [1,1,5,5,10,5,5,1,1] := by decide +kernel

theorem reversing_signs : (reps handed).length = 26 := by decide +kernel

theorem cyclic : (reps necklace).length = 36 /\
    profile necklace = [1,1,4,7,10,7,4,1,1] := by decide +kernel

open Fuller.Belief

/-- With the number of positive signs known to both parties, the
encoder and decoder can depend on that count. Each group has as
many possible labels as it has distinct representatives. -/
def fits (counts : List Nat) (k : Nat) :=
  forall n, Membership.mem counts n -> Enough (Fin n) k

theorem budget (k : Nat) :
    (Enough (Fin (reps proper).length) k <-> 6 <= k) /\
    (fits (profile proper) k <-> 4 <= k) := by
  rw [rotations.1, rotations.2]
  have pow (n : Nat) : 2^n <= 2^k <-> n <= k :=
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)
  constructor
  . rw [capacity, Fintype.card_fin]
    have a : k <= 5 -> 2^k <= 32 := fun h => Nat.pow_le_pow_right (by decide : 0 < 2) h
    have b := pow 6
    norm_num at b
    omega
  . unfold fits
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    . intro h
      have t := (capacity (Fin 13) k).mp (h 13 (by decide))
      rw [Fintype.card_fin] at t
      have a : k <= 3 -> 2^k <= 8 := fun h => Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    . intro h n hn
      have pos : 0 < n := by omega
      letI : NeZero n := {out := Nat.ne_of_gt pos}
      rw [capacity,Fintype.card_fin]
      have a := (pow 4).mpr h
      norm_num at a
      omega

end Fuller.Coupler
