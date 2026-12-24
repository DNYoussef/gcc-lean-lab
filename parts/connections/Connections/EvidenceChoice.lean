import Std

/-! # A repeat or a fresh test

The first test is fixed. On each branch, choose one more test, see its
answer, then predict a binary class. Loss is one per error. The four
joint count tables are inputs to the argument. For the probability
interpretation assume d positive and k <= d. A repeat copies with
probability k/d. See Decisions.md for the derivation. -/

set_option autoImplicit false
namespace Connections.EvidenceChoice

-- Joint masses in units of 1/(250*d), where t = k/d.
-- Each pair gives the B and non-B counts respectively.
abbrev Mass := Prod Nat Nat
abbrev Table := Prod Mass Mass

/-- Counts on the first-positive branch under a possibly copied repeat.
The two rows correspond to positive and negative second answers. -/
def repeatPos (d k : Nat) : Table :=
  ((4*(5*k + 4*(d-k)), 9*(5*k + (d-k))), (4*(d-k), 9*4*(d-k)))

def repeatNeg (d k : Nat) : Table :=
  ((4*(d-k), 36*(d-k)), (5*k + (d-k), 36*(5*k + 4*(d-k))))

def freshPos (d : Nat) : Table := ((4*d,0), (4*4*d,9*5*d))
def freshNeg (d : Nat) : Table := ((d,0), (4*d,36*5*d))

def err (m : Mass) (guessB : Bool) := if guessB then m.2 else m.1
def risk (r : Table) (p : Bool -> Bool) := err r.1 (p true) + err r.2 (p false)
def best (r : Table) := min r.1.1 r.1.2 + min r.2.1 r.2.2

/-- Taking the smaller error count separately in each row is attainable
by a single deterministic rule and minimizes loss over all such rules. -/
theorem attainable (r : Table) :
    (exists p, risk r p = best r) /\ (forall p, best r <= risk r p) := by
  constructor
  . refine Exists.intro (fun b => if b then decide (r.1.2 < r.1.1)
      else decide (r.2.2 < r.2.1)) ?_
    simp [risk, err, best]
    split <;> split <;> omega
  . intro p
    unfold risk err best
    split <;> split <;> omega

variable {d k : Nat}

/-- Repeating and observing two positives switches the favored class at 7/32. -/
theorem majority (h : k <= d) :
    let m := (repeatPos d k).1
    (m.2 < m.1 <-> 32*k < 7*d) /\ (m.2 = m.1 <-> 32*k = 7*d) /\
    (m.1 < m.2 <-> 7*d < 32*k) := by
  simp only [repeatPos]
  omega

theorem costs (h : k <= d) :
    best (repeatPos d k) = min (13*d + 32*k) (20*d) /\
    best (freshPos d) = 16*d /\
    best (repeatNeg d k) = 5*d /\
    best (freshNeg d) = 4*d := by
  unfold best repeatPos repeatNeg freshPos freshNeg
  simp only
  omega

/-- Before observing the second answer the test preference switches at 3/32
on the positive branch. The fresh test always wins on the negative branch. -/
theorem choice (hd : 0 < d) (h : k <= d) :
    let a := best (repeatPos d k)
    let u := best (freshPos d)
    (a < u <-> 32*k < 3*d) /\ (a = u <-> 32*k = 3*d) /\
    (u < a <-> 3*d < 32*k) /\ best (freshNeg d) < best (repeatNeg d k) := by
  have := costs h
  dsimp only
  omega

/-- Minimal count of errors when the second test may depend on the first answer. -/
def total (d k : Nat) :=
  min (best (repeatPos d k)) (best (freshPos d)) +
  min (best (repeatNeg d k)) (best (freshNeg d))

theorem optimum (h : k <= d) : total d k = min (17*d + 32*k) (20*d) := by
  have := costs h
  unfold total
  omega

theorem separation :
    (repeatPos 8 1).1.2 < (repeatPos 8 1).1.1 /\
    best (freshPos 8) < best (repeatPos 8 1) := by decide

def mass (r : Table) := r.1.1 + r.1.2 + r.2.1 + r.2.2

/-- Preserve the class labels when summing over second answers. -/
def columns (r : Table) : Mass := (r.1.1 + r.2.1, r.1.2 + r.2.2)

theorem classMarginals (h : k <= d) :
    columns (repeatPos d k) = (20*d,45*d) /\
    columns (freshPos d) = (20*d,45*d) /\
    columns (repeatNeg d k) = (5*d,180*d) /\
    columns (freshNeg d) = (5*d,180*d) := by
  simp only [columns, repeatPos, repeatNeg, freshPos, freshNeg, Prod.mk.injEq]
  omega

/-- Count matching answers when both first-answer branches use the repeat. -/
theorem agreementCount (h : k <= d) :
    let positive := (repeatPos d k).1
    let negative := (repeatNeg d k).2
    positive.1 + positive.2 + negative.1 + negative.2 = 170*d + 80*k := by
  simp only [repeatPos, repeatNeg]
  omega

/-- The two follow-ups allocate the same joint mass to each first answer. -/
theorem branchMass (h : k <= d) :
    mass (repeatPos d k) = 65*d /\ mass (freshPos d) = 65*d /\
    mass (repeatNeg d k) = 185*d /\ mass (freshNeg d) = 185*d := by
  unfold mass repeatPos repeatNeg freshPos freshNeg
  simp only
  omega

end Connections.EvidenceChoice
