import LogBound

/- Finite certificate for SG-Attainment page 1. The common scale of the
   harmonic cell masses is 1/45 and every cell has probability 1/27.
   No continuum extension or variance estimate is assumed or proved here. -/
namespace SGAttainment
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 3000000

abbrev Cell := Prod Nat (Prod Nat Nat)

def labels : List Nat :=
  [69,31,31, 31,49,49, 59,64,64,35,35,31,35,31,35,
   67,68,68,58,60,57,58,57,60,32,31,32,31,32,32,
   40,40,37,32,32,31,40,37,40,31,32,32]

def refineLevel : Nat -> List Cell -> List Cell
  | _, [] => []
  | k, (a,b,c) :: rest =>
    (a,k+1,k+2) :: (k,b,k+2) :: (k,k+1,c) :: refineLevel (k+3) rest

def cells : List Cell :=
  refineLevel 15 (refineLevel 6 (refineLevel 3 [(0,1,2)]))

def val (i : Nat) := labels[i]?.getD 0
def sq (i j : Nat) := (val i - val j)^2 + (val j - val i)^2
def energy (t : Cell) : Nat :=
  let (a,b,c) := t
  sq a b + sq b c + sq c a

def weight (t : Cell) : Nat :=
  let (a,b,c) := t
  5 * (val a + val b + val c)^2 + energy t

def weights := cells.map weight
def S := weights.sum
def Q := (cells.map energy).sum

def certified : List Nat :=
  [44182,49023,62758,83367,134626,154894,165676,198031,210127]

def lower : Nat -> Int
  | 44182 => -32447
  | 49023 => -30877
  | 62758 => -24004
  | 83367 => -8212
  | 134626 => 51257
  | 154894 => 80682
  | 165676 => 97429
  | 198031 => 151632
  | 210127 => 173246
  | _ => 0

theorem shape : And (labels.length = 42) (And (cells.length = 27)
    (cells.all (fun t => decide (t.1 < 42) && decide (t.2.1 < 42) && decide (t.2.2 < 42)) = true)) := by
  decide +kernel

theorem energy_sum : Q = 1050 := by decide +kernel
theorem weight_sum : S = 2483895 := by decide +kernel
theorem rounded_sum : (weights.map lower).sum = 439722 := by decide +kernel

lemma covered (w : Nat) (hw : Membership.mem weights w) : Membership.mem certified w := by
  have table : weights.all (fun k => certified.contains k) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp table w hw)

noncomputable section
def term (w : Nat) : Real := w * Real.log (27 * (w : Real) / S)

lemma one (w : Nat) (hw : Membership.mem certified w) : (lower w : Real) <= term w := by
  simp only [certified, List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold term
  rw [weight_sum]
  have pos : 0 < w := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_bound (by positivity)) (by positivity))
  rcases hw with h|h|h|h|h|h|h|h|h <;> subst w <;> norm_num [lower, bound]

lemma sum_le (l : List Nat)
    (h : forall w, Membership.mem l w -> Membership.mem certified w) :
    ((l.map lower).sum : Int) <= (l.map term).sum := by
  induction l with
  | nil => simp
  | cons w tail ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.cast_add]
    exact add_le_add (one w (h w (List.mem_cons_self))) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

lemma sq_real (a b : Nat) : (sq a b : Real) = ((val a : Real) - val b)^2 := by
  unfold sq
  rcases le_total (val a) (val b) with h|h
  . rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub h,
        Nat.cast_zero]
    ring
  . rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub h,
        Nat.cast_zero]
    ring

def mass (w : Nat) : Real := (w : Real) / 45

lemma harmonic_mass (a b c : Nat) :
    mass (weight (a,b,c)) = (((val a : Real) + val b + val c)/3)^2 +
      (((val a : Real) - val b)^2 + ((val b : Real) - val c)^2 +
       ((val c : Real) - val a)^2)/45 := by
  simp only [mass, weight, energy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, sq_real]
  norm_num
  ring

lemma mass_sum (l : List Nat) : (l.map mass).sum = (l.sum : Real)/45 := by
  induction l with
  | nil => simp
  | cons w rest ih => simp [ih, mass, add_div]

def meanMass := (weights.map mass).sum / 27
def entropyTerm (w : Nat) := mass w * Real.log (mass w / meanMass)

lemma expand_entropy (l : List Nat) : (l.map entropyTerm).sum = (l.map term).sum / 45 := by
  have scale (w : Nat) : mass w / meanMass = 27 * (w : Real) / S := by
    rw [meanMass, mass_sum, mass, S]
    ring
  induction l with
  | nil => simp
  | cons w rest ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, entropyTerm,
      scale, term, mass]
    ring

def projectedEntropy : Real := (weights.map entropyTerm).sum / 27
def graphEnergy : Real := (5/3)^3 * Q

theorem strict_gap :
    And (0 < graphEnergy)
      (And (8143/109375 <= projectedEntropy / graphEnergy)
        (And ((67:Real)/900 < 8143/109375) ((2:Real)/27 < 67/900))) := by
  have h := sum_le weights covered
  rw [rounded_sum] at h
  unfold projectedEntropy graphEnergy
  rw [expand_entropy, energy_sum]
  norm_num at h
  refine And.intro (by norm_num) (And.intro ?_ (by norm_num))
  norm_num
  linarith only [h]

#print axioms shape
#print axioms harmonic_mass
#print axioms strict_gap
end
end SGAttainment
