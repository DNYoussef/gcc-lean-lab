import Std

/- Equal peers, equal division within a deviating coalition, one contest.
   Use 1 <= k <= N, probability inputs in [0,1], and nonnegative loss.
   The payoff identities are algebraic and need no sign assumptions.
   No claim about coalition formation, transfers or equilibrium. -/

namespace Carse.Coalitions

def stay (N : Nat) (f b : Rat) := (1-f) / N + b

-- Quadratic contest. Subtract peer counts in the rationals.
def success (N k : Nat) (alpha rho p q : Rat) : Rat :=
  (1-p*q) * (k : Rat)^2 / ((k : Rat)^2 + (alpha*((N : Rat)-k)+rho)^2)

-- ell is the normalized loss (1-discount)*loss/value.
-- s is the fraction of the benefit available after a successful departure.
def deviation (k : Nat) (P s b ell : Rat) :=
  P * (1 / (k : Rat) + s*b) - (1-P)*ell

-- Exact criterion for a strict gain from departure, including P*s = 1.
theorem profitableIff (N k : Nat) (P f s b ell : Rat) :
    stay N f b < deviation k P s b ell <->
    (1-P*s)*b < P*(1/(k : Rat)) - (1-P)*ell - (1-f)/N := by
  unfold stay deviation
  grind

-- Equality leaves the member indifferent, so strict deterrence needs its own test.
theorem deterredIff (N k : Nat) (P f s b ell : Rat) :
    deviation k P s b ell < stay N f b <->
    P*(1/(k : Rat)) - (1-P)*ell - (1-f)/N < (1-P*s)*b := by
  unfold stay deviation
  grind

private theorem splitFee (N : Nat) (f : Rat) : (1-f)/N = 1/(N : Rat) - f/N := by
  simp only [Rat.div_def]
  grind

-- With no substitute, even a certain grand-coalition victory earns at most 1/N.
theorem grandDeterred {N : Nat} (hN : 0 < N) {P f b ell : Rat}
    (prob : P <= 1) (loss : 0 <= ell) (benefit : f / N < b) :
    deviation N P 0 b ell < stay N f b := by
  have n : 0 < (N : Rat) := Rat.natCast_pos.mpr hN
  have unit : 0 < 1 / (N : Rat) := (Rat.lt_div_iff n).mpr (by grind)
  have slack := Rat.mul_le_mul_of_nonneg_right prob (show 0 <= 1 / (N : Rat) by grind)
  have risk := Rat.mul_nonneg (show 0 <= 1-P by grind) loss
  apply (deterredIff N N P f 0 b ell).mpr
  rw [splitFee]
  grind

-- Certain success and a perfect substitute eliminate the incentive effect of b.
theorem fullSubstitution {N : Nat} (hN : 0 < N) {f : Rat} (fee : 0 < f)
    (b ell : Rat) : stay N f b < deviation N 1 1 b ell := by
  have n : 0 < (N : Rat) := Rat.natCast_pos.mpr hN
  have gain : 0 < f / N := (Rat.lt_div_iff n).mpr (by grind)
  apply (profitableIff N N 1 f 1 b ell).mpr
  rw [splitFee]
  grind

-- With an imperfect chance of success, switching s alone can reverse a choice.
-- Here b = 1/100 exceeds f/N = 1/200 and P = 99/100.
theorem substituteReversal :
    let P := success 4 4 1 0 (1/50) (1/2)
    let member := stay 4 (1/50) (1/100)
    deviation 4 P 0 (1/100) (1/200) < member /\
    member < deviation 4 P 1 (1/100) (1/200) := by decide +kernel

def netGain (k : Nat) (rho : Rat) :=
  deviation k (success 4 k 1 rho (1/20) (1/2)) 0 0 (1/200) - stay 4 (1/100) 0

theorem hiddenCoalition :
    netGain 1 (1/2) < 0 /\ netGain 2 (1/2) < 0 /\
    netGain 3 (1/2) = 57/5000 /\ 0 < netGain 3 (1/2) /\
    netGain 4 (1/2) < 0 := by decide +kernel

theorem allSizesDeterred (k : Nat) (lo : 1 <= k) (hi : k <= 4) :
    netGain k 1 < 0 /\ netGain k 2 < 0 := by
  have casesK : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 := by omega
  rcases casesK with h | h | h | h <;> subst k <;> decide +kernel

end Carse.Coalitions
