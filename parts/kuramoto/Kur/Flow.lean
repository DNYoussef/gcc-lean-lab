import Kur.Transport

/-!
Kur.Flow: the cluster-flux inequality `flux` with offsets up to 0.005 and row density 0.712.

What is proved. `flux`: for symmetric weights in [0,1], a local minimum `a + u` of the energy where
`a` is a quarter-turn configuration (`Quarters a`) and `|u i| <= 0.005`, and every row sum at
least 0.712 n, every oscillator `k` satisfies
`p (0.712 n - p) - o (n - p - o) <= 0.0002 n^2`, where `p = sameMass a k` and `o = oppMass a k` are
the sizes of the cluster of `k` and of the opposite cluster.

Idea and route. This is the coarse version of `Kur.Fine.flux` (Kur.FineFlow), with the same proof:
the per-pair estimate `transportPair` of Kur.Transport costs 0.0004 per pair for shifts up to 0.01
(instead of 4e-8 for shifts up to 0.0001). The two stationarity sums vanish, the subtracted trace
sum can be dropped for an upper bound, and summing over the ordered pairs counts each flux term
twice, so the final error is 0.0002 n^2. Used by Kur.Gap. The explanation of the argument and
the comparison with the literature are in the header of Kur.FineFlow; we did not find this
inequality stated in the sources consulted.
-/
noncomputable section
namespace Kur
open Real Finset
set_option maxHeartbeats 1500000
variable {n : ℕ}

/-- Cluster-flux inequality (coarse version). Hypotheses: symmetric weights in [0,1], `a + u` a
local minimum of `energy A` with `a` a quarter-turn configuration and `|u i| <= 0.005`, and
`Dense A 0.712`. Conclusion, for every oscillator `k` with `p = sameMass a k` and
`o = oppMass a k`: `p (0.712 n - p) - o (n - p - o) <= 0.0002 n^2`. In words: the required-weight
term `p (0.712 n - p)` can exceed the opposite-cluster term `o (n - p - o)` by at most 0.0002 n^2. It is
the input of the elimination `eliminate` in Kur.Gap. -/
theorem flux {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hx : ∀ i, |u i| ≤ 0.005) (hd : Dense A 0.712) (k : Fin n) :
    sameMass a k * (0.712*n - sameMass a k) - oppMass a k * (n - sameMass a k - oppMass a k)
      ≤ 0.0002*(n:ℝ)^2 := by
  -- phases measured from oscillator k: x i = a i - a k is a quarter turn for every i
  let x : Vec n := fun i => a i-a k
  have c (i) : kind (x i) := hc i k
  have d (i j) : x i-x j = a i-a j := by unfold x; ring
  -- the sums of the indicators P, O over i are the cluster sizes sameMass, oppMass
  have pp : (∑ i, P (x i)) = sameMass a k := by
    exact sum_congr rfl fun i _ => by unfold P x; rw [← neg_sub (a i),cos_neg]
  have oo : (∑ i, O (x i)) = oppMass a k := by
    exact sum_congr rfl fun i _ => by unfold O x; rw [← neg_sub (a i),cos_neg]
  -- P + O + T = 1 for each i; summing gives the number of adjacent-cluster oscillators
  have tt : (∑ i, T (x i)) = n - sameMass a k - oppMass a k := by
    have z := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => (vals (c i)).2.2.2.2)
    rw [sum_add_distrib,sum_add_distrib,pp,oo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at z
    linarith
  let M : Mat n := fun i j => transTerm (A i j) (x i) (x j)
  -- pair bound from `transportPair` with shift t = u i - u j, |t| <= 0.01
  have e (i j) : M i j+M j i ≤
      A i j*(sin ((a+u) i-(a+u) j)*(sin (x i)-sin (x j))) -
      (A i j*b (cos ((a+u) i-(a+u) j))+A i j*(sin ((a+u) i-(a+u) j)*(u i-u j)))+0.0004 := by
    have v := transportPair (ha i j) (c i) (c j) (by rw [d]; exact hc i j)
      ((abs_sub (u i) (u j)).trans (by linarith [hx i,hx j]))
    rw [B,d,show a i-a j+(u i-u j)=(a+u) i-(a+u) j by simp only [Pi.add_apply];ring] at v
    unfold M
    rw [hs j i]
    linarith
  -- sum the pair bound over all (i, j)
  have f := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => e i j
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at f
  -- stationarity in the directions sin (x i) and u: both sums are 0
  have s := stationary h (fun i => sin (x i))
  have r := stationary h u
  -- trace test: the sum of A i j * b (cos (...)) is nonnegative at a local minimum
  have t := trace (second h)
  unfold traceB at t
  -- interchanging the two indices preserves the sum over ordered pairs, so the left side of the
  -- summed pair bound is 2 * sum_i sum_j M i j, which is at most 0.0004 n^2
  have w : ∑ i, ∑ j, M j i = ∑ i, ∑ j, M i j := sum_comm
  -- row bound: row i of M sums to P (x i) (row weight of i - p) - O (x i) (n - p - o); as
  -- P (x i) >= 0, replacing the row weight by 0.712 n gives a lower bound
  have low (i : Fin n) :
      P (x i)*(0.712*n - sameMass a k) - O (x i)*(n-sameMass a k-oppMass a k) ≤ ∑ j, M i j := by
    simp only [M,transTerm,← mul_sum,sum_sub_distrib,pp,tt]
    gcongr <;> first | exact (vals (c i)).1 | exact hd i
  -- add the row bounds over i, then replace the sums of P and O by p and o
  have g := sum_le_sum (s:=univ) (fun i _ => low i)
  rw [sum_sub_distrib,← sum_mul,← sum_mul,pp,oo] at g
  linarith
