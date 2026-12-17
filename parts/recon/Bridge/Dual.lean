import Bridge.Entropy
import Discovery.Code240

/-! Recover the log partition as the exact best entropy-plus-price score,
including boundary distributions. Its slack on positive profiles is the
very same relative entropy used in the resistance theorem.

What this file proves, in plain words. For a nonempty finite set `s` of indices and
real scores `x i`, the "log partition" is `log (sum of exp (x i))`. The file shows
that it is the largest value of `sum w i * (x i - log (w i))` over all weight
vectors `w` that are nonnegative on `s` and add up to 1 there (`maximum`), and that it is
attained at the Gibbs weights `exp (x i) / Z` (the "softmax" of `x`). For a
positive probability vector `p` the shortfall from the maximum is exactly the
relative entropy of `p` with respect to the Gibbs weights (`exact_gap`). Finally
`contact_gap` combines this with the entropy-dissipation inequality of
`Discovery.Code240` for the contact graph of an optimal 240-vector code: the
shortfall, times 3248/15, is at most half the sum of the dissipation terms
`(u j - u i) * (log (u j) - log (u i))` over ordered contact pairs (each undirected
contact counted twice, so the sum with each counted once), where `u` is the
density of `p` with respect to the Gibbs weights.

Idea of the argument. The identity `exact_gap` is a short computation: write
`log Z` as `sum p i * log Z` (since `p` adds to 1), and use
`log (gibbs i) = x i - log Z`. The upper bound in `maximum` uses, for each `i`,
the pointwise inequality `Bridge.Entropy.entry` with prior 1 (a consequence of
`log y <= y - 1`), whose square-root residual is nonnegative and can be dropped,
then adds over `i`.

Route compared with the literature. [BoydVandenberghe2004] (Example 3.25, p. 93;
opened) compute the conjugate of log-sum-exp: the stationary-point
calculation applies to the interior of the probability simplex, and the conjugate is the
negative entropy on the simplex (extended to the boundary with 0 log 0 = 0), infinite
outside it. Combining that with their general fact (Section 3.3, p. 94) that a closed
convex function equals its conjugate of the conjugate gives the supremum form of
`maximum`. Our route is different: we prove the maximum directly,
by one pointwise inequality summed over the index set, and exhibit the maximiser
by the exact gap identity, with no appeal to conjugacy. The soft maximum is the
`h = 1` case of the Maslov operation of [Litvinov2005] (section 2), iterated over
the finite index set.

References.
[BoydVandenberghe2004] S. Boyd and L. Vandenberghe, "Convex Optimization",
Cambridge University Press, 2004, doi:10.1017/CBO9780511804441.
[Litvinov2005] G. L. Litvinov, "The Maslov Dequantization, Idempotent and
Tropical Mathematics: a Very Brief Introduction", arXiv:math/0501038, 2005.
-/

/-!
References. `maximum` is the maximum formula for log-sum-exp: log sum exp x is the
maximum over probability vectors w of sum w (x - log w), boundary included,
with zero-weight summands defined by continuity.
Equivalently, the convex conjugate of log-sum-exp is the negative entropy on
the probability simplex: Example 3.25 (p. 93) of [BoydVandenberghe2004].
-/
noncomputable section
namespace Bridge.Dual
open Real Finset GK GK.EntropyMixing Bridge.Entropy

variable {I : Type*}

/-- The score `sum w i * (x i - log (w i))` over the indices in `s`. For probability weights
on `s` it is the expected score plus the entropy of `w`. A zero weight contributes 0, since
Lean defines `log 0 = 0`. -/
def value (s : Finset I) (x w : I → ℝ) := ∑ i ∈ s, w i * (x i - log (w i))

/-- The partition sum `sum of exp (x i)` over `s`. -/
def Z (s : Finset I) (x : I → ℝ) := ∑ i ∈ s, exp (x i)

/-- The partition sum of a nonempty finite set is positive: a sum of positive terms. -/
theorem partition {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) :
    0 < Z s x := sum_pos (fun _ _ => exp_pos _) hs

/-- The Gibbs (softmax) weights `exp (x i) / Z`, as positive numbers. -/
def gibbs {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (i : I) : Pos :=
  ⟨exp (x i)/Z s x, div_pos (exp_pos _) (partition hs x)⟩

/-- The Gibbs weights on `s` add up to 1 over `s`: the numerators add up to the common
denominator `Z`. -/
theorem probability {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) :
    ∑ i ∈ s, (gibbs hs x i).val = 1 := by
  change (∑ i ∈ s, exp (x i)/Z s x) = 1
  -- pull the common denominator `Z` out of the sum; the numerators add up to `Z` itself
  rw [← Finset.sum_div]
  exact div_self (partition hs x).ne'

/-- The logarithm of the Gibbs weight: `log (exp (x i) / Z) = x i - log Z`. -/
theorem log_gibbs {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (i : I) :
    log (gibbs hs x i).val = x i - log (Z s x) := by
  rw [gibbs, log_div (exp_pos _).ne' (partition hs x).ne', log_exp]

/-- The exact gap. For positive weights `p` adding to 1, the soft maximum (`log Z`) minus
the score of `p` equals the relative entropy of `p` with respect to the Gibbs weights.
So the gap is nonnegative and zero exactly when `p i` equals the Gibbs weight for every `i`
in `s` (since `log y < y - 1` for positive `y != 1`). -/
theorem exact_gap {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (p : I → Pos)
    (hp : ∑ i ∈ s, (p i).val = 1) :
    GK.Maslov.smoothMax 1 s x - value s x (fun i => (p i).val) =
    Observations.Flux.kl s p (gibbs hs x) := by
  have z : GK.Maslov.smoothMax 1 s x = log (Z s x) := by
    simp [GK.Maslov.smoothMax,Z]
  -- rearrange to `log Z = kl + value` and merge the two sums into one sum over i
  rw [z,sub_eq_iff_eq_add,Observations.Flux.kl,value,← sum_add_distrib]
  calc
    -- `log Z = sum p i * log Z` because the weights add up to 1
    log (Z s x) = ∑ i ∈ s, (p i).val * log (Z s x) := by rw [← sum_mul,hp,one_mul]
    -- termwise the summand is `p i * (x i - log (gibbs i))`, which is `p i * log Z`
    -- by `log_gibbs`
    _ = _ := sum_congr rfl fun i _ => by rw [log_gibbs]; ring

/-- The maximum formula for log-sum-exp, boundary included. For a nonempty finite set `s`, the
soft maximum `log Z` is the greatest value of `sum w i * (x i - log (w i))` over all weight
vectors `w` with `w i >= 0` on `s` and total 1 over `s`. It is attained at the Gibbs
weights. -/
theorem maximum {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) :
    IsGreatest {t | ∃ w : I → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
       value s x w = t} (GK.Maslov.smoothMax 1 s x) := by
  have hp := probability hs x
  constructor
  -- the value `log Z` is attained at the Gibbs weights: by `exact_gap` the gap there is
  -- the relative entropy of the Gibbs weights with themselves, which is 0
  · refine ⟨fun i => (gibbs hs x i).val, fun i _ => (gibbs hs x i).property.le,hp,?_⟩
    have z := exact_gap hs x (gibbs hs x) hp
    symm
    apply sub_eq_zero.mp
    simpa [Observations.Flux.kl] using z
  -- upper bound: for any weights w (zeros allowed), bound each term of the sum
  · rintro t ⟨w,hw,m,rfl⟩
    -- termwise: `w (x - log w) <= w log Z + g - w` where `g` is the Gibbs weight. This is
    -- `Bridge.Entropy.entry` with prior 1: it says `w (x - log w)` plus the square
    -- `(sqrt w - sqrt g)^2` is at most that bound, and the square is nonnegative, so
    -- linarith may combine the two facts
    have t (i : I) (hi : i ∈ s) :
        w i * (x i - log (w i)) ≤ w i*log (Z s x) + (gibbs hs x i).val - w i := by
      have k := entry (x i) (show (0:ℝ) ≤ 1 by norm_num) (hw i hi)
        (partition hs x) (by norm_num)
      have z := sq_nonneg (√(w i) - √((gibbs hs x i).val))
      simp only [Entropy.residual,model,reward,eta,log_one,mul_zero,one_mul,zero_add] at k
      simp only [gibbs] at z ⊢
      linarith only [k,z]
    -- add over i: the right sides add up to `(sum w) log Z + sum g - sum w = log Z`
    -- because both `w` and the Gibbs weights add up to 1
    have q := sum_le_sum t
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,m,hp] at q
    simpa [value, GK.Maslov.smoothMax,Z] using q

/-- The density `p i / q i` of `p` with respect to `q`, as a positive number. -/
def ratio (p q : I → Pos) (i : I) : Pos :=
  ⟨(p i).val/(q i).val, div_pos (p i).property (q i).property⟩

/-- If the positive weights `p` and `q` each add up to 1 over `s`, then `ratio p q` is a
density with respect to the probability `q` over `s`: `sum q i * (p i / q i) = sum p i = 1`
since each product `q i * (p i / q i)` equals `p i`. -/
theorem normalized (s : Finset I) (p q : I → Pos)
    (hp : ∑ i ∈ s, (p i).val = 1) (hq : ∑ i ∈ s, (q i).val = 1) :
    Normalized s (fun i => (q i).val) (ratio p q) := by
  -- nonnegative weights, total weight 1, and unit mass of the density
  refine ⟨fun i _ => (q i).property.le,hq,?_⟩
  exact (sum_congr rfl (fun i _ => mul_div_cancel₀ _ (q i).property.ne')).trans hp

/-- The relative entropy `kl s p q = sum p (log p - log q)` equals the entropy `entropy`
of the density `p / q` against the weights `q`: `q * ((p/q) log (p/q)) = p (log p - log q)`. -/
theorem kl_entropy (s : Finset I) (p q : I → Pos) :
    Observations.Flux.kl s p q = entropy s (fun i => (q i).val) (ratio p q) := by
  apply sum_congr rfl
  intro i _
  -- termwise: expand `log (p/q) = log p - log q` and cancel `q * (p/q) = p`
  simp only [ratio, log_div (p i).property.ne' (q i).property.ne', ← mul_assoc,
    mul_div_cancel₀ _ (q i).property.ne']

variable [Fintype I]

/-- Exact loss in the variational problem, bounded by the contact graph dissipation.

For an admissible optimal code `P` (240 unit vectors, inner products at most 1/2), scores
`x`, and a positive probability vector `p`, the gap `log Z - value p`, times 3248/15, is at
most half the sum over ordered contact pairs `(i, j)` (each undirected contact counted
twice) of `(u j - u i) * (log (u j) - log (u i))`,
where `u = p / gibbs`. This combines `exact_gap` and `kl_entropy` (the gap is the entropy
of `u`) with the dissipation inequality `Discovery.Code240.contact_entropy`. -/
theorem contact_gap (P : I → Fin 8 → ℝ) (hu : ∀ i, Synergetics.RationalTrig.q (P i) = 1)
    (sep : ∀ i j, i ≠ j → P i ⬝ᵥ P j ≤ 1/2) (size : Fintype.card I = 240)
    (hne : (univ : Finset I).Nonempty) (x : I → ℝ) (p : I → Pos)
    (hp : ∑ i, (p i).val = 1) :
    let u := ratio p (gibbs hne x)
    3248/15 * (GK.Maslov.smoothMax 1 univ x - value univ x (fun i => (p i).val)) ≤
      (∑ i, ∑ j ∈ Observations.Contacts.neighbors P i, ((u j).val - (u i).val) *
        (log (u j).val - log (u i).val)) / 2 := by
  dsimp only
  -- rewrite the gap as the entropy of the density u, then apply the contact-graph
  -- entropy-dissipation inequality to it (u is a density by `normalized`)
  rw [exact_gap hne x p hp, kl_entropy]
  exact Discovery.Code240.contact_entropy P hu sep size _ _ (normalized _ _ _ hp (probability hne x))

end Bridge.Dual
