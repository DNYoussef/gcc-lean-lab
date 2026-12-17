import Kur.Gap

/-!
Kur.Sync: what it means to synchronize, and the first conditional synchronization theorem.

What is proved. `Sync theta`: all phases agree modulo `2*pi`. `common`: if all entries of `A` lie in
`[0,1]`, every row sum is at least `mu*n` with `mu > 1/2`, and every edge of positive weight joins
two oscillators with equal phase (`cos(theta i - theta j) = 1`), then `Sync theta`.
`Around theta delta`: `theta = a + u` with
`Quarters a` (Kur.Square), offsets summing to 0 and `|u i| <= delta`. `centerOffsets`: for `n > 0`
and `theta = a + u` with `Quarters a`, if all pairwise differences of the offsets are at most
`delta` in absolute value, moving the mean of `u` into `a` gives offsets that sum to 0 and are each
at most `delta` in absolute value. `sync712`:
for weights in `[0,1]`, symmetric, a local minimum `theta` of `energy A` with `Around theta 0.005`
and `Dense A 0.712` (every row sum at least `0.712 n`, diagonal included), `Sync theta` holds. This
is a local, conditional statement: it says nothing about local minima far from a quarter-turn
configuration, and it does not move the reported bounds on the critical connectivity (see
Kur.Frontier).

Idea. `Kur.narrow` (Kur.Gap) shows that near a quarter-turn configuration, density 0.712 forces
every positive-weight edge to join equal phases: if the reference configuration has more than one
phase class, negative row scores force the offsets to 0 and the exact-square lemma (Kur.Exact)
applies; if it has one class, stationarity and `t sin t >= 0.999 t^2` give equal offsets along every
positive edge. `common` then finishes: two oscillators `i`, `j` have an index `k` with `A i k > 0` and
`A j k > 0` (the diagonal is included, so `k` may equal `i` or `j`), since otherwise
`A i k + A j k <= 1` for every `k`, so the two row sums add to at most `n`, against
`2 * 0.712 n > n`; and both are in phase with that `k`.

Comparison with the published route. For simple graphs with `(delta + 1)/n >= 0.717`,
[OKeeffe2026], Theorem 1 (abstract page and Section I, read in full text), proves that every local
minimum is synchronized, with no restriction to a neighbourhood of a square state. `Dense A mu`
matches his `(delta + 1)/n` convention for a simple graph with ones on the diagonal. His final step
(Appendix A.3) is the same counting argument as `common`: for `delta >= (n-1)/2` two non-adjacent
vertices have a common neighbour, because the neighbour sets sit inside `n - 2` vertices; ours is
written for weights, finds an index `k` with positive weight to both (possibly `i` or `j`
itself) and needs no case split between adjacent and non-adjacent pairs. For the
near-square region his proof (Section V, Theorem 3) tests the Hessian with a sheared trial vector
with a quadratic correction and checks 6486 boxes by exact arithmetic; ours tests the Hessian with
the vector of Kur.Shear under a max-norm bound on the offsets, bounds cluster masses, and reduces to
the exact square (Kur.Exact). Route verdict for `sync712`: variant (shared scheme, different
vector, constants and hypotheses); confidence low (we read the outline of Section V, not
Appendix D). At density 0.717 and above for simple graphs his theorem
already implies the conclusion. The recorded search did not find the conditional statement at
0.712 for real symmetric weights inside the box.

References.
[OKeeffe2026] K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at
most 0.717", arXiv:2611.40684 v1, 2026 (arXiv preprint). Theorem 1 checked in the arXiv v1 PDF on 2026-12-16.
-/
namespace Kur
open Real Finset
variable {n : ℕ}
/-- `theta` is synchronized: any two phases differ by an integer multiple of `2*pi`. -/
def Sync (θ : Vec n) : Prop := ∀ i j, ∃ k : ℤ, θ i-θ j=k*(2*π)
/-- Dense rows plus equal phases along edges give synchronization. Hypotheses: weights in `[0,1]`,
every row sum at least `mu*n` with `1/2 < mu`, and `cos(theta i - theta j) = 1` whenever
`0 < A i j`. Any two oscillators `i`, `j` then have an index `k` with positive weight to both (possibly
`i` or `j` itself), so `theta i` and `theta j` both agree with `theta k` modulo `2*pi`. -/
theorem common {A : Mat n} {θ : Vec n} {μ : ℝ} (ha : UnitBox A) (hd : Dense A μ)
    (m : 1/2 < μ) (e : ∀ i j, 0 < A i j → cos (θ i-θ j)=1) : Sync θ := by
  intro i j
  have pair : ∃ k, 0 < A i k ∧ 0 < A j k := by
    -- suppose no oscillator k has positive weight to both i and j; then A i k + A j k <= 1 for
    -- every k (one of the two weights is 0 and the other is at most 1)
    by_contra! g
    have h (k : Fin n) : A i k+A j k ≤ 1 := by
      rcases le_or_gt (A i k) 0 with h|h
      · linarith [(ha j k).2]
      linarith [(ha i k).2,g k h]
    -- add over k: (row sum of i) + (row sum of j) <= n, but both are at least mu * n > n/2
    have u := sum_le_sum (s:=univ) fun k _ => h k
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    linarith [hd i,hd j,mul_lt_mul_of_pos_right m (show (0:ℝ)<n by positivity)]
  -- the index k (possibly i or j itself): both edges have positive weight, so both phase differences are
  -- multiples of 2 pi, and so is their difference theta i - theta j
  obtain ⟨k,s,t⟩ := pair
  obtain ⟨r,hr⟩ := (cos_eq_one_iff _).mp (e i k s)
  obtain ⟨z,hz⟩ := (cos_eq_one_iff _).mp (e j k t)
  exact ⟨r-z,by push_cast; linarith⟩

/-- `theta` lies within `delta` of a quarter-turn configuration: `theta = a + u`, `Quarters a`,
the offsets `u i` sum to 0 and satisfy `|u i| <= delta`. -/
def Around (θ : Vec n) (δ : ℝ) : Prop :=
  ∃ a u : Vec n, θ = a+u ∧ Quarters a ∧ (∑ i, u i)=0 ∧ ∀ i, |u i| ≤ δ
/-- Re-centering. If `theta = a + u` with `Quarters a` and `|u i - u j| <= delta` for all pairs
(and `n > 0`), then `Around theta delta` holds: shift the mean `m` of `u` from `u` into `a`. The
shifted offsets `u i - m` sum to 0, `Quarters` is unchanged (only differences of `a` matter) and
`|u i - m|` is the absolute value of an average of the differences `u i - u j`, hence at most
`delta` (triangle inequality). -/
theorem centerOffsets {θ a u : Vec n} {δ : ℝ} (hn : 0 < n)
    (he : θ=a+u) (hc : Quarters a) (w : ∀ i j, |u i-u j| ≤ δ) : Around θ δ := by
  -- the mean offset m, moved from the offsets into the reference configuration
  let m := (∑ i, u i)/(n:ℝ)
  have p : (0:ℝ)<n := by positivity
  have r : (n:ℝ)*m = ∑ i, u i := by unfold m; field_simp
  refine ⟨fun i => a i+m,fun i => u i-m,?_,?_,?_,?_⟩
  · ext i; rw [he]; simp only [Pi.add_apply]; ring
  · intro i j
    simp only [add_sub_add_right_eq_sub]
    exact hc i j
  · rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,r,sub_self]
  · intro i
    -- |n (u i - m)| = |sum_j (u i - u j)| <= sum_j |u i - u j| <= n * delta; then divide by n
    have t := (abs_sum_le_sum_abs (s:=univ) (fun j => u i-u j)).trans
      (sum_le_sum (s:=univ) fun j _ => w i j)
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,← r,
      ← mul_sub,abs_mul,abs_of_pos p] at t
    exact le_of_mul_le_mul_left t p

/-- Conditional synchronization at density 0.712. Hypotheses: weights in `[0,1]`, `A` symmetric,
`theta` a local minimum of `energy A`, `Around theta 0.005` and `Dense A 0.712`. Conclusion:
`Sync theta`. It is `narrow` (Kur.Gap) followed by `common`. -/
theorem sync712 {A : Mat n} {θ : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (hc : Around θ 0.005) (hd : Dense A 0.712) : Sync θ := by
  obtain ⟨a,u,rfl,c,z,w⟩ := hc
  exact common ha hd (by norm_num) (narrow ha hs h c z w hd)
end Kur
