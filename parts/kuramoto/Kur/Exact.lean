import Kur.Square

/-!
Kur.Exact: at a local minimum whose phase differences are all quarter-turn multiples, every
pair with positive weight has equal phases modulo 2*pi (no weight between different clusters).

What is proved. `exactSquare`: let the weights `A i j` lie in `[0,1]` (`UnitBox`), let `theta`
be a local minimum of `energy A`, and let every phase difference be a quarter-turn multiple
(`Quarters`: `cos(theta i - theta j)` is 1, 0 or -1). Then `A i j > 0` forces
`cos(theta i - theta j) = 1`: no weight joins different clusters. Symmetry of `A` is not used.

Idea. (1) Trace test: at a local minimum the Hessian form is nonnegative (`second`), and
applying it to the vectors `cos theta` and `sin theta` gives `traceB A theta >= 0`
(`trace`, Kur.Stability). Every term `A i j * b(cos(...))` is at most 0 when the differences
are quarter turns, so each term is 0 (`tsumZero`). That kills weight between opposite clusters
(`cos = -1`). (2) Suppose an edge of positive weight joins two adjacent clusters (`cos = 0`).
Let `v` be 1 on the cluster of `i` (the oscillators in phase with it) and 0 elsewhere, and shift
along `v` by a small angle `t` (`nearby`). Because opposite weights are
absent and adjacent pairs have cosine 0, the energy at `theta + t*v` and `theta - t*v` add up
to twice the energy at `theta`, while both are at least the energy at `theta` (local
minimality); so the shifted state has the same energy and is again a local minimum. (3) Apply
the trace test at the shifted state: the sum of `A i j*(cos(old difference) - cos(new
difference)^2)` equals `traceB A y + energy A y - energy A theta`, hence is at least 0; every
term is at most 0 (zero-weight and same-cluster pairs give 0, adjacent pairs a nonpositive
term), so every term is 0. For the chosen edge the new cosine is
`+- sin t`, whose square is positive, a contradiction.

Comparison with the published proofs. The statement is known for simple graphs: Lemma 11 of
[LepsveridzeZhang2026] (Section 6, opened and read) and Lemma 1 of [OKeeffe2026]
(Section VI, proof in its Appendix A.3, credited there to the first paper) state that in a
square-state local minimum every edge joins equal phases. Both proofs first exclude opposite-cluster
edges by a Hessian test: Lepsveridze and Zhang use
`i^j` on cluster `j` (on a square this agrees with the complex phase vector up to a common
rotation, as in our trace test), and O'Keeffe, who credits them, uses group indicators. Then the
equilibrium equations make all four adjacent edge counts equal to a common `m`. Rotating
one cluster by `t` and its next neighbor by `-t` changes the energy, counting each undirected
edge once, by `2m sin t (1 - cos t)`. The ordered-pair sum in Lean for the same symmetric
adjacency matrix gives twice that change. Both changes are negative for small negative `t`
unless `m = 0`. Once opposite edges vanish, Lean shifts one cluster and obtains another local
minimum at the same energy and applies the trace test there, with real weights and no edge
counts. Confidence: medium, since we read the printed proofs of the two lemmas but did not check
their remaining lemmas.

Related dynamics. For simple graphs with minimum degree d and (d+1)/n >= 0.717,
[OKeeffe2026b], Proposition 1, p. 3, identifies every unsynchronized flat equilibrium as
a square state. Its equation (8), p. 4, gives the energy change in neutral coordinates as
`4m sin x1 sin x2 sin x3`. A suitable combination of shifts gives cubic descent, as in the
two-cluster rotation above. Along a coordinate axis the energy stays constant. The separate
dynamical argument in Sections IV-V, pp. 5-6, shows that the basin of a flat square state
has zero volume. Here `exactSquare` concerns local minima and the weights joining distinct
clusters. It makes no assertion about the flow.

References.
[LepsveridzeZhang2026] S. Lepsveridze and S. Zhang, "Graphs with connectivity 3/4 - epsilon are
globally synchronizing", arXiv:2608.20010, 2026 (unrefereed preprint).
[OKeeffe2026] K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at
most 0.717", arXiv:2611.40684, 2026 (unrefereed preprint).
[OKeeffe2026b] K. P. O'Keeffe, "Below 3/4: Kuramoto networks with connectivity 0.717 are
globally synchronizing", arXiv:2612.02130, 2026 (unrefereed preprint).

See entries 2 and 8 of parts/kuramoto/REFERENCES.md for the first two
references.
-/
open Real Finset Filter Topology
noncomputable section
namespace Kur
variable {n : ℕ}
set_option maxHeartbeats 900000

/-- If every entry of an `n x n` array is at most 0 and the total is at least 0, then every
entry is 0: the total is then exactly 0, and if some entry were negative the other nonpositive
entries could only lower the total, making it strictly negative. -/
theorem tsumZero (f : Mat n) (h : ∀ i j, f i j ≤ 0) (h' : 0 ≤ ∑ i, ∑ j, f i j) :
    ∀ i j, f i j = 0 := by
  -- each row sum is nonpositive
  have a (i : Fin n) : ∑ j, f i j ≤ 0 := sum_nonpos fun j _ => h i j
  -- the total is nonpositive and nonnegative, hence zero
  have t := le_antisymm (sum_nonpos fun i _ => a i) h'
  intro i j
  -- a nonpositive sum equal to 0 has every term 0: first the rows, then the entries
  exact (sum_eq_zero_iff_of_nonpos (s:=univ) (fun k _ => h i k)).mp
    ((sum_eq_zero_iff_of_nonpos (s:=univ) (fun k _ => a k)).mp t i (mem_univ _)) j (mem_univ _)

/-- Nearby shifts of a local minimum. For any direction `v` there is a shift size `t` with
`0 < sin t` such that the energy at `theta - t*v` and at `theta + t*v` is at least the energy
at `theta`, and if the energy at `theta + t*v` equals that at `theta` then `theta + t*v` is
itself a local minimum. Reason: moving along a line through a local minimum cannot lower the
energy for small `t` in either direction. Fix an open neighbourhood of `theta` on which the
energy is at least `energy A theta`; for small `t` the shifted point lies inside it, and since
the neighbourhood is open, an equal-energy shifted point has its own neighbourhood on which its
energy is a lower bound. -/
theorem nearby {A : Mat n} {θ : Vec n} (m : IsLocalMin (energy A) θ) (v : Vec n) :
    ∃ t : ℝ, 0 < sin t ∧ energy A θ ≤ energy A (fun i => θ i-t*v i) ∧
      (energy A θ ≤ energy A (fun i => θ i+t*v i)) ∧
      (energy A θ = energy A (fun i => θ i+t*v i) →
        IsLocalMin (energy A) (fun i => θ i+t*v i)) := by
  -- local minimality: the energy is at least `energy A theta` on a neighbourhood of `theta`
  have p : ∀ᶠ y in 𝓝 θ, energy A θ ≤ energy A y := m
  -- the shifted point `theta + t*v` tends to `theta` as `t` decreases to 0
  have g : Continuous (fun t : ℝ => fun i => θ i+t*v i) := by fun_prop
  have u : Tendsto (fun t : ℝ => fun i => θ i+t*v i) (𝓝[>] 0) (𝓝 θ) := by
    simpa using (g.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  -- the same along `-v`: for small `t > 0` the point `theta - t*v` is also no lower
  have neg := (lineMin m (fun i => -v i)).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  apply Eventually.exists (f:=𝓝[>] (0:ℝ))
  -- collect, for small `t > 0`: the point is in the minimum neighbourhood, a whole
  -- neighbourhood of it is too, the `-v` bound holds, `t > 0`, and `t < pi` (so `sin t > 0`)
  filter_upwards [u.eventually p,u.eventually p.eventually_nhds,neg,self_mem_nhdsWithin,
    (gt_mem_nhds pi_pos).filter_mono nhdsWithin_le_nhds] with t hp hh hn ht hlt
  refine ⟨sin_pos_of_pos_of_lt_pi ht hlt,?_,hp,?_⟩
  · simpa [sub_eq_add_neg] using hn
  -- equal energy: then the energy at `theta` is the bound on a neighbourhood of the new point
  · intro e
    change ∀ᶠ y in 𝓝 _, energy A _ ≤ energy A y
    rw [← e]
    exact hh

/-- No weight joins different clusters. Under `UnitBox A`, a local minimum `theta` of
`energy A` and quarter-turn differences (`Quarters theta`), every pair with `A i j > 0`
has `cos(theta i - theta j) = 1`. Proof by the trace test and one cluster shift, as described
in the header. -/
theorem exactSquare {A : Mat n} {θ : Vec n} (ha : UnitBox A)
    (m : IsLocalMin (energy A) θ) (hc : Quarters θ) :
    ∀ i j, 0 < A i j → cos (θ i-θ j)=1 := by
  -- step 1: trace test. Each term A*b(cos) is at most 0 for quarter-turn differences
  -- (b = 0 at cos 1 or 0, and b = -2 at cos -1), the total is at least 0, so all vanish
  have z := tsumZero (fun i j => A i j * b (cos (θ i-θ j))) (by
    intro i j
    apply mul_nonpos_of_nonneg_of_nonpos (ha i j).1
    rcases hc i j with e|e|e <;> norm_num [b,e]) (trace (second m))
  -- for a positive weight, b(cos d) = cos d*(1 - cos d) = 0, so cos d is 0 or 1
  have good (i j : Fin n) (h : 0 < A i j) : cos (θ i-θ j)=1 ∨ cos (θ i-θ j)=0 := by
    have t := (mul_eq_zero.mp (z i j)).resolve_left h.ne'
    unfold b at t
    rcases mul_eq_zero.mp t with e|e
    · exact Or.inr e
    · exact Or.inl (by linarith)
  intro i j hij
  rcases good i j hij with r|r
  · exact r
  -- step 2: the edge joins adjacent clusters (cos = 0). Shift the cluster of i, namely every
  -- k with cos(theta i - theta k) = 1, by a small angle t
  let v : Vec n := fun k => if cos (θ i-θ k)=1 then 1 else 0
  -- cluster membership depends only on the phase of k modulo 2*pi: if two phases differ by a
  -- multiple of 2*pi they get the same value of v
  have same (k l : Fin n) (h : cos (θ k-θ l)=1) : v k=v l := by
    obtain ⟨w,hw⟩ := (cos_eq_one_iff _).mp h
    have e : cos (θ i-θ k)=cos (θ i-θ l) := by
      rw [show θ i-θ k=θ i-θ l-w*(2*π) by linarith,cos_sub_int_mul_two_pi]
    simp [v,e]
  obtain ⟨t,ht,hm,hp,hl⟩ := nearby m v
  let y := fun i => θ i+t*v i
  let x := fun i => θ i-t*v i
  -- pairs in the same cluster keep their difference exactly
  have unchanged (k l : Fin n) (e : cos (θ k-θ l)=1) : y k-y l = θ k-θ l := by
    unfold y; rw [same k l e]; ring
  -- the energies at y and x average to the energy at theta: pair by pair, either the pair
  -- weight is 0, or the difference is unchanged (same cluster), or cos d = 0 and
  -- cos(d + s) + cos(d - s) = 2 cos d cos s = 0 (adjacent clusters)
  have flat : energy A y+energy A x=2*energy A θ := by
    simp only [energy,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rcases (ha k l).1.eq_or_lt with e|e
    · simp [← e]
    rcases good k l e with b|b
    · rw [unchanged k l b,show x k-x l=θ k-θ l by unfold x; rw [same k l b]; ring];ring
    rw [show y k-y l=θ k-θ l+t*(v k-v l) by unfold y; ring,
        show x k-x l=θ k-θ l-t*(v k-v l) by unfold x; ring,
        cos_add, cos_sub (θ k-θ l) (t*(v k-v l)),b]; ring
  change energy A θ ≤ energy A x at hm
  change energy A θ ≤ energy A y at hp
  -- both shifted energies are at least the old one and they average to it, so both equal it;
  -- hence the shifted state y is again a local minimum
  have he : energy A θ=energy A y := by linarith
  have tr := trace (second (hl he))
  -- step 3: trace test at y. Identity: sum A (cos(old diff) - cos(new diff)^2)
  -- = traceB A y + energy A y - energy A theta, which is >= 0 here
  have eq : 0 ≤ ∑ k, ∑ l, A k l * (cos (θ k-θ l) - cos (y k-y l)^2) := by
    have id : (∑ k, ∑ l, A k l * (cos (θ k-θ l) - cos (y k-y l)^2)) =
        traceB A y + energy A y - energy A θ := by
      simp only [energy,traceB,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by unfold b;ring
    rw [id,he]; exact le_of_le_of_eq tr (by ring)
  -- every term is at most 0 (cos 1 is unchanged: 1 - 1; cos 0 gives 0 - square), so all are 0
  have ez := tsumZero _ (by
    intro k l
    rcases (ha k l).1.eq_or_lt with e|e
    · simp [← e]
    apply mul_nonpos_of_nonneg_of_nonpos e.le
    rcases good k l e with b|b
    · rw [unchanged k l b,b];norm_num
    · rw [b]; linarith [sq_nonneg (cos (y k-y l))]) eq i j
  -- for the chosen pair, v i = 1 and v j = 0, so the new difference is old difference + t
  have vi : v i=1 := by simp [v]
  have vj : v j=0 := by simp [v,r]
  have w := (mul_eq_zero.mp ez).resolve_left hij.ne'
  rw [show y i-y j=θ i-θ j+t by unfold y; rw [vi,vj];ring,cos_add,r] at w
  -- the old difference d has cos d = 0, so sin d^2 = 1 and cos(d + t) = -sin d*sin t has square
  -- sin(t)^2 > 0
  have sn : sin (θ i-θ j)^2=1 := by simpa [r] using sin_sq_add_cos_sq (θ i-θ j)
  norm_num [mul_pow,sn] at w
  exfalso; nlinarith
