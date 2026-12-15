import CrossMath.Cluster

/-!
# From the shell law to the cluster law

Write y = F+1/2. An odd cubic with prescribed central difference
A y² + χ has its value at y = 1/2 forced to be χ/2.
-/
noncomputable section
namespace CrossMath.Centering
open GK Synergetics Filter Topology

def primitive (A χ y : ℝ) := (A/3)*y^3 + (χ-A/12)*y

theorem central (A χ x : ℝ) :
    primitive A χ (x+1/2) - primitive A χ (x-1/2) = A*x^2 + χ := by
  unfold primitive
  ring

theorem odd (A χ : ℝ) : ∀ x : ℝ, primitive A χ (-x) = -primitive A χ x := by
  intro x; unfold primitive; ring

theorem forced_center {g : ℝ → ℝ} (hg : ∀ x : ℝ, g (-x) = -g x) {A χ : ℝ}
    (hd : ∀ x, g (x+1/2) - g (x-1/2) = A*x^2 + χ) :
    g (1/2) = χ/2 := by
  have e := hd 0
  rw [zero_add, zero_sub, hg] at e
  linarith

theorem unique_cubic {A χ u v : ℝ}
    (h : ∀ x : ℝ, (u*(x+1/2)^3+v*(x+1/2)) -
        (u*(x-1/2)^3+v*(x-1/2)) = A*x^2+χ) :
    u = A/3 ∧ v = χ-A/12 := by
  constructor <;> linarith [h 0,h 1]

theorem recover (A χ : ℝ) (n : ℕ) :
    primitive A χ ((n:ℝ)+1/2) =
      χ/2 + ∑ i ∈ Finset.range n, (A*((i:ℝ)+1)^2+χ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, Finset.sum_range_zero, add_zero]
    exact forced_center (odd A χ) (central A χ)
  | succ n ih =>
    have e := central A χ ((n:ℝ)+1)
    rw [show (n:ℝ)+1-1/2 = n+1/2 by ring, ih] at e
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

def cluster (x : ℝ) := primitive 10 2 (x+1/2)
def exponentAt (x : ℝ) := (60*x^2+7)/(20*x^2+7)

theorem actual (n : ℕ) : cluster n = ((Cluster.sites n).ncard : ℝ) := by
  have h : 3 * ((Cluster.sites n).ncard:ℝ) = 10*(n:ℝ)^3 + 15*(n:ℝ)^2 + 11*n + 3 := by
    exact_mod_cast Cluster.lattice_polynomial n
  unfold cluster primitive
  linarith

theorem shell_increment (x : ℝ) :
    cluster x - cluster (x-1) = (Frequency.shell x).val := by
  rw [cluster, cluster, show x-1+1/2=x-1/2 by ring, central]
  rfl

theorem centered_pos {y : ℝ} (hy : 0 < y) : 0 < primitive 10 2 y := by
  rw [show primitive 10 2 y = y*(20*y^2+7)/6 by unfold primitive; ring]
  positivity

theorem derivative (y : ℝ) :
    HasDerivAt (primitive 10 2) ((60*y^2+7)/6) y := by
  convert (((hasDerivAt_id' y).pow 3).const_mul (10/3)).add
    ((hasDerivAt_id' y).const_mul (2-10/12)) using 1
  norm_num
  ring

theorem centered (a : Pos) :
    Real.log (D geometric geometric (onPos (Euler.positive (primitive 10 2))) a).val =
      exponentAt a.val := by
  rw [(Euler.local_hasD (a := a) (derivative a.val) (centered_pos a.property)).D_eq,
    geometric_apply, Real.log_exp, exponentAt]
  have hp := centered_pos a.property
  rw [div_eq_div_iff hp.ne' (by positivity)]
  unfold primitive
  ring

/-- The same count in an unshifted frequency coordinate has a different elasticity. -/
theorem unshifted (a : Pos) :
    Real.log (D geometric geometric (onPos (Euler.positive cluster)) a).val =
      a.val/(a.val+1/2) * exponentAt (a.val+1/2) := by
  have hd := (derivative (a.val+1/2)).comp a.val ((hasDerivAt_id' a.val).add_const (1/2))
  have h : 0 < a.val + 1/2 := add_pos a.property (by norm_num)
  have hp := centered_pos h
  have hc : HasDerivAt cluster ((60*(a.val+1/2)^2+7)/6) a.val := by
    simpa only [mul_one] using hd
  rw [(Euler.local_hasD (a := a) hc hp).D_eq, geometric_apply, Real.log_exp, exponentAt,
    div_mul_div_comm, cluster, div_eq_div_iff hp.ne' (mul_pos h (by positivity)).ne']
  unfold primitive
  ring

theorem gap (x : ℝ) : 3 - exponentAt x = 14/(20*x^2+7) := by
  unfold exponentAt
  field_simp
  ring

theorem limit : Tendsto exponentAt atTop (𝓝 3) := by
  have g : Tendsto (fun x : ℝ => 20*x^2+7) atTop atTop := by
    refine tendsto_atTop_mono (f := fun x : ℝ => 20*x^2)
      (fun x => by dsimp; linarith) ?_
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num)
  have t := (tendsto_const_nhds (x := (3:ℝ))).sub (g.const_div_atTop 14)
  rw [sub_zero] at t
  exact t.congr fun x => by linarith [gap x]

end CrossMath.Centering
