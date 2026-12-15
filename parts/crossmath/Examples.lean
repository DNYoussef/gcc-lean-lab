import Observations

open Observations

#check Contacts.table
#check Contacts.deletion_orbit
#check Noise.criterion
#check Noise.mix
#check Noise.robust_depth
#check Noise.best_of_soft
#check Moments.power_test
#check Moments.symmetric
#check Moments.lower
#check Moments.attained
#check Phase.power_barrier
#check Motion.paths
#check Motion.start
#check Motion.finish
#check Motion.bars24
#check Motion.separation
#check Motion.deficit

example : ¬ Noise.overlap 1 (1/1000) 113314 112984 := by
  rw [Noise.separate (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : Noise.overlap 1 (164/113149) 113314 112984 := by
  rw [Noise.criterion (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example (s : Finset ℕ) (w r : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ k ≤ 4, Noise.fits 0 (3/100) (Moments.seq s w r k) (Moments.sample k)) :
    False := by
  have he := Moments.lower _ (by norm_num : (0:ℝ) ≤ 3/100) h
    (Moments.necessary s w r hw 1 (-4) 3)
  norm_num at he

example : Noise.identifies 2 3 (9/10) := by
  rw [Noise.robust_depth (by decide) _ (by norm_num) (by norm_num)]
  decide

example : ¬ Noise.identifies 2 2 (9/10) := by
  rw [Noise.robust_depth (by decide) _ (by norm_num) (by norm_num)]
  decide

#check Flux.lower
#check Flux.exact_iff
#check Messages.scaled
#check Messages.two_types
#check Brace.rank
#check Brace.two_limits
#check Brace.factor
#check Brace.same_weights
#check Brace.multiplicity
#check Brace.shell_limit
#check Weak.singular
#check Weak.no_uniform
#check Weak.lattice
#check Weak.limits
#check Weak.critical
#check Spectrum.eigen
#check Spectrum.reconstruct
#check Balance.lattice
#check Balance.agreement
#check Balance.critical
#check Balance.uncharged

open Filter Topology in
example : Tendsto (deriv (Balance.logVolume (1/4) (3/4))) atTop (𝓝 (15/2)) := by
  have h := Balance.limit (b := 3/4) (by norm_num) (1/4)
  norm_num [Balance.boundary] at h ⊢
  exact h

#check Joint.rigid_iff
#check Joint.tangent
#check Joint.line_examples
#check Joint.prescribe
#check Joint.common_tangent
#check Joint.comparison
#check Joint.threshold

open Filter Topology in
example : Tendsto (Joint.diagnostic 3 0 (1/5)) atTop (𝓝 11) := by
  apply Joint.threshold
  norm_num [Joint.effective]
