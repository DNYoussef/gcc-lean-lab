import Synergetics.VacancyFCC
import Mathlib.Tactic.Ring

/-!
# The scalar deletion test on the 201-site crystal

The deletion formula uses the first three rooted walk counts and the number
of three-step returns to the deleted vertex.
The small packed rows are proposed values for scale two, produced by a generator script in
the original release (historical; not in this repository). The kernel verifies them against every local recurrence.

The identity `third_loss` requires no loop at the deleted vertex. In the
loopless crystal, each triangle there gives two three-step returns, one
in each direction.

For comparison, [BallesterEtAl2006], Lemma 1 and Theorem 3,
give a discounted removal formula. [KaatzBultheel2019], Table 5,
gives the size and coordination data. The conclusion of
`single_201` uses a different statistic. Count all surviving
walks of length exactly three. Equality of this single number
is equivalent to equality of the two vacancy keys at size two.

References
[BallesterEtAl2006] Coralio Ballester, Antoni Calvo-Armengol and Yves Zenou.
Who's Who in Networks. Wanted: The Key Player.
Econometrica 74, 1403-1417, 2006. doi:10.1111/j.1468-0262.2006.00709.x

[KaatzBultheel2019] Forrest H. Kaatz and Adhemar Bultheel.
Magic Mathematical Relationships for Nanoclusters.
Nanoscale Research Letters 14, article 150, 2019. doi:10.1186/s11671-019-2939-5
-/
set_option autoImplicit false
namespace Synergetics.Vacancy

open Synergetics.FCC Finset

namespace Graph
variable {α : Type} [DecidableEq α] (G : Graph α)

/-- In a loopless graph the loss at length three depends only on the
first three rooted counts and the number of closed three-step walks. -/
theorem third_loss {a : α} (ha : a ∈ G.sites) (nl : a ∉ G.adj a) :
    G.total 3 + 2 * G.paths 1 a * G.paths 1 a + G.returns a 3 =
    G.remaining a 3 + 2 * G.paths 3 a + 2 * G.paths 1 a * G.paths 2 a := by
  have r : G.returns a 1 = 0 := by
    simp [returns,hit,sum_ite_eq',nl]
  -- Expand the last-visit equations only to the three lengths needed.
  have h1 := G.walk_convolution a 1
  have h2 := G.walk_convolution a 2
  have h3 := G.walk_convolution a 3
  have h := G.deletion_convolution ha 3
  have e0 : G.escape a 0 = 1 := rfl
  have w0 : G.paths 0 a = 1 := rfl
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.reduceSub,
    Nat.sub_zero,Nat.sub_self,w0,e0,r,G.returns_two ha,mul_one,zero_mul,one_mul] at h1 h2 h3 h
  rw [h,h3,h2,h1]
  ring

end Graph

/-- Proposed one-step counts stored in four bits per key address. -/
private def row₁ := readRow 4 0x670800070900c090cc0c0c0c
/-- Proposed two-step counts stored in eight bits per key address. -/
private def row₂ := readRow 8 0x333e004c0000003c0053000076005a007f87009000900090
/-- Proposed three-step counts stored in eleven bits per key address. -/
private def row₃ := readRow 11 0x3a8910002d000000000231000ca400000954001c3800a416a000634001a2c006c0

/-- Count directed three-step returns by checking whether the second neighbor can return directly. -/
private def triangles (m : Nat) (p : FCC.Point) : Nat :=
  ((neighbors m p).map fun q =>
    ((neighbors m q).map fun r => if r ∈ neighbors m p then 1 else 0).sum).sum

/-- Proposed loss of three-step walks computed from the three rows and directed triangle count. -/
private def score (k : Key) : Nat :=
  2 * row₃ k + 2 * row₁ k * row₂ k - (2 * row₁ k * row₁ k + triangles 2 (point k))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
/-- The proposed scores are pairwise distinct across the complete list of representatives at size two.
-/
private theorem scores_distinct : ((reps 2).map score).Nodup := by decide +kernel

/-- The nested neighbor sum counts precisely the three-step returns. -/
private theorem r3 (m : Nat) {p : FCC.Point} (hp : Inside m p) :
    (crystal m).returns p 3 = triangles m p := by
  unfold Graph.returns triangles
  rw [Graph.hit,neigh_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have hq' : q ∈ (crystal m).adj p := List.mem_toFinset.mpr hq
  rw [Graph.hit,neigh_sum]
  apply congrArg List.sum
  -- By symmetry the final move exists exactly when the current point neighbors the start.
  apply List.map_congr_left
  intro r hr
  have hr' : r ∈ (crystal m).adj q := List.mem_toFinset.mpr hr
  have hp' := (mem_crystal m p).mpr hp
  have hi := (crystal m).closed ((crystal m).closed hp' hq') hr'
  have e : p ∈ (crystal m).adj r ↔ r ∈ neighbors m p :=
    ((crystal m).symm hi hp').trans List.mem_toFinset
  simp only [Graph.hit,sum_ite_eq',e]

/-- No allowed FCC move returns to the same site in one step. -/
private theorem no_self (m : Nat) (p : FCC.Point) : p ∉ (crystal m).adj p := by
  intro h
  obtain ⟨d,hd,e⟩ := List.mem_map.mp (List.mem_filter.mp
    (List.mem_toFinset.mp (show p ∈ (neighbors m p).toFinset from h))).1
  have z : d = (0,0,0) := by
    simp only [shift,Prod.ext_iff] at e ⊢
    omega
  subst d
  exact (by decide : ((0,0,0) : FCC.Point) ∉ moves) hd

set_option maxHeartbeats 1500000 in
/-- For a canonical key the checked score equals the actual loss on deletion. -/
private theorem measured {k : Key} (hk : Canonical 2 k) :
    score k = (crystal 2).total 3 - deleted 2 (point k) 3 := by
  -- Check each proposed row against the recurrence before using its entries.
  have step0 := start 2
  have step1 := acceptStep (g := row₁) step0 (by decide +kernel)
  have step2 := acceptStep (g := row₂) step1 (by decide +kernel)
  have step3 := acceptStep (g := row₃) step2 (by decide +kernel)
  have val (i : Nat) {f : Key → Nat} (h : Correct 2 i f) :
      (crystal 2).paths i (point k) = f k := by
    rw [paths_walks (point_valid hk),← quotient_correct, key_point hk, h k hk]
  have e := (crystal 2).third_loss ((mem_crystal 2 _).mpr (point_valid hk)) (no_self _ _)
  -- Substitute the verified rooted counts and the direct return count into the loss equation.
  rw [val 1 step1,val 2 step2,val 3 step3,r3 _ (point_valid hk)] at e
  unfold score deleted
  omega

/-- For the 201-site crystal one global total at round three identifies
the vacancy class. -/
theorem single_201 {p q : FCC.Point} (hp : Inside 2 p) (hq : Inside 2 q) :
    deleted 2 p 3 = deleted 2 q 3 ↔ key p = key q := by
  constructor
  · intro h
    have a := (key_valid _ _).mpr hp
    -- Pass to representatives and use distinct scores to recover the key.
    have b := (key_valid _ _).mpr hq
    apply List.inj_on_of_nodup_map scores_distinct ((mem_reps _ _).mpr a) ((mem_reps _ _).mpr b)
    rw [measured a,measured b,
      ← deleted_invariant hp (point_valid a) (sameOrbit_of_key 2 (key_point a).symm),
      ← deleted_invariant hq (point_valid b) (sameOrbit_of_key 2 (key_point b).symm),h]
  · exact fun e => deleted_invariant hp hq (sameOrbit_of_key 2 e) 3

end Synergetics.Vacancy
