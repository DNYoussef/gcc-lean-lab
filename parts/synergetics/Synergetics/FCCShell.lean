import Synergetics.Lattice
import Synergetics.Shells
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval

/-!
# Counting actual FCC sites on a cuboctahedral shell

Claim ids (ledger/status.tsv): syn1_01-C29, syn2_02-C9 and explainer_02-C36. The shell
is the boundary of the intersection of a cube and an octahedron, restricted
to sites of even coordinate sum. Separate the two horizontal square caps.
On each remaining level use four half-open quadrants to avoid double counting.
-/
namespace Synergetics.Lattice
open Set
noncomputable section

/-- Absolute-coordinate description. The last line selects the boundary. -/
def shell (f : ℕ) : Set Site := {p | fcc p ∧
  |p 0| ≤ (f:ℤ) ∧ |p 1| ≤ (f:ℤ) ∧ |p 2| ≤ (f:ℤ) ∧
  |p 0| + |p 1| + |p 2| ≤ 2 * (f:ℤ) ∧
  (|p 0| = (f:ℤ) ∨ |p 1| = (f:ℤ) ∨ |p 2| = (f:ℤ) ∨
    |p 0| + |p 1| + |p 2| = 2 * (f:ℤ))}

theorem site_ext {p q : Site} (hx : p 0 = q 0) (hy : p 1 = q 1) (hz : p 2 = q 2) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem shell_zero : shell 0 = {0} := by
  ext p
  constructor
  · intro hp
    simp only [shell, mem_setOf_eq, Nat.cast_zero, abs_eq_max_neg] at hp
    apply Set.mem_singleton_iff.mpr
    apply site_ext <;> simp only [Pi.zero_apply] <;> omega
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    simp [shell, fcc]

private theorem lastCoord (x y z : ℤ) : (![x,y,z] : Site) 2 = z := rfl

private def square (f : ℕ) := Icc (0:ℤ) f ×ˢ Icc (0:ℤ) f
private def capPoint (f : ℕ) (a : ℤ × ℤ) : Site :=
  ![a.1 - a.2, a.1 + a.2 - f, (f:ℤ)]

def cap (f : ℕ) : Set Site := {p ∈ shell f | p 2 = (f:ℤ)}

private theorem interval_card (a b : ℤ) : (Icc a b).ncard = (b + 1 - a).toNat := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]

/-- On z=f the two diagonal coordinates independently range from 0 to f. -/
theorem cap_count (f : ℕ) : (cap f).ncard = (f+1)^2 := by
  have h : (square f).ncard = (cap f).ncard := by
    apply Set.ncard_congr (fun a _ => capPoint f a)
    · intro a ha
      simp only [square, mem_prod, mem_Icc] at ha
      simp only [capPoint, cap, shell, fcc, mem_setOf_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, lastCoord, abs_eq_max_neg]
      exact ⟨by omega, trivial⟩
    · intro a b _ _ h
      have h0 : a.1 - a.2 = b.1 - b.2 := congrFun h 0
      have h1 : a.1 + a.2 - f = b.1 + b.2 - f := congrFun h 1
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      simp only [cap, shell, fcc, mem_setOf_eq, abs_eq_max_neg] at hp
      refine ⟨((p 0+p 1+f)/2,(p 1-p 0+f)/2), ?_, ?_⟩
      · simp only [square, mem_prod, mem_Icc]; omega
      · apply site_ext
        · change (p 0+p 1+f)/2 - (p 1-p 0+f)/2 = p 0
          omega
        · change (p 0+p 1+f)/2 + (p 1-p 0+f)/2 - f = p 1
          omega
        · exact hp.2.symm
  rw [← h, square, ncard_prod, interval_card, pow_two]
  simp

def sector (f : ℕ) : Set Site :=
  {p ∈ shell f | |p 2| < (f:ℤ) ∧ 0 < p 0 ∧ 0 ≤ p 1}

/-- Height z and an index i along a half-open quadrant. -/
private def strip (f : ℕ) :=
  Icc (1-(f:ℤ)) ((f:ℤ)-1) ×ˢ Icc (0:ℤ) ((f:ℤ)-1)

/-- The difference d = y - x is in [-f,f) with parity fixed by z.
Along that diagonal the first wall encountered determines x. -/
private def wall (f z d : ℤ) := min f (min (f-d) (f - (d+|z|)/2))

private def stripPoint (f : ℕ) (a : ℤ × ℤ) : Site :=
  let d := 2 * a.2 - (f:ℤ) + ((f:ℤ) + a.1) % 2
  let x := wall f a.1 d
  ![x, x+d, a.1]

private theorem wall_ok (f z d : ℤ) (hz : |z| < f) (hd : -f ≤ d ∧ d < f)
    (he : 2 ∣ d+z) :
    0 < wall f z d ∧ 0 ≤ wall f z d+d ∧
    wall f z d ≤ f ∧ wall f z d+d ≤ f ∧
    wall f z d + (wall f z d+d) + |z| ≤ 2*f ∧
    (wall f z d = f ∨ wall f z d+d = f ∨
      wall f z d + (wall f z d+d) + |z| = 2*f) := by
  unfold wall
  rw [abs_eq_max_neg] at *
  omega

private theorem strip_mem (f : ℕ) {a : ℤ × ℤ} (ha : a ∈ strip f) :
    stripPoint f a ∈ sector f := by
  simp only [strip, mem_prod, mem_Icc] at ha
  let d := 2 * a.2 - (f:ℤ) + ((f:ℤ) + a.1) % 2
  have hz : |a.1| < (f:ℤ) := by rw [abs_eq_max_neg]; omega
  have he : 2 ∣ d+a.1 := by unfold d; omega
  have h := wall_ok f a.1 d hz (by unfold d; omega) he
  let x := wall f a.1 d
  change ![x,x+d,a.1] ∈ sector f
  simp only [sector, shell, fcc, mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    lastCoord]
  rw [abs_of_pos (show 0 < x from h.1), abs_of_nonneg (show 0 ≤ x+d from h.2.1)]
  unfold x
  omega

theorem sector_count (f : ℕ) : (sector f).ncard = (2*f-1)*f := by
  have h : (strip f).ncard = (sector f).ncard := by
    apply Set.ncard_congr (fun a _ => stripPoint f a)
    · exact fun _ ha => strip_mem f ha
    · intro a b _ _ h
      have hz : a.1 = b.1 := congrFun h 2
      have hd := congrArg (fun p : Site => p 1 - p 0) h
      simp only [stripPoint, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left,
        hz] at hd
      exact Prod.ext hz (by omega)
    · intro p hp
      simp only [sector, shell, fcc, mem_setOf_eq] at hp
      rw [abs_of_pos hp.2.2.1, abs_of_nonneg hp.2.2.2] at hp
      have hd : 2*((p 1-p 0+(f:ℤ))/2) - f + ((f:ℤ)+p 2)%2 = p 1-p 0 := by omega
      have hx : wall f (p 2) (p 1-p 0) = p 0 := by unfold wall; omega
      refine ⟨(p 2,(p 1-p 0+(f:ℤ))/2), ?_, ?_⟩
      · simp only [strip, mem_prod, mem_Icc]
        rw [abs_eq_max_neg] at hp
        omega
      · simp only [stripPoint, hd, hx, add_sub_cancel]
        apply site_ext <;> rfl
  rw [← h, strip, ncard_prod, interval_card, interval_card]
  congr 1 <;> omega

/-- A quarter-turn moves the open-right quadrant into the open-top one. -/
private def turn (p : Site) : Site := ![-p 1, p 0, p 2]

private theorem turn_inj : Function.Injective turn := by
  intro p q h
  exact site_ext (congrFun h 1) (neg_injective (congrFun h 0)) (congrFun h 2)

private theorem turn_shell (p : Site) (f : ℕ) : turn p ∈ shell f ↔ p ∈ shell f := by
  simp only [turn, shell, mem_setOf_eq, fcc, Matrix.cons_val_zero,
    Matrix.cons_val_one, lastCoord, abs_neg]
  omega

private def upper (f : ℕ) := {p ∈ shell f | |p 2| < (f:ℤ) ∧
  (0 < p 1 ∨ p 1 = 0 ∧ 0 < p 0)}

private theorem sector_turn (f : ℕ) (p : Site) :
    p ∈ turn '' sector f ↔ p ∈ shell f ∧ |p 2| < (f:ℤ) ∧ 0 < p 1 ∧ p 0 ≤ 0 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(turn_shell _ _).mpr hq.1, hq.2.1, hq.2.2.1, ?_⟩
    exact neg_nonpos.mpr hq.2.2.2
  · rintro ⟨hp, hz, hy, hx⟩
    let q : Site := ![p 1, -p 0, p 2]
    have he : turn q = p := by
      apply site_ext
      · exact neg_neg _
      · rfl
      · rfl
    refine ⟨q, ⟨(turn_shell q f).mp ?_, hz, hy, neg_nonneg.mpr hx⟩, he⟩
    rwa [he]

private theorem sector_pos {f : ℕ} (hf : 0 < f) : 0 < (sector f).ncard := by
  rw [sector_count]
  exact Nat.mul_pos (by omega) hf

private theorem upper_count {f : ℕ} (hf : 0 < f) :
    (upper f).ncard = 2 * ((2*f-1)*f) := by
  have hu : upper f = sector f ∪ turn '' sector f := by
    ext p
    rw [mem_union, sector_turn]
    simp only [upper, sector, mem_setOf_eq]
    constructor
    · rintro ⟨h, hz, hxy⟩
      by_cases hx : 0 < p 0
      · exact Or.inl ⟨h,hz,hx,by omega⟩
      · exact Or.inr ⟨h,hz,by omega,by omega⟩
    · rintro (⟨h,hz,hx,hy⟩|⟨h,hz,hy,hx⟩) <;> exact ⟨h,hz,by omega⟩
  have hd : Disjoint (sector f) (turn '' sector f) := by
    rw [Set.disjoint_left]
    intro p hp h
    exact (not_lt_of_ge ((sector_turn f p).mp h).2.2.2) hp.2.2.1
  have fin := Set.finite_of_ncard_pos (sector_pos hf)
  rw [hu, ncard_union_eq hd fin (fin.image turn), ncard_image_of_injective _ turn_inj,
    sector_count, ← two_mul]

/-- The upper half of the lateral surface together with the top cap. -/
private def side (f : ℕ) := cap f ∪ upper f

private theorem side_count {f : ℕ} (hf : 0 < f) :
    (side f).ncard = (f+1)^2 + 2 * ((2*f-1)*f) := by
  have hd : Disjoint (cap f) (upper f) := by
    rw [Set.disjoint_left]
    intro p hp hu
    exact (not_lt_of_ge (le_abs_self _)) (hp.2 ▸ hu.2.1 : |(f:ℤ)| < (f:ℤ))
  have h₁ : 0 < (cap f).ncard := by rw [cap_count]; positivity
  have h₂ : 0 < (upper f).ncard := by
    rw [upper_count hf]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hf)
  rw [side, ncard_union_eq hd (Set.finite_of_ncard_pos h₁) (Set.finite_of_ncard_pos h₂),
    cap_count, upper_count hf]

private theorem neg_shell (p : Site) (f : ℕ) : -p ∈ shell f ↔ p ∈ shell f := by
  simp only [shell, fcc, mem_setOf_eq, Pi.neg_apply, abs_neg]
  omega

private theorem side_iff (p : Site) (f : ℕ) : p ∈ side f ↔ p ∈ shell f ∧
    (p 2 = (f:ℤ) ∨ |p 2| < (f:ℤ) ∧ (0 < p 1 ∨ p 1 = 0 ∧ 0 < p 0)) := by
  simp only [side, upper, cap, mem_union, mem_setOf_eq, and_or_left]

private theorem split_shell {f : ℕ} (hf : 0 < f) :
    shell f = side f ∪ Neg.neg '' side f ∧ Disjoint (side f) (Neg.neg '' side f) := by
  have hn (p : Site) : p ∈ Neg.neg '' side f ↔ -p ∈ side f := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun h => ⟨-p, h, neg_neg _⟩
  constructor
  · ext p
    rw [mem_union, hn, side_iff, side_iff, neg_shell]
    simp only [Pi.neg_apply, abs_neg]
    constructor
    · intro hp
      have h := hp
      simp only [shell, mem_setOf_eq, abs_eq_max_neg] at h
      rw [← and_or_left]
      refine ⟨hp, ?_⟩
      simp only [abs_eq_max_neg]
      omega
    · rintro (⟨hp,_⟩|⟨hp,_⟩) <;> exact hp
  · rw [Set.disjoint_left]
    intro p hp hq
    rw [side_iff] at hp
    rw [hn, side_iff] at hq
    simp only [Pi.neg_apply, abs_neg, abs_eq_max_neg] at hp hq
    omega

/-- The general FCC shell theorem. No interpolation from a finite table. -/
theorem shell_count {f : ℕ} (hf : 0 < f) :
    (shell f).ncard = 10*f^2 + 2 := by
  have hfin : (side f).Finite := Set.finite_of_ncard_pos (by rw [side_count hf]; positivity)
  obtain ⟨hu, hd⟩ := split_shell hf
  rw [hu, ncard_union_eq hd hfin (hfin.image Neg.neg),
    ncard_image_of_injective _ neg_injective, side_count hf]
  cases f with
  | zero => omega
  | succ k =>
    rw [show 2*(k+1)-1 = 2*k+1 by omega]
    ring

/-- The independently defined mesh and coordinate shell counts agree at every frequency. -/
theorem shell_eq_mesh (f : ℕ) : (shell f).ncard = Shells.population f := by
  cases f with
  | zero => rw [shell_zero, ncard_singleton, Shells.center.1]
  | succ k => rw [shell_count (by omega), Shells.positive_frequency (by omega)]

end
end Synergetics.Lattice
