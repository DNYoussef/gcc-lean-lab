import Synergetics.WalkWindow

/-! # Simultaneous first exits across different kinds of face

At the first possible crossing, every step must maximize the linear
functional of the face. The number of tied diagonal faces is one, two
or four, according to the number of vanishing transverse coordinates.

For exit at the earliest possible step, each move must maximize the
increment of the chosen height. Among the twelve directions in [Koutschan2013],
Section 1.2, (1), four maximize a chosen coordinate and three
maximize a signed sum of all coordinates.

When several diagonal faces tie, their losses overlap. The count
in `first_four` removes four duplicate words at positive length.
The theorem `first_different` compares the surviving counts for
one square bound and the specified family of diagonal bounds.
It distinguishes them at the first possible exit, without
assuming any order for their counts at later times.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/

set_option autoImplicit false
namespace Synergetics.FCC.History

/-- Impose no restriction on the displacement. -/
private def free : Window := fun _ => True

/-- Count unrestricted words whose endpoint satisfies the given test. -/
private noncomputable def hits (n : Nat) (E : Window) : Nat :=
  finish n free E

/-- Test whether the endpoint reaches height twice the number of steps. -/
private def high (n : Nat) (f : Point → Int) : Window :=
  fun p => f p = 2*(n:Int)

/-- Summing a fixed contribution on maximal letters gives that contribution times their number. -/
private theorem first_sum (l : List Point) (f : Point → Int) (c : Nat) :
    (l.map fun d => if f d = 2 then c else 0).sum =
      c * (l.filter fun d => decide (f d = 2)).length := by
  induction l with
  | nil => exact (Nat.mul_zero _).symm
  | cons d l ih =>
    by_cases he : f d = 2
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq, if_pos he,
        List.length_cons, ih, Nat.mul_succ]
      omega
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq, if_neg he,
        Nat.zero_add, ih]

/-- A word of length n reaching height 2n is composed entirely of
steps of height two. The multiplicity of those steps fixes the count. -/
private theorem first_height (n r : Nat) (f : Point → Int)
    (ha : ∀ d p, f (shift d p) = f d + f p)
    (hb : ∀ t p, Reach t p → f p ≤ 2*(t:Int))
    (hm : ∀ d ∈ moves, f d ≤ 2)
    (hc : (moves.filter fun d => decide (f d = 2)).length = r) :
    hits n (high n f) = r^n := by
  induction n with
  | zero =>
    have h := ha (0,0,0) (0,0,0)
    have hz : high 0 f (0,0,0) := by
      change f (0,0,0) = f (0,0,0) + f (0,0,0) at h
      unfold high
      omega
    simp only [hits, finish, if_pos hz, Nat.pow_zero]
  | succ n ih =>
    unfold hits at ih ⊢
    rw [finish_step _ _ _ (show free (0,0,0) from trivial)]
    -- A nonmaximal first letter leaves a deficit that no remaining step can repair.
    have term (d : Point) (hd : d ∈ moves) :
        finish n (pull d free) (pull d (high (n+1) f)) =
          if f d = 2 then r^n else 0 := by
      by_cases he : f d = 2
      · rw [if_pos he, ← ih]
        refine finish_congr (fun _ _ _ _ => Iff.rfl) ?_
        intro p _
        simp only [pull, high, ha]
        omega
      · rw [if_neg he]
        apply finish_zero
        intro p hp
        have := hm d hd
        have := hb _ _ hp
        simp only [pull, high, ha]
        omega
    -- Each maximizing letter leaves the same number of suffixes.
    rw [List.map_congr_left term, first_sum, hc, Nat.pow_succ]

/-- Count a union by adding the two endpoint counts and correcting for their intersection. -/
private theorem hits_join (n : Nat) (A B : Window) :
    hits n (fun p => A p ∨ B p) + hits n (fun p => A p ∧ B p) =
      hits n A + hits n B := by
  -- Split the union according to whether the first test holds.
  have h₁ : hits n (fun p => A p ∨ B p) = hits n A + hits n (fun p => ¬ A p ∧ B p) := by
    apply finish_split
    intro p _
    by_cases h : A p <;> simp [h]
  have h₂ : hits n B = hits n (fun p => A p ∧ B p) + hits n (fun p => ¬ A p ∧ B p) := by
    apply finish_split
    intro p _
    by_cases h : A p <;> simp [h]
  omega

/-- When every shorter prefix is safe, the entire loss occurs at the endpoint. -/
private theorem first_loss {n : Nat} {B E : Window}
    (h : ∀ i, i < n → ∀ p, Reach i p → B p)
    (he : ∀ p, Reach n p → (¬ B p ↔ E p)) :
    stay n B + hits n E = hits n free := by
  -- The shorter prefixes never leave the window, so only the endpoint test matters.
  have ha : stay n B = hits n B :=
    finish_congr (fun i hi p hp => iff_true_intro (h i hi p hp)) (fun _ _ => Iff.rfl)
  rw [ha]
  symm
  apply finish_split
  intro p hp
  have hh := he _ hp
  by_cases hv : B p <;> simp [free, ← hh, hv]

/-- Three steps maximize the sum of the three coordinates at each move. -/
private theorem first_H (n : Nat) : hits n (high n H) = 3^n := by
  apply first_height
  · intro d p; simp only [H, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold H; omega
  · decide
  · decide

/-- There are three choices per move at maximum height with the third sign reversed. -/
private theorem first_J (n : Nat) : hits n (high n J) = 3^n := by
  apply first_height
  · intro d p; simp only [J, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold J; omega
  · decide
  · decide

/-- There are three choices per move at maximum height with the second sign reversed. -/
private theorem first_K (n : Nat) : hits n (high n K) = 3^n := by
  apply first_height
  · intro d p; simp only [K, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold K; omega
  · decide
  · decide

/-- There are three choices per move when the last two signs are reversed. -/
private theorem first_L (n : Nat) : hits n (high n L) = 3^n := by
  apply first_height
  · intro d p; simp only [L, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold L; omega
  · decide
  · decide

/-- Double the first coordinate to put its one-step maximum at two. -/
private def XX (p : Point) : Int := 2*p.1

/-- Four letters per step attain the largest possible first coordinate. -/
private theorem first_XX (n : Nat) : hits n (high n XX) = 4^n := by
  apply first_height
  · intro d p; simp only [XX, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold XX; omega
  · decide
  · decide

/-- Add the first two coordinates to detect one shared maximal direction. -/
private def XY (p : Point) : Int := p.1+p.2.1

/-- Only the repeated step increasing both first coordinates maximizes their sum. -/
private theorem first_XY (n : Nat) : hits n (high n XY) = 1 := by
  rewrite [← Nat.one_pow n]
  apply first_height
  · intro d p; simp only [XY, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold XY; omega
  · decide
  · decide

/-- Subtract the second coordinate from the first. -/
private def XnY (p : Point) : Int := p.1-p.2.1

/-- One word maximizes the difference between the first two coordinates. -/
private theorem first_XnY (n : Nat) : hits n (high n XnY) = 1 := by
  rewrite [← Nat.one_pow n]
  apply first_height
  · intro d p; simp only [XnY, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold XnY; omega
  · decide
  · decide

/-- Add the first and third coordinates. -/
private def XZ (p : Point) : Int := p.1+p.2.2

/-- One word maximizes the sum of the first and third coordinates. -/
private theorem first_XZ (n : Nat) : hits n (high n XZ) = 1 := by
  rewrite [← Nat.one_pow n]
  apply first_height
  · intro d p; simp only [XZ, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold XZ; omega
  · decide
  · decide

/-- Subtract the third coordinate from the first. -/
private def XnZ (p : Point) : Int := p.1-p.2.2

/-- One word maximizes the difference between the first and third coordinates. -/
private theorem first_XnZ (n : Nat) : hits n (high n XnZ) = 1 := by
  rewrite [← Nat.one_pow n]
  apply first_height
  · intro d p; simp only [XnZ, shift]; omega
  · intro t p hp; unfold Reach at hp; unfold XnZ; omega
  · decide
  · decide

/-- Either diagonal with a positive second sign reaches maximum height. -/
private def upperPair (n : Nat) : Window := fun p => high n H p ∨ high n J p
/-- Either diagonal with a negative second sign reaches maximum height. -/
private def lowerPair (n : Nat) : Window := fun p => high n K p ∨ high n L p
/-- At least one of the four diagonals with positive first sign reaches maximum height. -/
private def allFour (n : Nat) : Window := fun p => upperPair n p ∨ lowerPair n p

/-- Two sign choices on the last coordinate share exactly one maximal word. -/
private theorem first_upper (n : Nat) :
    hits n (upperPair n) + 1 = 2 * 3^n := by
  -- Simultaneously maximizing the two heights forces every step to increase both first coordinates.
  have e : hits n (fun p => high n H p ∧ high n J p) = 1 := by
    rw [← first_XY n]
    apply finish_congr (fun _ _ _ _ => Iff.rfl)
    intro p hp
    simp only [Reach,high,H,J,XY] at hp ⊢
    omega
  have h := hits_join n (high n H) (high n J)
  rw [first_H, first_J, e] at h
  unfold upperPair
  omega

/-- The two lower diagonals share one maximizing word. -/
private theorem first_lower (n : Nat) :
    hits n (lowerPair n) + 1 = 2 * 3^n := by
  have e : hits n (fun p => high n K p ∧ high n L p) = 1 := by
    rw [← first_XnY n]
    apply finish_congr (fun _ _ _ _ => Iff.rfl)
    intro p hp
    simp only [Reach,high,K,L,XnY] at hp ⊢
    omega
  have h := hits_join n (high n K) (high n L)
  rw [first_K, first_L, e] at h
  unfold lowerPair
  omega

/-- When there are four faces, the two pairs have exactly two shared words. -/
private theorem first_four (n : Nat) (hn : 0 < n) :
    hits n (allFour n) + 4 = 4 * 3^n := by
  -- A word common to both pairs maximizes either the sum or the difference of the first and third
  -- coordinates.
  have e : hits n (fun p => upperPair n p ∧ lowerPair n p) =
      hits n (high n XZ) + hits n (high n XnZ) := by
    apply finish_split
    intro p hp
    simp only [Reach,upperPair,lowerPair,high,H,J,K,L,XZ,XnZ] at hp ⊢
    omega
  rw [first_XZ, first_XnZ] at e
  have h := hits_join n (upperPair n) (lowerPair n)
  rw [e] at h
  have a := first_upper n
  have b := first_lower n
  unfold allFour
  omega

/-- Every power of four has remainder one on division by three. -/
private theorem four_mod_three (n : Nat) : 4^n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- At the first reachable exit, the coordinate and diagonal losses differ
even if the latter includes ties from one or two vanishing coordinates. -/
theorem first_different (k : Nat) (u v : Int) (hu : 0 ≤ u) (hv : u ≤ v) :
    stay (k+1) (fun p => H p ≤ 2*(k:Int) ∧ J p ≤ 2*(k+u) ∧
      K p ≤ 2*(k+v) ∧ L p ≤ 2*(k+u+v)) ≠
    stay (k+1) (fun p => X p ≤ (k:Int)) := by
  let B : Window := fun p => H p ≤ 2*(k:Int) ∧ J p ≤ 2*(k+u) ∧
      K p ≤ 2*(k+v) ∧ L p ≤ 2*(k+u+v)
  -- Before the first exit length all four diagonal constraints hold automatically.
  have pre : ∀ i, i < k+1 → ∀ p, Reach i p → B p := by
    intro i hi p hp
    simp only [Reach, B, H, J, K, L] at hp ⊢
    omega
  -- A square exit uses one of four maximizing letters at every step.
  have x : stay (k+1) (fun p => X p ≤ (k:Int)) + 4^(k+1) = hits (k+1) free := by
    rw [← first_XX (k+1)]
    apply first_loss
    · intro i hi p hp
      simp only [Reach,X] at hp ⊢
      omega
    · intro p hp
      simp only [Reach,X,high,XX] at hp ⊢
      omega
  intro heq
  rw [← heq] at x
  change stay (k+1) B + 4^(k+1) = hits (k+1) free at x
  -- Zero offsets determine which diagonals can tie for this first loss.
  by_cases h₁ : u = 0
  · by_cases h₂ : v = 0
    · have e : ∀ p, Reach (k+1) p → (¬B p ↔ allFour (k+1) p) := by
        intro p hp
        simp only [Reach,B,H,J,K,L,allFour,upperPair,lowerPair,high] at hp ⊢
        omega
      have c := first_loss pre e
      have b := first_four (k+1) (by omega)
      -- Four tied diagonals give a different residue modulo three from the square.
      have t := four_mod_three (k+1)
      rw [Nat.pow_succ] at b
      omega
    · have e : ∀ p, Reach (k+1) p → (¬B p ↔ upperPair (k+1) p) := by
        intro p hp
        simp only [Reach,B,H,J,K,L,upperPair,high] at hp ⊢
        omega
      have c := first_loss pre e
      -- Two tied diagonals lose an odd number of walks, unlike the square.
      have b := first_upper (k+1)
      rw [Nat.pow_succ] at x
      omega
  · have e : ∀ p, Reach (k+1) p → (¬B p ↔ high (k+1) H p) := by
      intro p hp
      simp only [Reach,B,H,J,K,L,high] at hp ⊢
      omega
    have c := first_loss pre e
    -- With just one active diagonal the two loss counts are distinct powers.
    rw [first_H] at c
    have h : 3^(k+1) < 4^(k+1) := Nat.pow_lt_pow_left (by decide) (by omega)
    omega

end Synergetics.FCC.History
