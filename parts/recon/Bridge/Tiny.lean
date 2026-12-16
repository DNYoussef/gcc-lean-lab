import Bridge.Coarse

/-! Exact integer implementation of one GK experiment per pair.
For a common baseline and two fixed boosts, modulus 5 is optimal.
The bit at residue 2 is enough to recover all labelled Gram entries. -/
noncomputable section
namespace Bridge.Tiny
open Bridge.Coarse Bridge.Carrier Bridge.Arithmetic Observations.Contacts
  Synergetics.RationalTrig.Kissing Finset
variable {I T : Type*} [Fintype I] [DecidableEq I]
  {P : Code I} (hp : admissible P) (size : Fintype.card I = 240)

def weights (i j : I) (w a b : ℕ) (k : I) : ℕ :=
  w + (if k = i then a else 0) + (if k = j then b else 0)

def formula (w a b c : ℕ) : ℕ :=
  (56*w)^(128+c) * (56*w+a)^(56-c) * (56*w+b)^(56-c) * (56*w+a+b)^c

def probe (P : Code I) (w a b : ℕ) (i j : I) : ℕ :=
  output (neighbors P) (weights i j w a b)

include hp size

theorem logarithm (i j : I) {w : ℕ} (pos : 0 < w) (a b : ℕ) :
    Real.log (probe P w a b i j) =
      Equivalence.field (neighbors P) (fun k => Real.log (weights i j w a b k)) := by
  apply real_reading
  · intro k
    exact card_pos.mp (by change 0 < Synergetics.RationalTrig.Kissing.multiplicity P k (1/2)
                          rw [(optimal_distribution P hp.1 hp.2 size k).2.2.2]; decide)
  · intro k
    unfold weights
    omega

theorem count_product (i j : I) (w a b : ℕ) :
    probe P w a b i j = formula w a b (common P i j) := by
  let A := fun k => P i ⬝ᵥ P k = 1/2
  let B := fun k => P j ⬝ᵥ P k = 1/2
  let C (R : I → Prop) [DecidablePred R] := (univ.filter R).card
  have ca : C A = 56 := (optimal_distribution P hp.1 hp.2 size i).2.2.2
  have cb : C B = 56 := (optimal_distribution P hp.1 hp.2 size j).2.2.2
  have cc : C (fun k => A k ∧ B k) = common P i j := rfl
  have split (R S : I → Prop) [DecidablePred R] [DecidablePred S] :
      C (fun k => R k ∧ S k) + C (fun k => R k ∧ ¬ S k) = C R := by
    simpa only [C,filter_filter] using filter_card_add_filter_neg_card_eq_card (s := univ.filter R) S
  have ca' := split A B
  have cb' := split B A
  have rev : C (fun k => B k ∧ A k) = C (fun k => A k ∧ B k) := by
    simp only [C,and_comm]
  have rev' : C (fun k => B k ∧ ¬ A k) = C (fun k => ¬ A k ∧ B k) := by
    simp only [C,and_comm]
  have cn := split (fun k => ¬ A k) B
  have all' : C A + C (fun k => ¬ A k) = 240 :=
    (filter_card_add_filter_neg_card_eq_card (s := univ) A).trans (card_univ.trans size)
  have c00 : C (fun k => ¬ A k ∧ ¬ B k) = 128 + common P i j := by omega
  have c01 : C (fun k => ¬ A k ∧ B k) = 56 - common P i j := by omega
  have c10 : C (fun k => A k ∧ ¬ B k) = 56 - common P i j := by omega
  have localrow (k : I) : ∑ l ∈ neighbors P k, weights i j w a b l =
      (if ¬ A k ∧ ¬ B k then 56*w else 1) *
      (if A k ∧ ¬ B k then 56*w+a else 1) *
      (if ¬ A k ∧ B k then 56*w+b else 1) *
      (if A k ∧ B k then 56*w+a+b else 1) := by
    have e : (neighbors P k).card = 56 := (optimal_distribution P hp.1 hp.2 size k).2.2.2
    have u : i ∈ neighbors P k ↔ A k := by simp [neighbors,A,dotProduct_comm (P k) (P i)]
    have v : j ∈ neighbors P k ↔ B k := by simp [neighbors,B,dotProduct_comm (P k) (P j)]
    simp only [weights,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',e,u,v]
    by_cases ai : A k <;> by_cases bj : B k <;> simp [ai,bj]
  simp only [probe,output,localrow,prod_mul_distrib,← prod_filter,prod_const,formula]
  unfold C at c00 c01 c10 cc
  rw [c00,c10,c01,cc,mul_pow]

theorem processed (w a b : ℕ) (f : ℕ → T) :
    (∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → f (probe P w a b i j) = f (probe Q w a b i j)) →
        Carrier.gram P = Carrier.gram Q) ↔
    f (formula w a b 1) ≠ f (formula w a b 27) := by
  rw [← classification hp size (fun n => f (formula w a b n))]
  constructor
  · intro h Q hq e
    apply h Q hq
    intro i j ne
    rw [count_product hp size,count_product hq size]
    exact e i j ne
  · intro h Q hq e
    apply h Q hq
    intro i j ne
    simpa only [count_product hp size,count_product hq size] using e i j ne

theorem bit :
    ∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe Q 1 1 1 i j % 5 = 2)) →
        Carrier.gram P = Carrier.gram Q := by
  intro Q hq same
  apply (processed hp size 1 1 1 (fun y => decide (y % 5 = 2))).mpr (by decide +kernel) Q hq
  exact fun i j ne => decide_eq_decide.mpr (same i j ne)

omit hp size [Fintype I] [DecidableEq I] in
private theorem collapse (w a b m : ℕ) (pos : 0 < m) (lt : m < 5) :
    formula w a b 1 ≡ formula w a b 27 [MOD m] := by
  by_cases div : m ∣ 56
  · have zero (c : ℕ) : m ∣ formula w a b c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow (dvd_mul_of_dvd_left div w) (by omega : 128+c ≠ 0)) _) _) _
    exact (Nat.modEq_zero_iff_dvd.mpr (zero 1)).trans (Nat.modEq_zero_iff_dvd.mpr (zero 27)).symm
  have eq : m = 3 := by interval_cases m <;> first | rfl | exact (div (by decide)).elim
  subst m
  have step (n : ℕ) : n ^ 27 ≡ n [MOD 3] := by
    have u := Nat.mod_modEq n 3
    refine ((u.pow 27).symm.trans ?_).trans u
    have small := Nat.mod_lt n (by decide : 0 < 3)
    generalize n % 3 = r at *
    interval_cases r <;> decide
  have shift (n r : ℕ) : n^(r+27) ≡ n^(r+1) [MOD 3] := by
    rw [pow_add,pow_succ]
    exact (Nat.ModEq.refl _).mul (step n)
  exact ((((shift (56*w) 128).symm.mul (shift (56*w+a) 28)).mul
    (shift (56*w+b) 28)).mul (by simpa only [pow_one] using (step (56*w+a+b)).symm :
      (56*w+a+b)^1 ≡ (56*w+a+b)^27 [MOD 3]))

theorem no_smaller (w a b m : ℕ) (pos : 0 < m) (lt : m < 5) :
    ¬ (∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → probe P w a b i j % m = probe Q w a b i j % m) →
        Carrier.gram P = Carrier.gram Q) :=
  fun h => (processed hp size w a b (fun y => y % m)).mp h (collapse w a b m pos lt)


theorem residue (i j : I) (ne : i ≠ j) :
    probe P 1 1 1 i j % 5 = 2 ↔ P i ⬝ᵥ P j = -1/2 := by
  rw [count_product hp size]
  rcases table P hp.1 hp.2 size i j ne with h|h|h|h <;>
    rw [h.1,h.2] <;> first | exact iff_of_true (by decide +kernel) rfl |
      exact iff_of_false (by decide +kernel) (by norm_num)

theorem bit_iff {Q : Code I} (hq : admissible Q) :
    (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe Q 1 1 1 i j % 5 = 2)) ↔
      Carrier.gram P = Carrier.gram Q := by
  refine ⟨bit hp size Q hq,fun h i j ne => ?_⟩
  rw [residue hp size i j ne,residue hq size i j ne]
  exact iff_of_eq (congrArg (fun v : ℝ => v = -1/2) (congrFun (congrFun h i) j))

theorem bit_iff_entropy {Q : Code I} (hq : admissible Q) :
    (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe Q 1 1 1 i j % 5 = 2)) ↔
      Equivalence.profile (neighbors P) = Equivalence.profile (neighbors Q) := by
  rw [bit_iff hp size hq,Equivalence.profile_iff_gram P Q hp.1 hq.1 hp.2 hq.2 size]
  exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => funext fun i => funext (h i)⟩

theorem symmetry (σ : Equiv.Perm I) :
    (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe P 1 1 1 (σ i) (σ j) % 5 = 2)) ↔
      (∀ i j, P (σ i) ⬝ᵥ P (σ j) = P i ⬝ᵥ P j) := by
  have hq : admissible (P ∘ σ) :=
    ⟨fun x => hp.1 (σ x),fun x y xy => hp.2 _ _ (σ.injective.ne xy)⟩
  have e (i j : I) (ne : i ≠ j) :
      probe P 1 1 1 (σ i) (σ j) % 5 = 2 ↔ probe (P ∘ σ) 1 1 1 i j % 5 = 2 := by
    rw [residue hp size _ _ (σ.injective.ne ne),residue hq size _ _ ne]
    rfl
  constructor
  · intro h i j
    have g := (bit_iff hp size hq).mp (fun a b ne => (h a b ne).trans (e a b ne))
    exact (congrFun (congrFun g i) j).symm
  · intro h i j ne
    rw [e i j ne]
    exact (bit_iff hp size hq).mpr (funext fun a => funext fun b => (h a b).symm) i j ne

end Bridge.Tiny
