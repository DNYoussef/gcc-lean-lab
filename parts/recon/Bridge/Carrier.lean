import Bridge.Arithmetic

/-! Compare three observations on any two optimal 240-direction codes.
One list of positive integer inputs is fixed before either geometry is given. -/

/-!
References. An `admissible` family consists of unit vectors in R^8 with
distinct-pair inner products at most 1/2. With the separate 240-element
hypothesis in `universal`, it describes a kissing arrangement of 240 unit
spheres. E. Bannai and N. J. A. Sloane, "Uniqueness of Certain
Spherical Codes", Canadian Journal of Mathematics 33(2) (1981) 437-449,
doi:10.4153/CJM-1981-038-7 (publisher page, abstract read 2026-12-16), show
that this arrangement is essentially unique and comes from E8. The theorems
here do not use that result (they use the repo's `optimal_distribution`),
and `universal` proves that equality of the fixed readings is equivalent to
equality of the labelled Gram matrices, which uniqueness up to isometry does
not give.
-/
noncomputable section
namespace Bridge.Carrier
open Arithmetic Equivalence Geometry Probes Observations.Contacts
  Synergetics.RationalTrig Synergetics.RationalTrig.Kissing Real Finset

theorem assign (T : Type*) [Fintype T] (d : ℕ) :
    ∃ P : T → ℕ, Function.Injective P ∧ ∀ t, (P t).Prime ∧ d < P t := by
  let S := {p : ℕ | p.Prime} \ Set.Iic d
  have inf : S.Infinite := Nat.infinite_setOf_prime.diff (Set.finite_Iic _)
  let E : T ↪ ℕ := (Fintype.equivFin T).toEmbedding.trans Fin.valEmbedding
  let f := Set.Infinite.natEmbedding S inf
  refine ⟨fun t => (f (E t)).val,fun i j h => E.injective (f.injective (Subtype.ext h)),?_⟩
  intro t
  have y := (f (E t)).property
  exact ⟨y.1,lt_of_not_ge y.2⟩

variable {I : Type*} [Fintype I] [LinearOrder I]

abbrev Pair (I : Type*) [LinearOrder I] := {x : I × I // x.1 < x.2}

def admissible (P : I → Fin 8 → ℝ) :=
  (∀ i, q (P i) = 1) ∧ ∀ i j, i ≠ j → P i ⬝ᵥ P j ≤ 1/2

def gram (P : I → Fin 8 → ℝ) (i j : I) := P i ⬝ᵥ P j

def reads (P : I → Fin 8 → ℝ) (z : I → ℕ) :=
  field (neighbors P) (fun i => log (z i))

theorem common_gram {P Q : I → Fin 8 → ℝ} (hp : admissible P) (hq : admissible Q)
    (size : Fintype.card I = 240)
    (same : ∀ i j, i < j → common P i j = common Q i j) : gram P = gram Q := by
  have aux (i j : I) (lt : i < j) : P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := by
    have e := same i j lt
    rcases table P hp.1 hp.2 size i j lt.ne with h|h|h|h <;>
      rcases table Q hq.1 hq.2 size i j lt.ne with k|k|k|k <;>
      first | exact h.1.trans k.1.symm | (rw [h.2,k.2] at e; contradiction)
  funext i j
  rcases lt_trichotomy i j with lt|eq|gt
  · exact aux i j lt
  · subst j; exact (hp.1 i).trans (hq.1 i).symm
  · rw [gram,gram,dotProduct_comm (P i),dotProduct_comm (Q i)]
    exact aux j i gt

/-- All unordered pairs, one aggregate integer, no fitted coordinates. -/
theorem universal (size : Fintype.card I = 240) :
    ∃ (p : Pair I → ℕ) (z : I → ℕ), Function.Injective p ∧
      (∀ t, (p t).Prime ∧ 56 < p t) ∧ (∀ i, 0 < z i) ∧
      (∀ P : I → Fin 8 → ℝ, admissible P → ∀ t : Pair I,
        padicValNat (p t) (output (neighbors P) z) = common P t.val.1 t.val.2) ∧
      (∀ P Q : I → Fin 8 → ℝ, admissible P → admissible Q →
        (reads P z = reads Q z ↔ gram P = gram Q) ∧
        (reads P z = reads Q z ↔ profile (neighbors P) = profile (neighbors Q))) := by
  obtain ⟨p,inj,pf⟩ := assign (Pair I) 56
  obtain ⟨z,zp,pk⟩ := pack (J := I) (show 0 < 56 by decide)
    (fun t : Pair I => t.val.1) (fun t => t.val.2) p (fun t => (pf t).1)
    (fun t => lt_trans (by decide : 2 < 56) (pf t).2) (fun t => (pf t).2) inj
  have pos : ∀ i, 0 < z i := fun i => (zp i).1
  have deg (P : I → Fin 8 → ℝ) (h : admissible P) (i : I) : (neighbors P i).card = 56 :=
    (optimal_distribution P h.1 h.2 size i).2.2.2
  have val (P : I → Fin 8 → ℝ) (h : admissible P) (t : Pair I) :
      padicValNat (p t) (output (neighbors P) z) = common P t.val.1 t.val.2 :=
    (pk _ (deg P h) t).trans (shared_contact P _ _)
  refine ⟨p,z,inj,pf,pos,val,?_⟩
  intro P Q hp hq
  have live (A : I → Fin 8 → ℝ) (ha : admissible A) (i : I) :
      (neighbors A i).Nonempty := card_pos.mp (by rw [deg A ha]; decide)
  have nzero (A : I → Fin 8 → ℝ) (ha : admissible A) :
      0 < (output (neighbors A) z : ℝ) := Nat.cast_pos.mpr
    (prod_pos fun i _ => sum_pos (fun k _ => pos k) (live A ha i))
  have g : reads P z = reads Q z ↔ gram P = gram Q := by
    constructor
    · intro e
      rw [reads,reads,← real_reading _ (live P hp) _ pos,← real_reading _ (live Q hq) _ pos] at e
      have eq : output (neighbors P) z = output (neighbors Q) z :=
        Nat.cast_injective (R := ℝ) (log_injOn_pos (nzero P hp) (nzero Q hq) e)
      apply common_gram hp hq size
      intro i j lt
      let t : Pair I := ⟨(i,j),lt⟩
      exact (val P hp t).symm.trans ((congrArg (padicValNat (p t)) eq).trans (val Q hq t))
    · intro e
      have geom (i j : I) : P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := congrFun (congrFun e i) j
      have same : neighbors P = neighbors Q := by funext i; ext j; simp [neighbors,geom]
      rw [reads,reads,same]
  refine ⟨g,g.trans ?_⟩
  rw [profile_iff_gram P Q hp.1 hq.1 hp.2 hq.2 size]
  exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => funext fun i => funext (h i)⟩

end Bridge.Carrier
