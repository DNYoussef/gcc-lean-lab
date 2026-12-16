import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

/-!
# Orientation lower bound by a dimension count (I20)

Source: `Downloads/math/Cohn.pdf` (Cohn brief), pages 2 and 3.

Page 2: every rotated copy's span `V` of quartic evaluations contains the common space
`|x|^2 * (quadratics)` of dimension 36, so `dim(V_1 + ... + V_m) <= min(330, 36 + 84 m)`.
Page 3, "A broader problem": "Suppose a spherical design in dimension d has an isotropic sixth
moment and quartic evaluation rank r. Let q = d(d+1)/2 and N = binomial(d+3,4). The same
argument bounds the m-copy rank by q + m(r - q). When r > q, at least the ceiling of
(N - q)/(r - q) copies is necessary."

What is proved here (the linear-algebra counting step, over any division ring):
* `finrank_sup_le`: if subspaces `V_i` of `E` all contain a common subspace `Q` and each has
  dimension at most `r`, then `dim(Q + sum_{i in s} V_i) <= dim Q + |s| (r - dim Q)`.
* `card_ge_of_span`: if finitely many such `V_i` together span `E`, then
  `dim E <= dim Q + m (r - dim Q)` with `m` the number of copies, and, when `dim Q < r`,
  `ceil((dim E - dim Q)/(r - dim Q)) <= m`.
* `quartic_dim`, `quadratic_dim`: the coefficient spaces of homogeneous quartics and
  quadratics in `d` variables (functions on `Sym (Fin d) 4`, `Sym (Fin d) 2`) have dimensions
  `binomial(d+3, 4)` and `binomial(d+1, 2)`, so `N` and `q` above are those dimensions.
* `e8_four_orientations_needed`: in the quartic coefficient space in 8 variables
  (dimension 330), any family of copies, each spanned by 120 vectors (one per root line) and
  each containing a common 36-dimensional subspace, that spans everything has at least 4
  copies; and `ceil((330 - 36)/(120 - 36)) = 4`.

Not proved here, and taken as hypotheses: that an isotropic sixth moment forces each copy's
span to contain `|x|^2 * (quadratics)` (the source's differentiate-twice argument), and the
identification of point evaluations with fourth powers. Not proved at all: that E8 attains the
bound (the source's rank-330 certificate for four explicit rotations, computed modulo 1009 in
`Cohn-Proofs.zip: Checks/verify.py`), that one copy has rank exactly 120, and the almost-sure
sufficiency of four Haar-random rotations.
-/

namespace Connections.FisherOrientation

open Module

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Dimension count: copies sharing a common subspace `Q` add at most `r - dim Q` each. -/
theorem finrank_sup_le {J : Type*} (Q : Submodule F E) (V : J -> Submodule F E) (r : Nat)
    (hQ : forall i, Q <= V i) (hr : forall i, finrank F (V i) <= r) (s : Finset J) :
    finrank F (max Q (s.sup V) : Submodule F E)
      <= finrank F Q + s.card * (r - finrank F Q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, sup_bot_eq]
    simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    have h1 : (max Q (max (V a) (s.sup V)) : Submodule F E) = max (max Q (s.sup V)) (V a) := by
      rw [sup_comm (V a), <- sup_assoc]
    rw [h1]
    have key := Submodule.finrank_sup_add_finrank_inf_eq (max Q (s.sup V)) (V a)
    have hQi : finrank F Q <= finrank F (min (max Q (s.sup V)) (V a) : Submodule F E) :=
      Submodule.finrank_mono (le_inf le_sup_left (hQ a))
    have hQr : finrank F Q <= r := (Submodule.finrank_mono (hQ a)).trans (hr a)
    have hra := hr a
    rw [Nat.add_one_mul]
    generalize s.card * (r - finrank F Q) = T at *
    omega

/-- The source's counting bound: `m` copies that span `E` need `N <= q + m (r - q)`, hence
`ceil((N - q)/(r - q)) <= m` when `r > q`. -/
theorem card_ge_of_span {J : Type*} [Fintype J] (Q : Submodule F E) (V : J -> Submodule F E)
    (r : Nat) (hQ : forall i, Q <= V i) (hr : forall i, finrank F (V i) <= r)
    (hspan : Finset.univ.sup V = Top.top) :
    finrank F E <= finrank F Q + Fintype.card J * (r - finrank F Q)
      /\ (finrank F Q < r ->
        Int.ceil (((finrank F E : Real) - finrank F Q) / ((r : Real) - finrank F Q))
          <= Fintype.card J) := by
  have h := finrank_sup_le Q V r hQ hr Finset.univ
  rw [hspan, sup_top_eq, finrank_top, Finset.card_univ] at h
  refine And.intro h fun hqr => ?_
  rw [Int.ceil_le]
  have hpos : (0 : Real) < (r : Real) - finrank F Q := by
    have : ((finrank F Q : Nat) : Real) < (r : Real) := by exact_mod_cast hqr
    linarith
  have hc : ((finrank F E : Nat) : Real)
      <= (finrank F Q : Real) + (Fintype.card J : Real) * ((r - finrank F Q : Nat) : Real) := by
    exact_mod_cast h
  rw [Nat.cast_sub hqr.le] at hc
  push_cast
  -- (N - q)/(r - q) = m - (m (r - q) - (N - q))/(r - q), and the subtracted term is >= 0.
  have hnn : 0 <= ((Fintype.card J : Real) * ((r : Real) - finrank F Q)
      - ((finrank F E : Real) - finrank F Q)) / ((r : Real) - finrank F Q) :=
    div_nonneg (by linarith) hpos.le
  have heq : ((finrank F E : Real) - finrank F Q) / ((r : Real) - finrank F Q)
      = (Fintype.card J : Real) - ((Fintype.card J : Real) * ((r : Real) - finrank F Q)
        - ((finrank F E : Real) - finrank F Q)) / ((r : Real) - finrank F Q) := by
    have hne := hpos.ne'
    field_simp
    ring
  linarith

/-- Homogeneous quartics in `d` variables: coefficient space of dimension `binomial(d+3, 4)`. -/
theorem quartic_dim (d : Nat) : finrank F (Sym (Fin d) 4 -> F) = (d + 3).choose 4 := by
  rw [finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl

/-- Homogeneous quadratics in `d` variables: dimension `binomial(d+1, 2) = d(d+1)/2`. -/
theorem quadratic_dim (d : Nat) : finrank F (Sym (Fin d) 2 -> F) = (d + 1).choose 2 := by
  rw [finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl

theorem choose_two_eq (d : Nat) : (d + 1).choose 2 = d * (d + 1) / 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- The E8 instance of the bound (necessity only). In the 330-dimensional space of quartic
coefficients in 8 variables, take copies `V i`, each spanned by 120 vectors (one evaluation per
root line) and each containing a common 36-dimensional subspace `Q`. If they span the whole
space, there are at least four copies, and the source's ceiling is exactly 4. Whether four
copies of E8 do span is NOT proved here. -/
theorem e8_four_orientations_needed {J : Type*} [Fintype J]
    (Q : Submodule F (Sym (Fin 8) 4 -> F)) (hq : finrank F Q = 36)
    (f : J -> Fin 120 -> (Sym (Fin 8) 4 -> F))
    (hQ : forall i, Q <= Submodule.span F (Set.range (f i)))
    (hspan : Finset.univ.sup (fun i => Submodule.span F (Set.range (f i))) = Top.top) :
    4 <= Fintype.card J
      /\ Int.ceil (((330 : Real) - 36) / ((120 : Real) - 36)) = 4 := by
  have hr : forall i, finrank F (Submodule.span F (Set.range (f i))) <= 120 := by
    intro i
    simpa using finrank_range_le_card (R := F) (f i)
  have h := (card_ge_of_span Q _ 120 hQ hr hspan).1
  rw [quartic_dim, hq] at h
  have h330 : (8 + 3).choose 4 = 330 := by decide
  rw [h330] at h
  refine And.intro (by omega) ?_
  rw [Int.ceil_eq_iff]
  norm_num

/-- `q = d(d+1)/2 = 36` and `N = binomial(d+3, 4) = 330` at `d = 8`; three copies reach at
most `36 + 3 * 84 = 288 < 330`. -/
theorem e8_numbers : 8 * (8 + 1) / 2 = 36 /\ (8 + 3).choose 4 = 330
    /\ 36 + 3 * (120 - 36) = 288 := by decide

end Connections.FisherOrientation
