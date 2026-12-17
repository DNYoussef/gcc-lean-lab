import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

/-!
# Orientation lower bound by a dimension count (I20)

Source: the project's private Cohn brief (not published).

First part of the brief: every rotated copy's span `V` of quartic evaluations contains the common space
`|x|^2 * (quadratics)` of dimension 36, so `dim(V_1 + ... + V_m) <= min(330, 36 + 84 m)`.
Its broader statement: if a spherical design in dimension d has an isotropic sixth moment
(the average of (u . x)^6 over the design points u is a constant times |x|^6 for every x) and
quartic evaluation rank r, with q = d(d+1)/2 and N = binomial(d+3,4), the same argument bounds
the m-copy rank by q + m(r - q); when r > q, at least the ceiling of (N - q)/(r - q) copies is
necessary. The ceiling comes from requiring the rank bound to reach N when the copies span the
whole quartic space.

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
  (dimension 330), any family of copies, 120 vectors per copy, each
  copy's span containing a common 36-dimensional subspace, that spans everything has at least
  4 copies; and `ceil((330 - 36)/(120 - 36)) = 4`.

The theorem assumes each copy contains `Q`. Applying it to E8 requires deriving that
containment from sixth-moment isotropy and identifying the root-line point evaluations with
fourth powers (a point evaluation and the fourth power of a linear form have the same entries
only after rescaling the monomial coordinates by multinomial coefficients). Both steps are
outside this formalization. Not proved at all: that E8 attains
the bound (the brief's rank-330 certificate for four explicit rotations, computed modulo 1009
by a private script, not published), that one copy has rank exactly 120, and the almost-sure
sufficiency of four Haar-random rotations.

Idea of the argument. Each copy contributes a subspace V_i that already contains the shared
subspace Q, so after Q is counted, copy i can add at most r - dim Q new dimensions. Adding the
copies one at a time, each step uses the two-subspace dimension formula
dim(A + B) = dim A + dim B - dim(A meet B), together with dim(A meet B) >= dim Q because both
A and B contain Q. If the copies together span E, the total dim E is therefore at most
dim Q + m (r - dim Q), and solving for m gives the ceiling bound. The counts N = 330, q = 36,
r = 120 are then arithmetic: 330 <= 36 + 84 m forces m >= 3.5, hence m >= 4.

Comparison with the literature. The two-subspace dimension formula is textbook linear algebra;
a proof of it is in [Provine2003] (Problem 8(b), read in full); in Lean it is
`Submodule.finrank_sup_add_finrank_inf_eq`. `finrank_sup_le` uses that formula at each step of an
induction over the copies; the ceiling bound then follows by division. The number 330 is the
count of degree-4 monomials in 8 variables (multisets of size 4 from 8 letters; stars and bars,
or directly `Sym.card_sym_eq_choose`). That E8 has 240
minimal vectors is stated in [WikiEightLattice2026]; grouping them into 120 antipodal lines is our
own halving, not quoted from it. We did not find the "rotated copies must span the quartics"
counting bound stated in the sources consulted (searches on spanning quartics by rotated E8
copies, on spherical designs and evaluation functionals, and on rank bounds for orientations;
pages opened: the E8 lattice article and the linear-algebra solution above; a page on rotated
E8 copies could not be loaded). A failed search does not show absence.

References
* [Provine2003] J. Provine, "Math 23a Solution Set 3, Problem 8(b)", Harvard University course
  notes, 2003 (proof of dim(U + W) = dim U + dim W - dim(U meet W) for finite-dimensional V).
* [WikiEightLattice2026] Wikipedia contributors, "E8 lattice", Wikipedia, section Properties
  (240 minimal vectors).
-/

namespace Connections.FisherOrientation

open Module

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Dimension count: copies sharing a common subspace `Q` add at most `r - dim Q` each.
Precisely: if every `V i` contains `Q` and has dimension at most `r`, then for every finite
set `s` of indices the subspace `Q + sum_{i in s} V i` has dimension at most
`dim Q + |s| (r - dim Q)`. It holds because adding `V i` to the sum `A` counted so far raises the
dimension by `dim V i - dim (A meet V i)`, and both contain `Q`, so the rise is at most
`r - dim Q`. This is the engine of the file. -/
theorem finrank_sup_le {J : Type*} (Q : Submodule F E) (V : J -> Submodule F E) (r : Nat)
    (hQ : forall i, Q <= V i) (hr : forall i, finrank F (V i) <= r) (s : Finset J) :
    finrank F (max Q (s.sup V) : Submodule F E)
      <= finrank F Q + s.card * (r - finrank F Q) := by
  classical
  -- Induction on the finite index set s, adding one copy at a time.
  induction s using Finset.induction_on with
  | empty =>
    -- No copies: the sum of the copies is the zero subspace, adding it leaves Q, and s.card = 0
    -- makes the right-hand side dim Q.
    rw [Finset.sup_empty, sup_bot_eq]
    simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    -- Regroup the sum of subspaces as (Q + earlier copies) + V a, so that the two-subspace
    -- dimension formula applies to A = Q + earlier copies and B = V a.
    have h1 : (max Q (max (V a) (s.sup V)) : Submodule F E) = max (max Q (s.sup V)) (V a) := by
      rw [sup_comm (V a), <- sup_assoc]
    rw [h1]
    -- Dimension formula: dim(A + B) + dim(A meet B) = dim A + dim B.
    have key := Submodule.finrank_sup_add_finrank_inf_eq (max Q (s.sup V)) (V a)
    -- Both A and B contain Q, so Q lies inside A meet B and dim(A meet B) >= dim Q.
    have hQi : finrank F Q <= finrank F (min (max Q (s.sup V)) (V a) : Submodule F E) :=
      Submodule.finrank_mono (le_inf le_sup_left (hQ a))
    have hQr : finrank F Q <= r := (Submodule.finrank_mono (hQ a)).trans (hr a)
    have hra := hr a
    rw [Nat.add_one_mul]
    generalize s.card * (r - finrank F Q) = T at *
    -- Linear arithmetic on natural numbers: dim(A + B) = dim A + dim B - dim(A meet B)
    -- <= (dim Q + T) + r - dim Q, which is the claimed bound with one more copy.
    omega

/-- The source's counting bound: `m` copies that span `E` need `N <= q + m (r - q)`, hence
`ceil((N - q)/(r - q)) <= m` when `r > q`. Here `N = dim E`, `q = dim Q`, every `V i` contains
`Q`, has dimension at most `r`, and the `V i` together span `E`. The first part is
`finrank_sup_le` applied to all indices; the second is division by `r - q > 0`. -/
theorem card_ge_of_span {J : Type*} [Fintype J] (Q : Submodule F E) (V : J -> Submodule F E)
    (r : Nat) (hQ : forall i, Q <= V i) (hr : forall i, finrank F (V i) <= r)
    (hspan : Finset.univ.sup V = Top.top) :
    finrank F E <= finrank F Q + Fintype.card J * (r - finrank F Q)
      /\ (finrank F Q < r ->
        Int.ceil (((finrank F E : Real) - finrank F Q) / ((r : Real) - finrank F Q))
          <= Fintype.card J) := by
  -- Apply the dimension count to all copies; since they span E, the left side is dim E.
  have h := finrank_sup_le Q V r hQ hr Finset.univ
  rw [hspan, sup_top_eq, finrank_top, Finset.card_univ] at h
  refine And.intro h fun hqr => ?_
  -- Ceiling: ceil x <= m exactly when x <= m, so it suffices to show (N - q)/(r - q) <= m.
  rw [Int.ceil_le]
  have hpos : (0 : Real) < (r : Real) - finrank F Q := by
    have : ((finrank F Q : Nat) : Real) < (r : Real) := by exact_mod_cast hqr
    linarith
  have hc : ((finrank F E : Nat) : Real)
      <= (finrank F Q : Real) + (Fintype.card J : Real) * ((r - finrank F Q : Nat) : Real) := by
    exact_mod_cast h
  rw [Nat.cast_sub hqr.le] at hc
  push_cast
  -- (N - q)/(r - q) = m - (m (r - q) - (N - q))/(r - q), and the subtracted term is >= 0
  -- because the first part gave N - q <= m (r - q) and the denominator r - q is positive.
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

/-- Homogeneous quartics in `d` variables: coefficient space of dimension `binomial(d+3, 4)`.
A quartic is determined by one coefficient per monomial, and monomials of degree 4 correspond to
multisets of size 4 drawn from `d` variables (stars and bars: `binomial(d+4-1, 4)` of them). -/
theorem quartic_dim (d : Nat) : finrank F (Sym (Fin d) 4 -> F) = (d + 3).choose 4 := by
  -- For functions into F on a finite set, the indicator functions of single points form a
  -- basis, so the dimension is the number of points.
  rw [finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl

/-- Homogeneous quadratics in `d` variables: dimension `binomial(d+1, 2) = d(d+1)/2`.
Same counting as `quartic_dim`, with multisets of size 2. -/
theorem quadratic_dim (d : Nat) : finrank F (Sym (Fin d) 2 -> F) = (d + 1).choose 2 := by
  rw [finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl

/-- `binomial(d+1, 2) = d(d+1)/2` in natural-number division: the two forms of `q` agree. -/
theorem choose_two_eq (d : Nat) : (d + 1).choose 2 = d * (d + 1) / 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- The E8 numbers in the counting bound (necessity only; a conditional dimension count, since
the statement assumes lists of 120 vectors with a common subspace and contains no roots or
rotations). In a 330-dimensional coefficient space (the quartics in 8 variables), take copies
`V i`, each spanned by a list of 120 vectors (in the intended application, one per root line)
and each containing a common 36-dimensional subspace `Q`. If they span the whole
space, there are at least four copies, and the source's ceiling is exactly 4. Whether four
copies of E8 do span is NOT proved here. -/
theorem e8_four_orientations_needed {J : Type*} [Fintype J]
    (Q : Submodule F (Sym (Fin 8) 4 -> F)) (hq : finrank F Q = 36)
    (f : J -> Fin 120 -> (Sym (Fin 8) 4 -> F))
    (hQ : forall i, Q <= Submodule.span F (Set.range (f i)))
    (hspan : Finset.univ.sup (fun i => Submodule.span F (Set.range (f i))) = Top.top) :
    4 <= Fintype.card J
      /\ Int.ceil (((330 : Real) - 36) / ((120 : Real) - 36)) = 4 := by
  -- A basis can be extracted from a spanning list by discarding dependent vectors, so the span
  -- of 120 vectors has dimension at most 120.
  have hr : forall i, finrank F (Submodule.span F (Set.range (f i))) <= 120 := by
    intro i
    simpa using finrank_range_le_card (R := F) (f i)
  -- Apply the counting bound with r = 120, then insert dim E = 330 and dim Q = 36.
  have h := (card_ge_of_span Q _ 120 hQ hr hspan).1
  rw [quartic_dim, hq] at h
  have h330 : (8 + 3).choose 4 = 330 := by decide
  rw [h330] at h
  -- omega: 330 <= 36 + m * 84 forces m >= 4, since 3 * 84 = 252 gives only 288 < 330.
  refine And.intro (by omega) ?_
  -- Second claim is arithmetic: (330 - 36)/(120 - 36) = 3.5, whose ceiling is 4.
  rw [Int.ceil_eq_iff]
  norm_num

/-- `q = d(d+1)/2 = 36` and `N = binomial(d+3, 4) = 330` at `d = 8`. For three subspaces of
dimension at most 120 sharing a 36-dimensional subspace the counting bound is
`36 + 3 * (120 - 36) = 288 < 330`; this declaration only checks the arithmetic. -/
theorem e8_numbers : 8 * (8 + 1) / 2 = 36 /\ (8 + 3).choose 4 = 330
    /\ 36 + 3 * (120 - 36) = 288 := by decide

end Connections.FisherOrientation
