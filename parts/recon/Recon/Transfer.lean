import Recon.Repair
import Bridge.Carrier
/-!
What this file proves, in plain words. This file turns the closed-count identity of `Recon.Repair`
into statements about measured quantities, for a simple family `S` in which every row has the same
size `r > 0`. (1) `contrast` is a difference of two interactions of `Bridge.Probes`, one on the
closed rows and one on the rows themselves. For distinct indices and `q > 1` it equals `2 * log q`
on edges and `0` on non-edges (`contrast_formula`), so an estimate with absolute error strictly
below `log q` is above `log q` exactly on edges (`robust`). (2) For the entropy `profile` of
`Bridge.Equivalence`: equal profiles of two `r`-regular families give equal counts of rows through
each pair (`profile_counts`), and the profile of `S` together with the profile of `close S`
determines `S` (`entropy_pair`). (3) There are two lists of positive integers `z`, `w`, depending
only on the index type and on `r`, such that the
two integers `output S z` and `output (close S) w` determine `S` among simple `r`-regular families
(`two_integers`).

Idea of the argument. For `r`-regular rows and the strengths used in `contrast`, `programmed` of
`Bridge.Probes` gives the interaction `shared S i j * log q`. Closing makes the rows of size `r + 1`
(`close_regular`), and for distinct indices `jump` says the count grows by 2 exactly on edges, so
the difference of the two interactions is `2 log q` on edges. For `two_integers`, a prime `p (i, j)`
larger than `r + 2` is given to each pair (`Bridge.Carrier.assign`), and the packing theorem `pack`
of `Bridge.Arithmetic` chooses `z` (for rows of size `r`) and `w` (rows of size `r + 1`) so that the
exponent of `p (i, j)` in the integer is the count of rows through the pair. Equal integers give
equal exponents, hence equal counts and equal pulses (`Recon.Repair`), hence equal families.

Route compared with the literature. We did not find these statements in the sources consulted, and
we read no published proof to compare with; no outside source is cited for this file.
-/
noncomputable section
namespace Recon
open Finset Bridge.Probes Bridge.Equivalence Bridge.Arithmetic
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S U : I → Finset I} {r : ℕ}

/-- The interaction of the closed rows (strengths `(r+1) q` and `(r+1)(q^2-1)`) minus the
interaction of the rows themselves (strengths `r q` and `r (q^2-1)`), for the pair `(i, j)`. -/
def contrast (S : I → Finset I) (r : ℕ) (q : ℝ) (i j : I) :=
  interaction (close S) i j (((r:ℝ)+1)*q) (((r:ℝ)+1)*(q^2-1)) -
  interaction S i j (r*q) (r*(q^2-1))

/-- If every row of a simple family has size `r`, every closed row has size `r + 1`, because
the index is not in its own row. -/
theorem close_regular (s : simple S) (a : ∀ i, (S i).card = r) (i : I) :
    (close S i).card = r+1 := by rw [close,card_insert_of_notMem (s.1 i),a]

/-- For a simple `r`-regular family with `r > 0`, `q > 1` and `i != j`, the contrast is
`2 * log q` if `j` is in the row of `i` and `0` otherwise. The programmed probe gives
`shared (close S) i j * log q - shared S i j * log q` and `jump` makes the difference of counts
2 on edges and 0 otherwise. -/
theorem contrast_formula (s : simple S) (a : ∀ i, (S i).card = r) (hr : 0 < r)
    {q : ℝ} (hq : 1 < q) (i j : I) (ne : i ≠ j) :
    contrast S r q i j = if j ∈ S i then 2 * Real.log q else 0 := by
  -- the programmed probe on the closed rows, which have size `r + 1` (`close_regular`)
  have h := programmed (close S) (Nat.succ_pos r) (close_regular s a) i j hq
  rw [Nat.cast_succ] at h
  -- subtract the two readings and apply `jump`; in each case the identity
  -- `(c + 2) * log q - c * log q = 2 * log q` (or `c * log q - c * log q = 0`) is checked by `ring`
  rw [contrast,h,programmed S hr a i j hq,jump s i j ne]
  split_ifs <;> push_cast <;> ring

/-- For a simple `r`-regular family with `r > 0`, `q > 1` and distinct `i`, `j`, an estimate `y` with
absolute error strictly below `log q` satisfies `log q < y` exactly when `j` is in the row of `i`.
On an edge the contrast is `2 log q`, so `y > log q`; off an edge it is 0, so `y < log q`. -/
theorem robust (s : simple S) (a : ∀ i, (S i).card = r) (hr : 0 < r)
    {q : ℝ} (hq : 1 < q) (i j : I) (ne : i ≠ j) {y : ℝ}
    (err : |y - contrast S r q i j| < Real.log q) : Real.log q < y ↔ j ∈ S i := by
  rw [contrast_formula s a hr hq i j ne,abs_lt] at err
  -- the two cases of `contrast_formula`; `linarith` bounds `y` from the absolute-value hypothesis
  split_ifs at err with e
  · exact iff_of_true (by linarith) e
  exact iff_of_false (by linarith) e

/-- Two `r`-regular families (`r > 0`) with the same entropy profile have the same number of rows
through every pair. The profile determines the field, the sum over rows of the soft maximum of the
prices (`field_of_profile`, which needs nonempty rows), hence the probe readings at every stimulus
and the interaction at strengths `1, 1`. By `interaction_eq` that interaction is `shared * gap r 1 1`
for both families, with the same positive factor `gap r 1 1`, which can be cancelled. -/
theorem profile_counts (a : ∀ i, (S i).card = r) (b : ∀ i, (U i).card = r) (hr : 0 < r)
    (e : profile S = profile U) (i j : I) : shared S i j = shared U i j := by
  -- the rows are nonempty because their common size `r` is positive
  have p : ∀ i, (S i).Nonempty := fun i => card_pos.mp (by rw [a]; exact hr)
  have t : ∀ i, (U i).Nonempty := fun i => card_pos.mp (by rw [b]; exact hr)
  -- equal profiles give equal probe readings at every stimulus (`field_of_profile`)
  have z (x y : ℝ) : Bridge.Probes.read S i j x y = Bridge.Probes.read U i j x y :=
    field_of_profile _ _ p t e (stimulus i j x y)
  -- so the two interactions at strengths `1, 1` agree
  have eq : interaction S i j 1 1 = interaction U i j 1 1 := by simp only [interaction,z]
  -- rewrite both as `shared * gap r 1 1`, cancel the positive gap (`gap_pos`) and the cast to `R`
  rw [interaction_eq S a i j zero_le_one zero_le_one,interaction_eq U b i j zero_le_one zero_le_one] at eq
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀
    (gap_pos (Nat.cast_pos.mpr hr) one_pos one_pos).ne' eq)

/-- For simple families whose rows all have the same positive size `r`, agreement of both the plain
profile and the closed profile is equivalent to equality of the families. Equal plain profiles give
equal plain counts, and equal closed profiles give equal closed counts (`profile_counts`; the closed
rows all have size `r + 1`). Thus the pulses agree and `all_graphs` gives equality. Equal families
give equal profiles by substitution. -/
theorem entropy_pair (s : simple S) (u : simple U)
    (a : ∀ i, (S i).card = r) (b : ∀ i, (U i).card = r) (hr : 0 < r) :
    (profile S = profile U ∧ profile (close S) = profile (close U)) ↔ S = U := by
  refine ⟨fun e => (all_graphs s u).mp ?_,by rintro rfl; simp⟩
  -- the pulses of `S` and `U` agree because the plain and the closed counts agree
  intro i j _
  rw [pulse,pulse,profile_counts a b hr e.1,
    profile_counts (close_regular s a) (close_regular u b) (Nat.succ_pos r) e.2]

/-- Two lists of inputs depend only on labels and degree.
Both exact scalar outputs together identify every labelled graph of that degree: for `r > 0` there
are positive integer lists `z`, `w` (chosen before the family is known) such that, for simple
`r`-regular families `S`, `U`, the integers `output S z` and `output (close S) w` agree with those of
`U` iff `S = U`. Each pair `(i, j)` gets its own prime above `r + 2`; `output` multiplies the row sums of the
inputs, and by `pack` the exponent of that prime in the integer is the number of rows through the
pair (exponents add in a product). -/
theorem two_integers (hr : 0 < r) :
    ∃ z w : I → ℕ, (∀ i, 0 < z i ∧ 0 < w i) ∧
    ∀ S U : I → Finset I, simple S → simple U →
    (∀ i, (S i).card = r) → (∀ i, (U i).card = r) →
    ((output S z = output U z ∧ output (close S) w = output (close U) w) ↔ S = U) := by
  -- one distinct prime `p > r + 2` for each pair `(i, j)`; this gives `p > 2` (odd), `p > r` and
  -- `p > r + 1`, as the two uses of `pack` need
  obtain ⟨p,inj,pr⟩ := Bridge.Carrier.assign (I × I) (r+2)
  have pp := fun i => (pr i).1
  have odd : ∀ i, 2 < p i := fun i => by have h := (pr i).2; omega
  -- `pack` for rows of size `r` gives `z`, and for rows of size `r + 1` gives `w`
  obtain ⟨z,zp,za⟩ := pack (J := I) hr Prod.fst Prod.snd p pp odd
    (fun i => by have h := (pr i).2; omega) inj
  obtain ⟨w,wp,wa⟩ := pack (J := I) (Nat.succ_pos r) Prod.fst Prod.snd p pp odd
    (fun i => by have h := (pr i).2; omega) inj
  refine ⟨z,w,fun i => ⟨(zp i).1,(wp i).1⟩,?_⟩
  intro S U s u a b
  -- if the two integers agree, the exponents of the pair prime agree, which are the plain count (from
  -- `z`) and the closed count (from `w`); equal pulses then give equal families by `all_graphs`
  refine ⟨fun e => (all_graphs s u).mp ?_,by rintro rfl; simp⟩
  intro i j _
  -- the exponent of the pair prime in `output S z` is the count of `S`, so the counts agree
  have l : shared S i j = shared U i j :=
    (za S a (i,j)).symm.trans (e.1.symm ▸ za U b (i,j) : padicValNat (p (i,j)) (output S z) = _)
  have k : shared (close S) i j = shared (close U) i j :=
    (wa _ (close_regular s a) (i,j)).symm.trans ((congrArg (padicValNat (p (i,j))) e.2).trans
      (wa _ (close_regular u b) (i,j)))
  rw [pulse,pulse,l,k]

end Recon
