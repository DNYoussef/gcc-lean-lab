import Synergetics.Goldberg

/- A Fuller Explanation, chapter 16, under a proposed budget convention.
   Closed triangular surfaces with Euler characteristic two are compared
   by vertex count. We use the lab's Goldberg index, including skew grids.
   This is an arithmetic obstruction, independent of how a net is projected. -/

set_option autoImplicit false
namespace Fuller.Budgets
open Synergetics.Boundary Synergetics.Goldberg

def Grid (t : Nat) := exists h k, t = index h k

-- The base has 2*c faces, where c is 2, 4 or 10.
theorem vertexCount {V : Type} [DecidableEq V] (s : Finset (Finset V))
    (closed : closedTriangles s)
    (eu : (vertices s).card + s.card = (edges s).card + 2)
    (c t : Nat) (size : s.card = 2 * c * t) :
    (vertices s).card = c * t + 2 := by
  have h := double_count s closed
  rw [Nat.mul_assoc] at size
  omega

-- A common residue test for the two primes needed here. Divide both
-- lattice coordinates. What remains is still a triangular index.
theorem strip {t p : Nat} (g : Grid t) (hp : p = 2 \/ p = 5) (hz : t % p = 0) :
    Grid (t / (p*p)) /\ t = p * p * (t / (p*p)) := by
  apply Exists.elim g
  intro h ex
  apply Exists.elim ex
  intro k eq
  subst t
  have test : h % p = 0 /\ k % p = 0 := by
    have table : forall a b : Fin p, index a.val b.val % p = 0 ->
        a.val = 0 /\ b.val = 0 := by
      rcases hp with rfl | rfl <;> decide
    have hp0 : 0 < p := by omega
    apply table (Fin.mk (h % p) (Nat.mod_lt h hp0)) (Fin.mk (k % p) (Nat.mod_lt k hp0))
    change index (h % p) (k % p) % p = 0
    unfold index at hz
    unfold index
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hz
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    exact hz
  have ha : p * (h/p) = h := by simpa [test.1] using Nat.mod_add_div h p
  have hb : p * (k/p) = k := by simpa [test.2] using Nat.mod_add_div k p
  have E : index h k = p*p*index (h/p) (k/p) := by
    calc
      index h k = index (p*(h/p)) (p*(k/p)) := by rw [ha, hb]
      _ = _ := by unfold index; ring
  have reduce : index h k / (p*p) = index (h/p) (k/p) := by
    rw [E]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))
  rw [reduce]
  exact And.intro (Exists.intro _ (Exists.intro _ rfl)) E

-- Each forbidden ratio would recur with a smaller first index.
theorem descent (a : Nat) (ga : Grid a) (ha : 0 < a)
    (b : Nat) (gb : Grid b) (bad : a = 2*b \/ a = 5*b \/ 2*a = 5*b) : False := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases q : a = 5*b
    . have u := strip (p:=5) ga (Or.inr rfl) (by omega)
      have v := strip (p:=5) gb (Or.inr rfl) (by omega)
      exact ih _ (by change a / 25 < a; omega) u.1 (by omega) _ v.1 (by omega)
    have both : a % 2 = 0 /\ b % 2 = 0 := by
      by_cases r : a = 2*b
      . have u := strip (p:=2) ga (Or.inl rfl) (by omega)
        omega
      have v := strip (p:=2) gb (Or.inl rfl) (by omega)
      omega
    have u := strip (p:=2) ga (Or.inl rfl) both.1
    have v := strip (p:=2) gb (Or.inl rfl) both.2
    exact ih _ (by change a / 4 < a; omega) u.1 (by omega) _ v.1 (by omega)

-- Choose all three resolutions independently.
theorem disjointCounts {a b c : Nat} (ga : Grid a) (gb : Grid b) (gc : Grid c)
    (ha : 0 < a) (hb : 0 < b) :
    Ne (2*a+2) (4*b+2) /\ Ne (2*a+2) (10*c+2) /\ Ne (4*b+2) (10*c+2) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro h
    exact descent a ga ha b gb (by omega)
  . intro h
    exact descent a ga ha c gc (by omega)
  . intro h
    exact descent b gb hb c gc (by omega)

theorem capFourteen :
    10 * index 1 0 + 2 = 12 /\ 4 * index 1 1 + 2 = 14 /\
    forall t : Nat, 0 < t -> 10*t+2 <= 14 -> t = 1 := by
  refine And.intro rfl (And.intro rfl ?_)
  omega

end Fuller.Budgets
