import TieBreak

/-! One arbitrary erasure. If an extremum is missing, height and count
both drop by one. In a genuine rectangle the loss is visible in the order. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Intervals
open Finset
variable {E : Type} [PartialOrder E]

def bothEnds (s : Finset E) : Prop :=
  exists l u, Membership.mem s l /\ Membership.mem s u /\
    forall x, Membership.mem s x -> l <= x /\ x <= u

open scoped Classical in
def lossMagnitude [DecidableLE E] (s : Finset E) : Real :=
  if ordered s then 0 else if bothEnds s then
    (decodedCount s : Real) - height s else (s.card : Real) - height s

theorem height_insert_comparable [DecidableEq E] (s : Finset E) (z : E)
    (out : Not (Membership.mem s z))
    (comp : forall x, Membership.mem s x -> z <= x \/ x <= z) :
    height (insert z s) = height s + 1 := by
  apply le_antisymm
  . apply height_le
    intro t sub h
    have below : Subset (t.erase z) s := by
      intro x hx
      exact (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have chain : ordered (t.erase z) := fun x hx y hy =>
      h x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
    have u := le_height below chain
    have v := pred_card_le_card_erase (s := t) (a := z)
    omega
  . suffices step : height s <= height (insert z s) - 1 by
      have pos : 1 <= height (insert z s) := by
        have e : ordered ({z} : Finset E) := by simp [ordered]
        simpa using le_height (s := insert z s) (t := {z}) (by simp) e
      omega
    apply height_le
    intro t sub h
    have chain : ordered (insert z t) := by
      intro x hx y hy
      rcases mem_insert.mp hx with e | e <;> rcases mem_insert.mp hy with g | g
      . exact Or.inl (e.trans g.symm).le
      . rw [e]
        exact comp y (sub g)
      . rw [g]
        exact (comp x (sub e)).symm
      . exact h x e y g
    have bound := le_height (insert_subset_insert z sub) chain
    rw [card_insert_of_notMem (fun hz => out (sub hz))] at bound
    omega

private theorem missing_end {s : Finset Grid} {a b : Nat} {z : Grid}
    (inside : Subset s (uIcc (0,0) (a,b)))
    (budget : (uIcc (0,0) (a,b) : Finset Grid).card <= s.card+1)
    (ax : 0 < a) (by' : 0 < b) (endpt : z = (0,0) \/ z = (a,b))
    (out : Not (Membership.mem s z)) :
    Not (bothEnds s) /\
    (s.card : Real) - height s = abs (square (chart (0,0)) (chart (a,b))) := by
  have mem : Membership.mem (uIcc (0,0) (a,b) : Finset Grid) z := by
    rcases endpt with e | e <;> rw [e] <;> simp
  have full : insert z s = uIcc (0,0) (a,b) := by
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr (And.intro mem inside))
    rw [card_insert_of_notMem out]
    exact budget
  have kept (x : Grid) (h : x.1 <= a /\ x.2 <= b) (ne : Ne x z) : Membership.mem s x := by
    have hx : Membership.mem (insert z s) x := by
      rw [full]
      simpa [Prod.le_def] using h
    exact (mem_insert.mp hx).resolve_left ne
  constructor
  . intro ends
    cases ends
    rename_i l hl
    cases hl
    rename_i u hu
    rcases endpt with e | e
    . have x := (hu.2.2 (1,0) (kept _ (by simp; omega) (by rw [e]; decide))).1
      have y := (hu.2.2 (0,1) (kept _ (by simp; omega) (by rw [e]; decide))).1
      have eq : l = z := by
        rw [e]
        simp only [Prod.le_def] at x y
        apply Prod.ext <;> omega
      exact out (by rw [<- eq]; exact hu.1)
    . have x := (hu.2.2 (a-1,b) (kept _ (by simp) (by rw [e]; simp; omega))).2
      have y := (hu.2.2 (a,b-1) (kept _ (by simp) (by rw [e]; simp; omega))).2
      have m := inside hu.2.1
      have eq : u = z := by
        rw [e]
        simp [Prod.le_def] at x y m
        apply Prod.ext <;> omega
      exact out (by rw [<- eq]; exact hu.2.1)
  . have comp (x : Grid) (hx : Membership.mem s x) : z <= x \/ x <= z := by
      have h := inside hx
      rcases endpt with e | e
      . left
        simp [e,Prod.le_def]
      . right
        simpa [e,Prod.le_def] using h
    rw [<- count_minus_height,<- full,card_insert_of_notMem out,
      height_insert_comparable s z out comp]
    push_cast
    ring

theorem loss_recover (s : Finset Grid) (a b : Nat)
    (inside : Subset s (uIcc (0,0) (a,b)))
    (many : 4 <= s.card)
    (budget : (uIcc (0,0) (a,b) : Finset Grid).card <= s.card+1) :
    lossMagnitude s = abs (square (chart (0,0)) (chart (a,b))) := by
  unfold lossMagnitude
  split
  . rename_i chain
    have h := le_height inside chain
    have len (i : Nat) : (uIcc 0 i).card = i+1 := by simp [Nat.card_Icc]
    have rank := grid_height (0,0) (a,b)
    change height (uIcc (0,0) (a,b)) + 1 = (uIcc 0 a).card + (uIcc 0 b).card at rank
    rw [len,len] at rank
    rw [card_uIcc_prod] at budget
    change (uIcc 0 a).card * (uIcc 0 b).card <= s.card + 1 at budget
    rw [len,len] at budget
    have zero : a = 0 \/ b = 0 := by
      by_contra bad
      have ha : 1 <= a := by omega
      have hb : 1 <= b := by omega
      have u := Nat.mul_le_mul_left a hb
      have v := Nat.mul_le_mul_right b ha
      nlinarith
    rcases zero with e | e <;> simp [e,square,chart]
    rw [neg_div,neg_sq,sub_self,abs_zero]
  . rename_i pair
    have axes : 0 < a /\ 0 < b := by
      by_contra h
      apply pair
      intro x hx y hy
      have px := inside hx
      have py := inside hy
      simp [Prod.le_def] at px py
      simp only [Prod.le_def]
      omega
    by_cases lo : Membership.mem s (0,0)
    . by_cases hi : Membership.mem s (a,b)
      . have both : bothEnds s := by
          refine Exists.intro (0,0) (Exists.intro (a,b) (And.intro lo (And.intro hi ?_)))
          intro x hx
          simpa [Prod.le_def] using inside hx
        rw [if_pos both]
        apply decode_interval s a b inside many budget
        have h := marked_height s (0,0) (a,b) id (fun _ _ => Iff.rfl)
          (by simpa using inside) budget pair lo hi (Or.inl (by simp [Prod.le_def]))
        simpa using h
      . have miss := missing_end inside budget axes.1 axes.2 (Or.inr rfl) hi
        rw [if_neg miss.1,miss.2]
    . have miss := missing_end inside budget axes.1 axes.2 (Or.inl rfl) lo
      rw [if_neg miss.1,miss.2]

end Observer.Intervals
#print axioms Observer.Intervals.height_insert_comparable
#print axioms Observer.Intervals.loss_recover
