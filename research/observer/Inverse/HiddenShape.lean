import Inverse.Price
import Inverse.Intrinsic

/-! Every ordered triple of distinct sites has the same minimum one-bit broadcast bill
in these two metrics, yet the three intrinsic tests all change. -/
set_option autoImplicit false
noncomputable section
namespace Observer.HiddenShape
open Observer.Intrinsic Observer.Optimum

def table (v : Real) := Optimum.hidden (0 : Fin 5) 1 v

theorem same_minimum (x y z : Fin 5) (xy : Ne x y) (yz : Ne y z) (zx : Ne z x) :
    minimumTwo (table 1) x y z /\ minimumTwo (table 2) x y z :=
  And.intro
    ((hidden_minimum (0 : Fin 5) 1 le_rfl (by norm_num)).2.2.2.2 x y z xy yz zx)
    ((hidden_minimum (0 : Fin 5) 1 (by norm_num) le_rfl).2.2.2.2 x y z xy yz zx)

theorem edge : Rips (table 1) 1 {0,1} /\ Not (Rips (table 2) 1 {0,1}) := by
  norm_num [Rips,table,Optimum.hidden,Finset.mem_insert,or_imp,forall_and]

theorem four : FourPoint (table 1) 0 /\ Not (FourPoint (table 2) 0) := by
  constructor
  . intro a b c d
    by_cases h : a = b
    . subst b
      simp [table,Optimum.hidden,add_comm]
    by_cases j : c = d
    . subst d
      simp [table,Optimum.hidden]
    apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    simp [table,Optimum.hidden,h,j]
    split_ifs <;> norm_num
  . intro p
    have bad := p 0 2 1 3
    norm_num [table,Optimum.hidden,Fin.ext_iff] at bad

def hasCover (v : Real) (n : Nat) : Prop :=
  exists A, Covers (table v) 0 1 (1/2) A /\ A.card <= n

/-- Each half-radius ball is a singleton. Thus a cover must include
each point of the closed unit ball as a center. -/
private theorem count {v : Real} (lo : 1 <= v) (hi : v <= 2) (B : Finset (Fin 5))
    (ball : forall y, table v 0 y <= 1 <-> Membership.mem B y) (n : Nat) :
    hasCover v n <-> B.card <= n := by
  have facts := hidden_minimum (0 : Fin 5) 1 lo hi
  constructor
  . intro cov
    apply cov.elim
    intro A hA
    apply le_trans _ hA.2
    apply Finset.card_le_card
    intro y hy
    apply (hA.1 y ((ball y).mpr hy)).elim
    intro z hz
    have eq : z = y := by
      by_contra ne
      have low : 1 <= table v z y := facts.2.1 z y ne
      linarith only [low,hz.2]
    rw [<- eq]
    exact hz.1
  . intro enough
    refine Exists.intro B (And.intro ?_ enough)
    intro y hy
    refine Exists.intro y (And.intro ((ball y).mp hy) ?_)
    simp [table,Optimum.hidden]

theorem cover_sizes (n : Nat) :
    (hasCover 1 n <-> 5 <= n) /\ (hasCover 2 n <-> 4 <= n) := by
  have low := count (v := 1) le_rfl (by norm_num) Finset.univ (by
    intro y
    simp [table,Optimum.hidden]
    split <;> norm_num) n
  have high := count (v := 2) (by norm_num) le_rfl (Finset.univ.erase 1) (by
    intro y
    fin_cases y <;> norm_num [table,Optimum.hidden]) n
  simp [Finset.card_erase_of_mem] at low high
  exact And.intro low high

theorem doubling : Not (DoublesAt (table 1) 0 1 2) /\ DoublesAt (table 2) 0 1 2 := by
  change Not (hasCover 1 (2^2)) /\ hasCover 2 (2^2)
  rw [(cover_sizes _).1,(cover_sizes _).2]
  decide

end Observer.HiddenShape
