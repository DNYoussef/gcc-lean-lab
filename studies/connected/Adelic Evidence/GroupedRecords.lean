import RecordIdentity

namespace InformationInRefinement
open Observer Observer.Translation Observer.ModularGap Observer.BulkRecord Finset
open scoped Classical
noncomputable section

variable {X A B : Type} (s : Finset X) (p : X -> Real) (S : X -> A) (T : X -> B)
    (hp : forall x, Membership.mem s x -> 0 < p x) (ht : s.sum p = 1)

/-- Group a sum on any subset by the labels realized on the full set. -/
private theorem group_sum (u : Finset X) (hu : forall x, Membership.mem u x ->
    Membership.mem s x) (f : X -> Real) :
    (univ.sum fun a : s.image S => (u.filter fun x => a.val = S x).sum f) = u.sum f := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  let a : s.image S := Subtype.mk (S x) (mem_image_of_mem S (hu x hx))
  rw [sum_eq_single a]
  . exact if_pos rfl
  . intro b _ h
    exact if_neg (fun e => h (Subtype.ext e))
  . exact fun h => (h (mem_univ _)).elim

def row (a : s.image S) := s.filter fun x => a.val = S x
def cell (a : s.image S) (b : s.image T) := (row s S a).filter fun x => b.val = T x

include hp in
private theorem row_pos (a : s.image S) : 0 < (row s S a).sum p := by
  apply sum_pos (fun x hx => hp x (mem_filter.mp hx).1)
  obtain h := mem_image.mp a.property
  cases h with
  | intro x h =>
    have hx := h.1
    have e := h.2
    exact Exists.intro x (mem_filter.mpr (And.intro hx e.symm))

def marginal (hp : forall x, Membership.mem s x -> 0 < p x) (ht : s.sum p = 1) :
    Law (s.image S) where
  mass a := (row s S a).sum p
  pos a := (row_pos s p S hp a).le
  total := (group_sum s S s (fun _ h => h) p).trans ht

def conditional (hp : forall x, Membership.mem s x -> 0 < p x) (a : s.image S) :
    Law (s.image T) where
  mass b := (cell s S T a b).sum p / (row s S a).sum p
  pos b := div_nonneg (sum_nonneg fun x hx =>
    (hp x (mem_filter.mp (mem_filter.mp hx).1).1).le) (row_pos s p S hp a).le
  total := by
    rw [<- sum_div]
    exact congrArg (fun z => z / (row s S a).sum p)
      (group_sum s T (row s S a) (fun _ h => (mem_filter.mp h).1) p) |>.trans
        (div_self (row_pos s p S hp a).ne')

theorem grouped_joint (a : s.image S) (b : s.image T) :
    (joint (marginal s p S hp ht) (conditional s p S T hp)).mass (a, b) =
      (cell s S T a b).sum p := by
  change (row s S a).sum p * ((cell s S T a b).sum p / (row s S a).sum p) = _
  have h := (row_pos s p S hp a).ne'
  field_simp

theorem grouped_area :
    area (marginal s p S hp ht) (conditional s p S T hp) = residue s p S T := by
  let f := fun x =>
    let c := s.filter fun y => S x = S y
    p x * Real.log (c.sum p / (c.filter fun y => T x = T y).sum p)
  change _ = s.sum f
  rw [<- group_sum s S s (fun _ h => h) f]
  unfold area entropy
  apply sum_congr rfl
  intro a _
  change _ = (row s S a).sum f
  rw [mul_sum, <- group_sum s T (row s S a) (fun _ h => (mem_filter.mp h).1) f]
  apply sum_congr rfl
  intro b _
  let r := (row s S a).sum p
  let j := (cell s S T a b).sum p
  change r * Bridge.Entropy.eta (j / r) = (cell s S T a b).sum f
  have hr : 0 < r := row_pos s p S hp a
  calc
    _ = j * Real.log (r / j) := by
      unfold Bridge.Entropy.eta
      rw [<- inv_div j r, Real.log_inv]
      field_simp
    _ = _ := by
      unfold j
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      have ha := (mem_filter.mp hx).1
      have hb := (mem_filter.mp hx).2
      dsimp only [f]
      rw [<- (mem_filter.mp ha).2, <- hb]
      rfl

open Synergetics.FCC Synergetics.FCC.Refinement

theorem crystal_area_threshold {m : Nat} (hm : 0 < m) (t : Nat) :
    let pos : forall x, Membership.mem (sites m) x -> 0 < uniform m x :=
      fun _ _ => div_pos one_pos (card_pos_real m)
    let H := area (marginal (sites m) (uniform m) (paint m t) pos (uniform_total m))
      (conditional (sites m) (uniform m) (paint m t) key pos)
    And (0 < H <-> t < depth m) (H = 0 <-> depth m <= t) := by
  dsimp only
  rw [grouped_area]
  exact uniform_threshold hm t

end
end InformationInRefinement

#print axioms InformationInRefinement.grouped_joint
#print axioms InformationInRefinement.grouped_area
#print axioms InformationInRefinement.crystal_area_threshold
