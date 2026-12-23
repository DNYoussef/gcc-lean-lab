import ShapeGap

/-! An order test for the square versus neighboring rectangle tie.
Use zero-based tick coordinates. Count each event as both above and
below itself. No coordinates appear in the distinguishing statistic. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Intervals
open Finset

def box (a b : Nat) : Finset Grid := SProd.sprod (range a) (range b)

def hasWitness {E : Type} [PartialOrder E] [DecidableLE E] (s : Finset E) (k : Nat) : Prop :=
  Exists fun p => Membership.mem s p /\
    (s.filter (fun x => p <= x)).card = 2 /\
    (s.filter (fun x => x <= p)).card + k + 2 = k*k

private theorem sizes {a b : Nat} {p : Grid} (hp : Membership.mem (box a b) p) :
    ((box a b).filter (fun x => p <= x)).card = (a-p.1)*(b-p.2) /\
    ((box a b).filter (fun x => x <= p)).card = (p.1+1)*(p.2+1) := by
  simp only [box, mem_product, mem_range] at hp
  have above : (box a b).filter (fun x => p <= x) =
      SProd.sprod (Ico p.1 a) (Ico p.2 b) := by
    ext x
    simp only [box, mem_filter, mem_product, mem_range, Prod.le_def, mem_Ico]
    tauto
  have below : (box a b).filter (fun x => x <= p) =
      SProd.sprod (range (p.1+1)) (range (p.2+1)) := by
    ext x
    simp only [box, mem_filter, mem_product, mem_range, Prod.le_def]
    omega
  rw [above, below, card_product, card_product, Nat.card_Ico, Nat.card_Ico,
    card_range, card_range]
  exact And.intro rfl rfl

private theorem gap {s w : Finset Grid} (sub : Subset s w)
    (budget : w.card <= s.card + 1) (f : Grid -> Prop) [DecidablePred f] :
    (s.filter f).card <= (w.filter f).card /\
    (w.filter f).card <= (s.filter f).card + 1 := by
  have h := filter_subset_filter f sub
  have small : Subset (w.filter f \ s.filter f) (w \ s) := by
    intro x hx
    simp only [mem_sdiff, mem_filter] at *
    tauto
  have e := card_le_card small
  rw [card_sdiff_of_subset h, card_sdiff_of_subset sub] at e
  exact And.intro (card_le_card h) (by omega)

private theorem multiple {k u d : Nat} (big : 3 <= k)
    (val : d + k + 2 = k*k) (lo : d <= k*u) (hi : k*u <= d+1) : False := by
  have step : u + 1 < k := by
    by_contra h
    have e := Nat.mul_le_mul_left k (show k <= u+1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at e
    omega
  have e := Nat.mul_le_mul_left k (show u+2 <= k by omega)
  rw [Nat.mul_add, Nat.mul_two] at e
  omega

theorem square_excludes {k : Nat} (big : 3 <= k) {s : Finset Grid}
    (sub : Subset s (box k k)) (budget : (box k k).card <= s.card+1) :
    Not (hasWitness s k) := by
  intro yes
  cases yes
  rename_i p hp
  have mem := sub hp.1
  have sz := sizes mem
  have above := gap sub budget (fun x => p <= x)
  have below := gap sub budget (fun x => x <= p)
  rw [sz.1,hp.2.1] at above
  rw [sz.2] at below
  simp only [box,mem_product,mem_range] at mem
  have edge : p.1+1 = k \/ p.2+1 = k := by
    by_contra h
    have e := Nat.mul_le_mul (show 2 <= k-p.1 by omega) (show 2 <= k-p.2 by omega)
    omega
  rcases edge with l | r
  . rw [l] at below
    exact multiple big hp.2.2 below.1 below.2
  . rw [r, Nat.mul_comm] at below
    exact multiple big hp.2.2 below.1 below.2

theorem rectangle_witness {k a b : Nat} (big : 3 <= k)
    (dims : (a+1 = k /\ b = k+1) \/ (b+1 = k /\ a = k+1)) :
    hasWitness (box a b) k := by
  rcases dims with l | r
  . let p : Grid := (a-2,b-1)
    have hp : Membership.mem (box a b) p := by simp [box,p]; omega
    refine Exists.intro p (And.intro hp ?_)
    rw [(sizes hp).1,(sizes hp).2]
    rw [show a-p.1 = 2 by dsimp [p]; omega, show b-p.2 = 1 by dsimp [p]; omega,
      show p.1+1 = k-2 by dsimp [p]; omega, show p.2+1 = k+1 by dsimp [p]; omega]
    constructor
    . decide
    . have h : k-2+2 = k := by omega
      nlinarith
  . let p : Grid := (a-1,b-2)
    have hp : Membership.mem (box a b) p := by simp [box,p]; omega
    refine Exists.intro p (And.intro hp ?_)
    rw [(sizes hp).1,(sizes hp).2]
    rw [show a-p.1 = 1 by dsimp [p]; omega, show b-p.2 = 2 by dsimp [p]; omega,
      show p.1+1 = k+1 by dsimp [p]; omega, show p.2+1 = k-2 by dsimp [p]; omega]
    constructor
    . decide
    . have h : k-2+2 = k := by omega
      nlinarith

/- Normally the height and count suffice. Only when both products
are possible do we inspect a survivor's upper and lower counts. -/
open scoped Classical in
def decodedCount {E : Type} [PartialOrder E] [DecidableLE E] (s : Finset E) : Nat :=
  if shape (height s) s.card then
    if shape (height s) (s.card+1) then
      if hasWitness s ((height s+1)/2) then s.card else s.card+1
    else s.card
  else s.card+1

private theorem large {k m : Nat} (many : 4 <= m) (sq : k*k = m + 1) :
    3 <= k := by
  by_contra small
  have e := Nat.mul_le_mul (show k <= 2 by omega) (show k <= 2 by omega)
  omega

theorem decode_count {s : Finset Grid} {a b : Nat}
    (sub : Subset s (box a b)) (budget : a*b <= s.card+1) (many : 4 <= s.card)
    (fullHeight : a+b = height s+1) : decodedCount s = a*b := by
  have size : (box a b).card = a*b := by simp [box]
  have low := card_le_card sub
  rw [size] at low
  unfold decodedCount
  by_cases all : a*b = s.card
  . have complete : s = box a b := eq_of_subset_of_card_le sub (by omega)
    rw [if_pos (show shape (height s) s.card from
      Exists.intro a (Exists.intro b (And.intro fullHeight all)))]
    split
    . rename_i larger
      cases larger
      rename_i x hx
      cases hx
      rename_i y hxy
      have gap := shape_gap (fullHeight.trans hxy.1.symm)
        (show x*y = a*b+1 by omega)
      have eq : (height s+1)/2 = x := by omega
      have big := large many (show x*x = s.card+1 by rw [<- hxy.2, gap.1])
      have w := rectangle_witness big gap.2
      rw [eq, if_pos (show hasWitness s x by rw [complete]; exact w)]
      exact all.symm
    exact all.symm
  have next : a*b = s.card+1 := by omega
  split
  . rename_i smaller
    rw [if_pos (show shape (height s) (s.card+1) from
      Exists.intro a (Exists.intro b (And.intro fullHeight next)))]
    cases smaller
    rename_i x hx
    cases hx
    rename_i y hxy
    have sq := (shape_gap (hxy.1.trans fullHeight.symm)
      (show a*b = x*y+1 by omega)).1
    subst b
    have k : (height s+1)/2 = a := by omega
    have bad := square_excludes (large many next) sub (by omega)
    rw [k, if_neg bad]
    exact next.symm
  exact next.symm

/-- From four survivors onward, full-height one-loss observations determine
the unsigned squared interval. Tick coordinates start at zero per axis.
For three survivors see ambiguous_count. -/
theorem decode_interval (s : Finset Grid) (a b : Nat)
    (inside : Subset s (uIcc (0,0) (a,b))) (many : 4 <= s.card)
    (budget : (uIcc (0,0) (a,b) : Finset Grid).card <= s.card+1)
    (survives : height s = height (uIcc (0,0) (a,b))) :
    (decodedCount s : Real) - height s = abs (square (chart (0,0)) (chart (a,b))) := by
  have boxEq : (uIcc (0,0) (a,b) : Finset Grid) = box (a+1) (b+1) := by
    ext p
    simp [box, Prod.le_def]
  have size : (uIcc (0,0) (a,b) : Finset Grid).card = (a+1)*(b+1) := by
    rw [boxEq]
    simp [box]
  have h := grid_height (0,0) (a,b)
  rw [<- survives] at h
  have len (i : Nat) : (uIcc 0 i).card = i+1 := by simp [Nat.card_Icc]
  change height s + 1 = (uIcc 0 a).card + (uIcc 0 b).card at h
  rw [len, len] at h
  rw [boxEq] at inside
  rw [size] at budget
  have total := decode_count inside budget many (by omega)
  rw [total, <- size, survives, count_minus_height]

/-- Relabeling by an order embedding does not change the answer. -/
theorem decode_relabel {E : Type} [PartialOrder E] [DecidableLE E]
    (s : Finset E) (f : E -> Grid) (hf : forall x y, f x <= f y <-> x <= y) :
    decodedCount (s.image f) = decodedCount s := by
  have inj : Function.Injective f := fun x y h =>
    le_antisymm ((hf x y).mp h.le) ((hf y x).mp h.ge)
  have same (k : Nat) : hasWitness (s.image f) k <-> hasWitness s k := by
    have up (p : E) :
        ((s.image f).filter (fun x => f p <= x)).card =
        (s.filter (fun x => p <= x)).card := by
      rw [filter_image,card_image_of_injective _ inj]
      simp only [hf]
    have down (p : E) :
        ((s.image f).filter (fun x => x <= f p)).card =
        (s.filter (fun x => x <= p)).card := by
      rw [filter_image,card_image_of_injective _ inj]
      simp only [hf]
    constructor
    . intro h
      cases h
      rename_i q hq
      cases mem_image.mp hq.1
      rename_i p hp
      rw [<- hp.2, up, down] at hq
      exact Exists.intro p (And.intro hp.1 hq.2)
    intro h
    cases h
    rename_i p hp
    refine Exists.intro (f p) (And.intro (mem_image_of_mem f hp.1) ?_)
    rw [up,down]
    exact hp.2
  unfold decodedCount
  split_ifs <;> first | rfl | (simp only [card_image_of_injective _ inj,
    height_relabel s f hf, same] at * <;> contradiction)

end Observer.Intervals
