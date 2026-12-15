import Synergetics.WalkOrbits

/-!
# The unlabeled contact graph

An automorphism has a two-sided inverse on the sites and preserves
every neighbor list up to permutation. It need not preserve coordinates.
For any separating round, equality of the single count is equivalent
to membership in the same orbit of the full automorphism group.
-/
set_option autoImplicit false
namespace Synergetics.FCC

def neighbors (m : Nat) (p : Point) : List Point :=
  (moves.map (shift p)).filter fun q => decide (Inside m q)

def IsAction (m : Nat) (f g : Point → Point) : Prop :=
  ∀ p, Inside m p → Inside m (f p) ∧ g (f p) = p ∧
    ((neighbors m p).map f).Perm (neighbors m (f p))

/-- Only the restrictions of the two mutually inverse maps to Inside m matter. -/
def SameOrbit (m : Nat) (p q : Point) : Prop :=
  ∃ f g, IsAction m f g ∧ IsAction m g f ∧ f p = q ∧ g q = p

variable {m : Nat} {p q r : Point}

theorem neighbor_step (hp : Inside m p) (t : Nat) :
    walks m (t+1) p = ((neighbors m p).map (walks m t)).sum := by
  have remove (l : List Point) :
      ((l.filter fun x => decide (Inside m x)).map (walks m t)).sum =
      (l.map (walks m t)).sum := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : Inside m x
      · simp only [List.filter_cons, decide_eq_true_eq, if_pos hx, List.map_cons, List.sum_cons, ih]
      · have hz : walks m t x = 0 := by cases t <;> rw [walks, if_neg hx]
        simp only [List.filter_cons, decide_eq_true_eq, if_neg hx, List.map_cons, List.sum_cons,
          ih, hz, Nat.zero_add]
  unfold neighbors
  rewrite [remove, walks, if_pos hp, List.map_map]
  rfl

theorem IsAction.preserves {f g : Point → Point} (h : IsAction m f g)
    (hp : Inside m p) (t : Nat) : walks m t (f p) = walks m t p := by
  obtain ⟨hf,_,he⟩ := h p hp
  induction t generalizing p with
  | zero => simp only [walks, if_pos hp, if_pos hf]
  | succ t ih =>
    rw [neighbor_step hf, neighbor_step hp, ← perm_sum (he.map (walks m t)), List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have hi : Inside m x := of_decide_eq_true (List.mem_filter.mp hx).2
    exact ih hi (h _ hi).1 (h _ hi).2.1 (h _ hi).2.2

theorem SameOrbit.walk_eq (h : SameOrbit m p q) (hp : Inside m p) (t : Nat) :
    walks m t p = walks m t q := by
  obtain ⟨_,_,a,_,rfl,_⟩ := h
  exact (a.preserves hp t).symm

private theorem join_action {f g u v : Point → Point}
    (h : IsAction m f g) (k : IsAction m u v) :
    IsAction m (u ∘ f) (g ∘ v) := by
  intro p hp
  obtain ⟨hf,hgf,hn⟩ := h _ hp
  obtain ⟨hu,hvu,hx⟩ := k _ hf
  refine ⟨hu,?_,?_⟩
  · simp only [Function.comp_apply,hvu,hgf]
  · rw [← List.map_map]
    exact (hn.map u).trans hx

theorem SameOrbit.refl (m : Nat) (p : Point) : SameOrbit m p p := by
  have act : IsAction m id id := by
    intro x hx
    exact ⟨hx,rfl,by rewrite [List.map_id]; exact List.Perm.refl _⟩
  exact ⟨id,id,act,act,rfl,rfl⟩

theorem SameOrbit.symm (h : SameOrbit m p q) : SameOrbit m q p := by
  obtain ⟨f,g,a,b,c,d⟩ := h
  exact ⟨g,f,b,a,d,c⟩

theorem SameOrbit.trans (h : SameOrbit m p q) (k : SameOrbit m q r) : SameOrbit m p r := by
  obtain ⟨f,g,a,b,c,d⟩ := h
  obtain ⟨u,v,e,i,j,l⟩ := k
  exact ⟨u ∘ f,g ∘ v,join_action a e,join_action i b,
    (congrArg u c).trans j,(congrArg g l).trans d⟩

private theorem involution (f : Point → Point) (hf : ∀ x, f (f x) = x)
    (dirs : (moves.map f).Perm moves) (hs : ∀ x d, shift (f x) (f d) = f (shift x d))
    (hi : ∀ x, Inside m (f x) ↔ Inside m x) (p : Point) :
    SameOrbit m p (f p) := by
  have act : IsAction m f f := by
    intro x hx
    refine ⟨(hi x).mpr hx,hf x,?_⟩
    have a := (dirs.map (shift (f x))).filter (fun q => decide (Inside m q))
    have same : (fun q => decide (Inside m q)) ∘ f = (fun q => decide (Inside m q)) := by
      funext q
      simp only [Function.comp_apply, hi]
    rw [List.map_map] at a
    have e : shift (f x) ∘ f = f ∘ shift x := funext (hs x)
    rw [e, ← List.map_map, List.filter_map, same] at a
    exact a
  exact ⟨f,f,act,act,rfl,hf p⟩

private theorem swap₁ (m : Nat) (x y z : Int) : SameOrbit m (x,y,z) (y,x,z) :=
  involution (fun p => (p.2.1,p.1,p.2.2)) (by intros; rfl) (by decide) (by intros; rfl)
    (by intro; simp only [Inside, mass, peak, Nat.max_le, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm, and_assoc, and_comm, and_left_comm]) (x,y,z)

private theorem swap₂ (m : Nat) (x y z : Int) : SameOrbit m (x,y,z) (x,z,y) :=
  involution (fun p => (p.1,p.2.2,p.2.1)) (by intros; rfl) (by decide) (by intros; rfl)
    (by intro; simp only [Inside, mass, peak, Nat.max_le, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm, and_assoc, and_comm, and_left_comm]) (x,y,z)

private theorem abs₁ (m : Nat) (x y z : Int) : SameOrbit m (x,y,z) (x.natAbs,y,z) := by
  have a : SameOrbit m (x,y,z) (-x,y,z) :=
    involution flipX (by intro; simp only [flipX, Int.neg_neg]) flip_moves
      (by intros; simp only [shift, flipX, Int.neg_add])
      (by intro; simp only [Inside, peak, mass, flipX, Int.natAbs_neg]) (x,y,z)
  rcases Int.natAbs_eq x with h | h
  · rw [← h]; exact SameOrbit.refl ..
  · rw [show (x.natAbs : Int) = -x by omega]; exact a

private theorem abs_all (m : Nat) (x y z : Int) :
    SameOrbit m (x,y,z) (x.natAbs,y.natAbs,z.natAbs) := by
  exact (((((((abs₁ m x y z).trans (swap₁ ..)).trans (abs₁ ..)).trans
    (swap₁ ..)).trans (swap₂ ..)).trans (swap₁ ..)).trans (abs₁ ..)).trans
    ((swap₁ ..).trans (swap₂ ..))

private theorem sort_orbit (m a b c : Nat) :
    SameOrbit m (a,b,c) (point (max a (max b c),
      a+b+c - max a (max b c) - min a (min b c), min a (min b c))) := by
  have cases : (a ≥ b ∧ b ≥ c) ∨ (a ≥ c ∧ c ≥ b) ∨ (b ≥ a ∧ a ≥ c) ∨
      (b ≥ c ∧ c ≥ a) ∨ (c ≥ a ∧ a ≥ b) ∨ (c ≥ b ∧ b ≥ a) := by omega
  rcases cases with h | h | h | h | h | h
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (a,b,c) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact SameOrbit.refl ..
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (a,c,b) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact (swap₂ ..)
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (b,a,c) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact (swap₁ ..)
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (b,c,a) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact ((swap₁ m a b c).trans (swap₂ ..))
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (c,a,b) := by simp only [Prod.mk.injEq]; omega
    rw [eq]; exact ((swap₂ m a b c).trans (swap₁ ..))
  · have eq : (max a (max b c),a+b+c-max a (max b c)-min a (min b c),min a (min b c)) =
        (c,b,a) := by simp only [Prod.mk.injEq]; omega
    rw [eq]
    exact ((swap₁ m a b c).trans
      ((swap₂ m b a c).trans (swap₁ ..)))

theorem sameOrbit_of_key (m : Nat) (h : key p = key q) : SameOrbit m p q := by
  have rep (x : Point) : SameOrbit m x (point (key x)) := by
    obtain ⟨a,b,c⟩ := x
    exact (abs_all m a b c).trans (sort_orbit _ _ _ _)
  have hp := rep p
  rw [h] at hp
  exact hp.trans (rep q).symm

theorem count_iff_orbit {t : Nat} (sep : Separates m t) (hp : Inside m p) (hq : Inside m q) :
    walks m t p = walks m t q ↔ SameOrbit m p q :=
  ⟨fun h => sameOrbit_of_key m (sep p q hp hq h), fun h => h.walk_eq hp t⟩

theorem orbit_iff_key {t : Nat} (sep : Separates m t) (hp : Inside m p) (hq : Inside m q) :
    SameOrbit m p q ↔ key p = key q :=
  ⟨fun h => sep p q hp hq (h.walk_eq hp t), sameOrbit_of_key m⟩

/-- Retaining the entire history cannot beat the lower bound. -/
theorem history_lower_bound {t : Nat} (hm : 0 < m) (ht : t < depth m) :
    ∃ x y, Inside m x ∧ Inside m y ∧ key x ≠ key y ∧
      ∀ s ≤ t, walks m s x = walks m s y := by
  obtain ⟨x,y,hx,hy,hne,a,b⟩ := early_collision hm ht
  refine ⟨x,y,hx,hy,hne,fun s hs => ?_⟩
  have go (z : Point) (hz : walks m t z = 12^t) : walks m s z = 12^s := by
    rw [full_iff] at hz ⊢
    unfold Buffered at *
    omega
  exact (go x a).trans (go y b).symm

end Synergetics.FCC
