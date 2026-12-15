import CrossMath.Logic

/-!
# A positive one-dimensional analogue of univalence

A change of type acts coherently on families in every test context.
Here a path is a natural isomorphism of representable set-valued functors.
Evaluation on the identity (Yoneda) yields the equivalence of the fibres.
This is a groupoid of sets, with no identification of its arrows with Lean Eq.
-/
namespace CrossMath.ContextPath
universe u
variable {X Y Z : Type u}

/-- Test every family with values in X and require compatibility with every substitution. -/
structure Path (X Y : Type u) where
  action (C : Type u) : (C → X) ≃ (C → Y)
  stable {C D : Type u} (f : C → X) (g : D → C) :
    action D (f ∘ g) = action C f ∘ g

def Path.map (p : Path X Y) : X → Y := p.action X id

theorem action_is_pointwise (p : Path X Y) (C : Type u) (f : C → X) :
    p.action C f = p.map ∘ f := p.stable id f

def refl (X : Type u) : Path X X where
  action _ := Equiv.refl _
  stable _ _ := rfl

def seq (p : Path X Y) (q : Path Y Z) : Path X Z where
  action C := (p.action C).trans (q.action C)
  stable f g := by simp only [Equiv.trans_apply, p.stable, q.stable]

def reverse (p : Path X Y) : Path Y X where
  action C := (p.action C).symm
  stable {C D} f g := by
    apply (p.action D).injective
    rw [Equiv.apply_symm_apply, p.stable, Equiv.apply_symm_apply]

theorem ext {p q : Path X Y} (h : p.map = q.map) : p = q := by
  have he : p.action = q.action := by
    funext C
    exact Equiv.ext fun f => by rw [action_is_pointwise, action_is_pointwise, h]
  cases p
  cases q
  congr

theorem seq_map (p : Path X Y) (q : Path Y Z) :
    (seq p q).map = q.map ∘ p.map := action_is_pointwise q X p.map

theorem reverse_seq (p : Path X Y) : seq p (reverse p) = refl X :=
  ext ((p.action X).symm_apply_apply id)

theorem seq_reverse (p : Path X Y) : seq (reverse p) p = refl Y :=
  ext ((p.action Y).apply_symm_apply id)

def transport (p : Path X Y) : X ≃ Y where
  toFun := p.map
  invFun := (reverse p).map
  left_inv x := by
    change ((reverse p).map ∘ p.map) x = x
    rw [← seq_map, reverse_seq]; rfl
  right_inv y := by
    change (p.map ∘ (reverse p).map) y = y
    rw [← seq_map, seq_reverse]; rfl

def ofEquiv (e : X ≃ Y) : Path X Y where
  action _ :=
    { toFun := fun f => e ∘ f
      invFun := fun g => e.symm ∘ g
      left_inv := fun f => funext fun x => e.symm_apply_apply (f x)
      right_inv := fun g => funext fun x => e.apply_symm_apply (g x) }
  stable _ _ := rfl

/-- Representation theorem. Natural invertible transport is exactly a bijection. -/
def correspondence (X Y : Type u) : Path X Y ≃ (X ≃ Y) where
  toFun := transport
  invFun := ofEquiv
  left_inv _ := ext rfl
  right_inv _ := Equiv.ext fun _ => rfl

theorem seq_transport (p : Path X Y) (q : Path Y Z) :
    transport (seq p q) = (transport p).trans (transport q) :=
  Equiv.ext (congrFun (seq_map p q))

theorem seq_assoc {W : Type u} (p : Path X Y) (q : Path Y Z) (r : Path Z W) :
    seq (seq p q) r = seq p (seq q r) := rfl

theorem from_equality (h : X = Y) :
    correspondence X Y (ofEquiv (Equiv.cast h)) = Equiv.cast h :=
  (correspondence X Y).apply_symm_apply _

def flip : Path Bool Bool := ofEquiv (Equiv.swap false true)

theorem flip_path : flip.map false = true ∧ flip ≠ refl Bool ∧ seq flip flip = refl Bool := by
  have h : flip.map false = true := Equiv.swap_apply_left false true
  refine ⟨h, fun he => Bool.false_ne_true (he ▸ h : (refl Bool).map false = true), ?_⟩
  apply ext
  rw [seq_map]
  funext b
  exact Equiv.swap_apply_self false true b

theorem flip_not_from_lean_equality (h : Bool = Bool) : ofEquiv (Equiv.cast h) ≠ flip := by
  rw [Equiv.cast_refl]
  have he : ofEquiv (Equiv.refl Bool) = refl Bool := ext rfl
  rw [he]
  exact flip_path.2.1.symm

end CrossMath.ContextPath
