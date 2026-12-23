import CrossMath.Logic

/-!
# A positive one-dimensional analogue of univalence

A change of type acts coherently on families in every test context.
Here a path is a natural isomorphism of representable set-valued functors.
Evaluation on the identity (Yoneda) yields the equivalence of the fibres.
This is a groupoid of sets, with no identification of its arrows with Lean Eq.

A family of values is a function from a context to a type. Substitution means precomposing it
with a map of contexts. Applying substitution to the identity family gives
`action_is_pointwise`. Thus a path is determined by a single map, and reversing the path
supplies the inverse. This is the case of invertible maps between represented functors in
[Riehl2016], Corollary 2.2.8. The identity evaluation also appears in the full faithfulness
proof in [MathlibYoneda2026].

The swap of two elements in [HoTT2013], Example 3.1.9, yields a nontrivial loop by univalence.
Here `correspondence` constructs a bijection for the defined paths. Lean equality proofs are
interchangeable, so every cast along a Boolean equality loop is the identity. This explains why
`flip_not_from_lean_equality` can hold alongside the correspondence.

References
[Riehl2016] E. Riehl, Category Theory in Context, Dover Publications, 2016, isbn:9780486809038.
[MathlibYoneda2026] Mathlib contributors, The Yoneda embedding, Mathlib v4.28.0,
CategoryTheory.Yoneda, 2026.
[HoTT2013] The Univalent Foundations Program, Homotopy Type Theory, Univalent Foundations of
Mathematics, Institute for Advanced Study, 2013, arXiv:1308.0729.
-/
namespace CrossMath.ContextPath
universe u
variable {X Y Z : Type u}

/-- Test every family with values in X and require compatibility with every substitution. -/
structure Path (X Y : Type u) where
  action (C : Type u) : (C → X) ≃ (C → Y)
  stable {C D : Type u} (f : C → X) (g : D → C) :
    action D (f ∘ g) = action C f ∘ g

/-- Evaluate a path on the identity family to obtain its underlying function. -/
def Path.map (p : Path X Y) : X → Y := p.action X id

/-- Substituting the desired family into the identity determines the action at every context. -/
theorem action_is_pointwise (p : Path X Y) (C : Type u) (f : C → X) :
    p.action C f = p.map ∘ f := p.stable id f

/-- The path that leaves every family unchanged. -/
def refl (X : Type u) : Path X X where
  action _ := Equiv.refl _
  stable _ _ := rfl

/-- Compose the two bijections in each context. Both commute with substitution. -/
def seq (p : Path X Y) (q : Path Y Z) : Path X Z where
  action C := (p.action C).trans (q.action C)
  stable f g := by simp only [Equiv.trans_apply, p.stable, q.stable]

/-- Invert each bijection. Applying the forward bijection checks that the inverse respects
substitution. -/
def reverse (p : Path X Y) : Path Y X where
  action C := (p.action C).symm
  stable {C D} f g := by
    -- The forward bijection is injective, so equality after applying it suffices.
    apply (p.action D).injective
    rw [Equiv.apply_symm_apply, p.stable, Equiv.apply_symm_apply]

/-- Agreement on identity families gives agreement everywhere, so the paths coincide. -/
theorem ext {p q : Path X Y} (h : p.map = q.map) : p = q := by
  -- Evaluate the two actions on an arbitrary family, using the common underlying map.
  have he : p.action = q.action := by
    funext C
    exact Equiv.ext fun f => by rw [action_is_pointwise, action_is_pointwise, h]
  -- Once the actions agree, only proofs of the substitution law remain.
  cases p
  cases q
  congr

/-- The map of a composite acts by applying the two underlying functions in order. -/
theorem seq_map (p : Path X Y) (q : Path Y Z) :
    (seq p q).map = q.map ∘ p.map := action_is_pointwise q X p.map

/-- Going forward and then backward fixes the identity family, hence the whole path. -/
theorem reverse_seq (p : Path X Y) : seq p (reverse p) = refl X :=
  ext ((p.action X).symm_apply_apply id)

/-- The inverse followed by the original path also cancels in every context. -/
theorem seq_reverse (p : Path X Y) : seq (reverse p) p = refl Y :=
  ext ((p.action Y).apply_symm_apply id)

/-- Extract a bijection of the two types using the reverse path as inverse. -/
def transport (p : Path X Y) : X ≃ Y where
  toFun := p.map
  invFun := (reverse p).map
  -- Read each inverse law as evaluation of a path followed by its reverse.
  left_inv x := by
    change ((reverse p).map ∘ p.map) x = x
    rw [← seq_map, reverse_seq]; rfl
  right_inv y := by
    change (p.map ∘ (reverse p).map) y = y
    rw [← seq_map, seq_reverse]; rfl

/-- Apply a bijection to each member of a family. Its inverse undoes every such application. -/
def ofEquiv (e : X ≃ Y) : Path X Y where
  action _ :=
    { toFun := fun f => e ∘ f
      invFun := fun g => e.symm ∘ g
      -- Test the inverse identities at each index of a family.
      left_inv := fun f => funext fun x => e.symm_apply_apply (f x)
      right_inv := fun g => funext fun x => e.apply_symm_apply (g x) }
  stable _ _ := rfl

/-- Representation theorem. Natural invertible transport is exactly a bijection. -/
def correspondence (X Y : Type u) : Path X Y ≃ (X ≃ Y) where
  toFun := transport
  invFun := ofEquiv
  left_inv _ := ext rfl
  right_inv _ := Equiv.ext fun _ => rfl

/-- Transport preserves composition because the underlying functions compose in order. -/
theorem seq_transport (p : Path X Y) (q : Path Y Z) :
    transport (seq p q) = (transport p).trans (transport q) :=
  Equiv.ext (congrFun (seq_map p q))

/-- Both ways to group three paths compose their actions in the same order. -/
theorem seq_assoc {W : Type u} (p : Path X Y) (q : Path Y Z) (r : Path Z W) :
    seq (seq p q) r = seq p (seq q r) := rfl

/-- An equality can supply a bijection by casting. Turning that bijection into a path recovers
it on transport. -/
theorem from_equality (h : X = Y) :
    correspondence X Y (ofEquiv (Equiv.cast h)) = Equiv.cast h :=
  (correspondence X Y).apply_symm_apply _

/-- Exchange the two Boolean values in every family. -/
def flip : Path Bool Bool := ofEquiv (Equiv.swap false true)

/-- The swap moves false yet cancels itself, giving a nonidentity loop of order two. -/
theorem flip_path : flip.map false = true ∧ flip ≠ refl Bool ∧ seq flip flip = refl Bool := by
  -- The image of false witnesses that this path differs from the identity.
  have h : flip.map false = true := Equiv.swap_apply_left false true
  refine ⟨h, fun he => Bool.false_ne_true (he ▸ h : (refl Bool).map false = true), ?_⟩
  -- For the square of the path it suffices to show that two swaps fix each value.
  apply ext
  rw [seq_map]
  funext b
  exact Equiv.swap_apply_self false true b

/-- Every equality proof from the Boolean type to itself casts as the identity, which cannot
swap the bits. -/
theorem flip_not_from_lean_equality (h : Bool = Bool) : ofEquiv (Equiv.cast h) ≠ flip := by
  -- Proof irrelevance identifies the supplied loop with reflexivity, whose cast fixes both
  -- bits.
  rw [Equiv.cast_refl]
  have he : ofEquiv (Equiv.refl Bool) = refl Bool := ext rfl
  rw [he]
  exact flip_path.2.1.symm

end CrossMath.ContextPath
