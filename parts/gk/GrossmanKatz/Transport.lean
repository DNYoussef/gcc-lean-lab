import GrossmanKatz.Integral

/-! # Moving results between calculi
Sections 6.8–6.9 and 9.2 of Non-Newtonian Calculus. Re-encoding the entire
problem and translating a graph within a fixed calculus are different operations.
-/
noncomputable section
open Filter Topology Set
namespace GK

section Change
variable {A B X Y : Type*} (α : Scale A) (β : Scale B) (σ : Scale X) (τ : Scale Y)
  (f : A → B) (a b : A) (d : B)

/-- Apply the two arithmetic isomorphisms to the graph of f. -/
def transport : X → Y := lift σ τ (coord α β f)

@[simp] theorem coord_transport : coord σ τ (transport α β σ τ f) = coord α β f :=
  coord_lift _ _ _

@[simp] theorem transport_apply :
    transport α β σ τ f (convert α σ a) = convert β τ (f a) := by
  simp [transport, lift, convert]

@[simp] theorem transport_back :
    transport σ τ α β (transport α β σ τ f) = f := by simp [transport]

theorem transport_limit :
    TendsTo σ τ (transport α β σ τ f) (convert α σ a) (convert β τ d) ↔ TendsTo α β f a d := by
  simp [TendsTo, convert]

theorem transport_contAt :
    ContAt σ τ (transport α β σ τ f) (convert α σ a) ↔ ContAt α β f a := by
  simp [ContAt, convert]

theorem transport_contOn :
    ContOn σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) ↔ ContOn α β f a b := by
  simp [ContOn, convert]

theorem transport_gradient :
    gradient σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) =
      convert β τ (gradient α β f a b) := by
  simp only [gradient, transport_apply]
  simp [convert]

theorem transport_hasD :
    HasD σ τ (transport α β σ τ f) (convert β τ d) (convert α σ a) ↔ HasD α β f d a := by
  simp [HasD, convert]

theorem transport_D :
    D σ τ (transport α β σ τ f) (convert α σ a) = convert β τ (D α β f a) := by
  simp [D, convert]

theorem transport_integrable :
    IntegrableOnScale σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) ↔
    IntegrableOnScale α β f a b := by simp [IntegrableOnScale, convert]

theorem transport_integral :
    integral σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) =
      convert β τ (integral α β f a b) := by simp [integral, convert]

theorem transport_average :
    average σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) =
      convert β τ (average α β f a b) := by simp [average, convert]

theorem transport_uniform (m c : ℝ) :
    transport α β σ τ (uniform α β m c) = uniform σ τ m c := by
  simp [transport, uniform]

end Change

section Shift
variable {A B : Type*} {α : Scale A} {β : Scale B} {f : A → B} {a b : A} {d : B}

/-- The graph (x,y) moves to (x ⊕ p, y ⊕ q). In log coordinates these
translations are independent positive rescalings of x and y. -/
def shift (α : Scale A) (β : Scale B) (p : A) (q : B) (f : A → B) (x : A) : B :=
  add β (f (sub α x p)) q

@[simp] theorem shift_apply (α : Scale A) (β : Scale B) (p : A) (q : B) (f : A → B) (a : A) :
    shift α β p q f (add α a p) = add β (f a) q := by
  simp [shift, sub, add]

theorem shift_gradient (α : Scale A) (β : Scale B) (p : A) (q : B) (f : A → B) (a b : A) :
    gradient α β (shift α β p q f) (add α a p) (add α b p) = gradient α β f a b := by
  simp only [gradient, shift_apply]
  simp [add]

theorem HasD.shift (h : HasD α β f d a) (p : A) (q : B) :
    HasD α β (GK.shift α β p q f) d (GK.add α a p) := by
  let t := α.symm a + α.symm p
  have hu : HasDerivAt (fun x => x - α.symm p) 1 t :=
    (hasDerivAt_id' t).sub_const _
  have hcomp := HasDerivAt.comp_of_eq t h hu (by simp [t])
  simpa [HasD, coord_def, GK.shift, GK.add, GK.sub, Function.comp_def, t] using
    hcomp.add_const (β.symm q)

theorem shift_hasD_iff (p : A) (q : B) :
    HasD α β (shift α β p q f) d (add α a p) ↔ HasD α β f d a := by
  refine ⟨fun h => ?_, fun h => h.shift p q⟩
  have ht := h.shift (α (-α.symm p)) (β (-β.symm q))
  have hf : shift α β (α (-α.symm p)) (β (-β.symm q)) (shift α β p q f) = f := by
    funext x; simp [shift, add, sub]
  rw [hf] at ht
  simpa [add] using ht
end Shift
end GK
