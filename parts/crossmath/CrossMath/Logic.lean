import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# 25, 26, 35 · Marks, existential graphs, and equivalence

* For finite forms, the two interpretations of juxtaposition are Boolean duals.
  Closed primary arithmetic has a provably unique value modulo calling,
  crossing and the identity conventions for empty space.
* The Alpha proof calculus is sound and complete for propositional entailment.
  This gives a transfer theorem for equations of marks. Beta uses scoped identity
  lines, with the outermost occurrence represented by an existential binder.
* The last section tests the actual equality-to-equivalence map of Lean.
  The obstruction concerns its proof-irrelevant equality only.

## References

* L. H. Kauffman, [Arithmetic in the Form](https://homepages.math.uic.edu/~kauffman/ArithForm.pdf)
  and "Laws of Form – An Exploration in Mathematics and Foundations" (draft), §§IV–V.
* [Peirce’s Deductive Logic](https://plato.stanford.edu/entries/peirce-logic/),
  the Stanford Encyclopedia of Philosophy, section on existential graphs.
* [The HoTT Book](https://homotopytypetheory.org/book/) §2.10 on identity of types.
* [Lean Reference](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/)
  on proof irrelevance and propositional extensionality.
-/
set_option autoImplicit false
namespace CrossMath
universe u v

/-- Ordered binary syntax tracks both placements of a hole. Semantics forgets
the order and parenthesization of siblings. -/
inductive Form (V : Type u) where
  | blank
  | var (x : V)
  | juxt (a b : Form V)
  | cut (a : Form V)

namespace Form
variable {V : Type u} {A : Type v} [BooleanAlgebra A]

/-- Spencer-Brown under Kauffman's convention, with marked = true. -/
def mark (ρ : V → A) : Form V → A
  | blank => ⊥
  | var x => ρ x
  | juxt a b => mark ρ a ⊔ mark ρ b
  | cut a => (mark ρ a)ᶜ

/-- Peirce's Alpha reading, with the empty sheet = true. -/
def alpha (ρ : V → A) : Form V → A
  | blank => ⊤
  | var x => ρ x
  | juxt a b => alpha ρ a ⊓ alpha ρ b
  | cut a => (alpha ρ a)ᶜ

theorem dual (ρ : V → A) (a : Form V) :
    alpha ρ a = (mark (fun x => (ρ x)ᶜ) a)ᶜ := by
  induction a <;> simp_all [alpha, mark, compl_sup]

theorem calling (ρ : V → A) (a : Form V) : mark ρ (juxt a a) = mark ρ a := by
  simp [mark]

theorem crossing (ρ : V → A) (a : Form V) : mark ρ (cut (cut a)) = mark ρ a := by
  simp [mark]

theorem position (ρ : V → A) (a : Form V) :
    mark ρ (cut (juxt (cut a) a)) = mark ρ blank := by
  simp [mark]

/-- Transposition expresses (a ∨ c) ∧ (b ∨ c) = (a ∧ b) ∨ c. -/
theorem transposition (ρ : V → A) (a b c : Form V) :
    mark ρ (cut (juxt (cut (juxt a c)) (cut (juxt b c)))) =
    mark ρ (juxt (cut (juxt (cut a) (cut b))) c) := by
  simp only [mark, compl_sup, compl_inf, compl_compl, ← sup_inf_right]

def meet (a b : Form V) := cut (juxt (cut a) (cut b))

theorem meet_mark (ρ : V → A) (a b : Form V) :
    mark ρ (meet a b) = mark ρ a ⊓ mark ρ b := by
  simp [meet, mark, compl_sup]

def rename {W : Type*} (f : V → W) : Form V → Form W
  | blank => blank
  | var x => var (f x)
  | juxt a b => juxt (rename f a) (rename f b)
  | cut a => cut (rename f a)

theorem mark_rename {W : Type*} (ρ : W → A) (f : V → W) (a : Form V) :
    mark ρ (rename f a) = mark (ρ ∘ f) a := by
  induction a <;> simp_all [mark, rename]

/-- Construct a form for every finite Boolean truth table by Shannon expansion. -/
def table : (n : ℕ) → ((Fin n → Bool) → Bool) → Form (Fin n)
  | 0, f => if f Fin.elim0 then cut blank else blank
  | n+1, f =>
    juxt
      (meet (var 0) (rename Fin.succ (table n (fun ρ => f (Fin.cons true ρ)))))
      (meet (cut (var 0)) (rename Fin.succ (table n (fun ρ => f (Fin.cons false ρ)))))

theorem table_correct (n : ℕ) (f : (Fin n → Bool) → Bool) (ρ : Fin n → Bool) :
    mark ρ (table n f) = f ρ := by
  induction n with
  | zero =>
    have h : ρ = Fin.elim0 := funext fun i => i.elim0
    subst ρ
    rw [table]
    cases f Fin.elim0 <;> rfl
  | succ n ih =>
    simp only [table, mark, meet_mark, mark_rename, ih]
    have he : (Fin.cons (ρ 0) (ρ ∘ Fin.succ) : Fin (n+1) → Bool) = ρ := by
      funext i
      cases i using Fin.cases <;> rfl
    cases h : ρ 0 <;> rw [h] at he <;> simp [he]

namespace Closed
abbrev Expr := Form Empty
def one : Expr := cut blank
def value : Expr → Bool := mark Empty.elim

/-- Equational derivations. The only mark-specific rules act on empty marks. -/
inductive Same : Expr → Expr → Prop where
  | refl (a) : Same a a
  | symm {a b} : Same a b → Same b a
  | trans {a b c} : Same a b → Same b c → Same a c
  | inside {a b} : Same a b → Same (cut a) (cut b)
  | beside {a b c d} : Same a b → Same c d → Same (juxt a c) (juxt b d)
  | emptyLeft (a) : Same (juxt blank a) a
  | emptyRight (a) : Same (juxt a blank) a
  | call : Same (juxt one one) one
  | cross : Same (cut one) blank

theorem Same.sound {a b : Expr} (h : Same a b) : value a = value b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | inside _ ih => exact congrArg compl ih
  | beside _ _ ih jh => exact congrArg₂ (· ⊔ ·) ih jh
  | emptyLeft a => exact bot_sup_eq _
  | emptyRight a => exact sup_bot_eq _
  | call => rfl
  | cross => rfl

def normal (b : Bool) : Expr := if b then one else blank

theorem normalize (a : Expr) : Same a (normal (value a)) := by
  induction a with
  | blank => exact .refl _
  | var x => exact x.elim
  | cut a ih =>
    apply Same.trans (Same.inside ih)
    change Same _ (normal !(value a))
    cases value a
    · exact .refl _
    · exact .cross
  | juxt a b ih jh =>
    apply Same.trans (Same.beside ih jh)
    change Same _ (normal (value a || value b))
    cases value a <;> cases value b
    · exact .emptyLeft _
    · exact .emptyLeft _
    · exact .emptyRight _
    · exact .call

theorem same_iff (a b : Expr) : Same a b ↔ value a = value b := by
  refine ⟨Same.sound, fun h => ?_⟩
  exact (normalize a).trans (h.symm ▸ (normalize b).symm : Same (normal (value a)) b)

theorem unique_normal (a : Expr) : ∃! b : Bool, Same a (normal b) := by
  refine ⟨value a, normalize a, fun b h => ?_⟩
  exact (show b = value (normal b) by cases b <;> rfl).trans h.sound.symm

end Closed
end Form

namespace Alpha
open Form
variable {V : Type u} {A : Type v} [BooleanAlgebra A]

inductive Context (V : Type u) where
  | hole
  | under (c : Context V)
  | left (c : Context V) (b : Form V)
  | right (a : Form V) (c : Context V)

namespace Context

def plug : Context V → Form V → Form V
  | hole, a => a
  | under c, a => cut (plug c a)
  | left c b, a => juxt (plug c a) b
  | right b c, a => juxt b (plug c a)

def even : Context V → Bool
  | hole => true
  | under c => !even c
  | left c _ | right _ c => even c

theorem variance (c : Context V) (ρ : V → A) {a b : Form V}
    (h : alpha ρ a ≤ alpha ρ b) :
    if c.even then alpha ρ (c.plug a) ≤ alpha ρ (c.plug b)
    else alpha ρ (c.plug b) ≤ alpha ρ (c.plug a) := by
  induction c with
  | hole => exact h
  | under c ih =>
    cases he : c.even <;> simp [he, even, plug, alpha, compl_le_compl_iff_le] at ih ⊢ <;> exact ih
  | left c b ih =>
    cases he : c.even <;> simp only [he, even, plug, alpha, Bool.false_eq_true,
      if_false, if_true] at ih ⊢ <;> exact inf_le_inf_right _ ih
  | right a c ih =>
    cases he : c.even <;> simp only [he, even, plug, alpha, Bool.false_eq_true,
      if_false, if_true] at ih ⊢ <;> exact inf_le_inf_left _ ih

/-- If two graphs agree wherever p holds, this agreement survives any context. -/
theorem relative (c : Context V) (ρ : V → A) (p : A) {a b : Form V}
    (h : p ⊓ alpha ρ a = p ⊓ alpha ρ b) :
    p ⊓ alpha ρ (c.plug a) = p ⊓ alpha ρ (c.plug b) := by
  induction c with
  | hole => exact h
  | under c ih =>
    have aux (x : A) : p ⊓ (p ⊓ x)ᶜ = p ⊓ xᶜ := by
      rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
    simp only [plug, alpha]
    rw [← aux, ih, aux]
  | left c b ih => simp only [plug, alpha, ← inf_assoc, ih]
  | right a c ih =>
    simp only [plug, alpha]
    rw [inf_left_comm, ih, inf_left_comm]

theorem congr (c : Context V) (ρ : V → A) {a b : Form V} (h : alpha ρ a = alpha ρ b) :
    alpha ρ (c.plug a) = alpha ρ (c.plug b) := by
  simpa using c.relative ρ ⊤ (congrArg (⊤ ⊓ ·) h)

end Context

/-- Reversible moves are closed under placement in any surrounding context. -/
inductive Reversible : Form V → Form V → Prop where
  | doubleCut (a) : Reversible (cut (cut a)) a
  | iterate (p a) (c : Context V) :
      Reversible (juxt p (c.plug a)) (juxt p (c.plug (juxt p a)))
  | swap (a b) : Reversible (juxt a b) (juxt b a)
  | regroup (a b d) : Reversible (juxt (juxt a b) d) (juxt a (juxt b d))
  | sheet (a) : Reversible (juxt a blank) a
  | place (c : Context V) {a b} : Reversible a b → Reversible (c.plug a) (c.plug b)
  | reverse {a b} : Reversible a b → Reversible b a

theorem Reversible.sound (ρ : V → A) {a b : Form V} (h : Reversible a b) :
    alpha ρ a = alpha ρ b := by
  induction h with
  | doubleCut => exact compl_compl _
  | iterate p a c =>
    apply c.relative ρ (alpha ρ p) (a := a) (b := juxt p a)
    simp [alpha]
  | swap => exact inf_comm _ _
  | regroup => exact inf_assoc _ _ _
  | sheet => exact inf_top_eq _
  | place c _ ih => exact c.congr ρ ih
  | reverse _ ih => exact ih.symm

/-- Forward Alpha proofs include erasure in even areas and insertion in odd areas. -/
inductive Proof : Form V → Form V → Prop where
  | refl (a) : Proof a a
  | change {a b} : Reversible a b → Proof a b
  | erase (c : Context V) (a : Form V) : c.even = true → Proof (c.plug a) (c.plug blank)
  | insert (c : Context V) (a : Form V) : c.even = false → Proof (c.plug blank) (c.plug a)
  | trans {a b d} : Proof a b → Proof b d → Proof a d

theorem Proof.sound (ρ : V → A) {a b : Form V} (h : Proof a b) : alpha ρ a ≤ alpha ρ b := by
  induction h with
  | refl => exact le_rfl
  | change h => exact (h.sound ρ).le
  | erase c a he =>
    simpa only [he, if_true] using c.variance ρ (a := a) (b := blank) le_top
  | insert c a he =>
    simpa only [he, Bool.false_eq_true, if_false] using c.variance ρ (a := a) (b := blank) le_top
  | trans _ _ ih jh => exact ih.trans jh

/-- Erasing an arbitrary graph beneath a single cut would be unsound. -/
theorem odd_erasure_fails (p : V) : ¬ Proof (cut (var p)) (cut (blank : Form V)) := by
  intro h
  have hh := h.sound (fun _ => false)
  exact Bool.false_ne_true (show false = true from top_unique hh)


namespace Proof

variable {a b d : Form V}

theorem under (h : Proof a b) : Proof (cut b) (cut a) := by
  induction h with
  | refl => exact .refl _
  | change h => exact .change (.place (.under .hole) h.reverse)
  | erase c a he => exact .insert (.under c) a (by simp [Context.even, he])
  | insert c a he => exact .erase (.under c) a (by simp [Context.even, he])
  | trans _ _ ih jh => exact jh.trans ih

theorem beside (h : Proof a b) (d : Form V) : Proof (juxt a d) (juxt b d) := by
  induction h with
  | refl => exact .refl _
  | change h => exact .change (.place (.left .hole d) h)
  | erase c a he => exact .erase (.left c d) a he
  | insert c a he => exact .insert (.left c d) a he
  | trans _ _ ih jh => exact ih.trans jh

theorem fst (a b : Form V) : Proof (juxt a b) a :=
  (erase (.right a .hole) b rfl).trans (.change (.sheet a))

theorem snd (a b : Form V) : Proof (juxt a b) b :=
  (change (.swap a b)).trans (fst b a)

theorem pair (h : Proof d a) (k : Proof d b) : Proof d (juxt a b) := by
  have dup : Proof d (juxt d d) :=
    (change (Reversible.sheet d).reverse).trans
      ((change (Reversible.iterate d blank .hole)).trans
        (.change (.place (.right d .hole) (.sheet d))))
  exact dup.trans ((h.beside d).trans ((change (.swap a d)).trans
    ((k.beside a).trans (.change (.swap b a)))))

theorem bottom (a : Form V) : Proof (cut blank) a :=
  (insert (.under .hole) (cut a) rfl).trans (.change (.doubleCut a))

/-- Deiteration removes the repeated antecedent from the inner area. -/
theorem remove (h : Proof d a) (k : Proof d (cut (juxt a b))) : Proof d (cut b) :=
  (h.pair k).trans ((change (Reversible.iterate a b (.under .hole)).reverse).trans (snd _ _))

theorem contra (h : Proof d a) (k : Proof d (cut a)) : Proof d (cut blank) :=
  h.remove (k.trans (under (change (.sheet a))))

theorem discharge (h : Proof (juxt a (cut b)) (cut blank)) : Proof a b := by
  have k : Proof a (cut (juxt a (cut b))) :=
    (erase .hole a rfl).trans ((change (Reversible.doubleCut blank).reverse).trans h.under)
  exact ((refl a).remove k).trans (.change (.doubleCut b))

theorem split (p : Form V) (h : Proof (juxt p a) b) (k : Proof (juxt (cut p) a) b) :
    Proof a b := by
  apply discharge
  have ha := fst a (cut b)
  have hb := snd a (cut b)
  have hp : Proof (juxt a (cut b)) (cut p) := by
    apply discharge
    have ht := fst (juxt a (cut b)) (cut (cut p))
    have hp' := (snd (juxt a (cut b)) (cut (cut p))).trans (change (.doubleCut p))
    exact ((hp'.pair (ht.trans ha)).trans h).contra (ht.trans hb)
  exact ((hp.pair ha).trans k).contra hb

end Proof

def atoms : Form V → List V
  | blank => []
  | var p => [p]
  | juxt a b => atoms a ++ atoms b
  | cut a => atoms a

def literal (t : Bool) (a : Form V) : Form V := if t then a else cut a

/-- Derive the appropriate graph or its cut under complete literal assumptions. -/
theorem truth_lemma (a r : Form V) (ρ : V → Bool)
    (h : ∀ p ∈ atoms a, Proof r (literal (ρ p) (var p))) :
    Proof r (literal (alpha ρ a) a) := by
  induction a with
  | blank => exact .erase .hole r rfl
  | var p => exact h p (by simp [atoms])
  | cut a ih =>
    have ha := ih h
    simp only [alpha]
    cases he : alpha ρ a <;> rw [he] at ha
    · exact ha
    · exact ha.trans (.change (Reversible.doubleCut a).reverse)
  | juxt a b ih jh =>
    have ha := ih (fun p hp => h p (List.mem_append_left _ hp))
    have hb := jh (fun p hp => h p (List.mem_append_right _ hp))
    simp only [alpha]
    cases he : alpha ρ a <;> rw [he] at ha
    · cases alpha ρ b <;> exact ha.trans (Proof.fst a b).under
    · cases he' : alpha ρ b <;> rw [he'] at hb
      · exact hb.trans (Proof.snd a b).under
      · exact ha.pair hb

/-- Branch on finitely many remaining atoms. Repeated names are allowed. -/
theorem complete_aux (a b : Form V)
    (valid : ∀ ρ : V → Bool, alpha ρ a = true → alpha ρ b = true)
    (todo : List V) (r : Form V) (ρ : V → Bool) (hr : Proof r a)
    (h : ∀ p ∈ atoms a ++ atoms b, p ∉ todo → Proof r (literal (ρ p) (var p))) :
    Proof r b := by
  classical
  induction todo generalizing r ρ with
  | nil =>
    have ha := truth_lemma a r ρ (fun p hp => h p (List.mem_append_left _ hp) (by simp))
    cases he : alpha ρ a
    · rw [he] at ha
      exact (hr.contra ha).trans (.bottom b)
    · have hb := truth_lemma b r ρ (fun p hp => h p (List.mem_append_right _ hp) (by simp))
      rw [valid ρ he] at hb
      exact hb
  | cons p ps ih =>
    have branch (t : Bool) : Proof (juxt (literal t (var p)) r) b := by
      apply ih _ (Function.update ρ p t) ((Proof.snd _ _).trans hr)
      intro q hq hn
      by_cases eq : q = p
      · subst q
        rw [Function.update_self]
        exact Proof.fst _ _
      · rw [Function.update_of_ne eq]
        exact (Proof.snd _ _).trans (h q hq (by simp [eq, hn]))
    exact Proof.split (var p) (branch true) (branch false)

/-- Sound and complete for propositional entailment, with an arbitrary
alphabet. Only the atoms occurring in these two graphs are needed. -/
theorem proof_iff (a b : Form V) :
    Proof a b ↔ ∀ ρ : V → Bool, alpha ρ a = true → alpha ρ b = true := by
  constructor
  · intro h ρ ha
    have hs := h.sound ρ
    rw [ha] at hs
    exact top_unique hs
  · intro valid
    exact complete_aux a b valid (atoms a ++ atoms b) a (fun _ => false)
      (.refl _) (fun _ hp hn => (hn hp).elim)

/-- Every Alpha proof yields the reverse inequality in the primary algebra,
over any Boolean algebra and for every valuation. -/
theorem Proof.mark_order (ρ : V → A) {a b : Form V} (h : Proof a b) :
    mark ρ b ≤ mark ρ a := by
  have hs := h.sound (fun p => (ρ p)ᶜ)
  simpa only [dual, compl_compl, compl_le_compl_iff_le] using hs

/-- Two-way Alpha proofs give exact certificates for equality of open forms
in the two-valued calculus. -/
theorem mark_eq_iff (a b : Form V) :
    (∀ ρ : V → Bool, mark ρ a = mark ρ b) ↔ Proof a b ∧ Proof b a := by
  constructor
  · intro h
    have hh (ρ : V → Bool) : alpha ρ a = alpha ρ b := by rw [dual, dual, h]
    exact ⟨(proof_iff _ _).mpr fun ρ ha => (hh ρ).symm.trans ha,
      (proof_iff _ _).mpr fun ρ hb => (hh ρ).trans hb⟩
  · rintro ⟨h, k⟩ ρ
    exact le_antisymm (k.mark_order ρ) (h.mark_order ρ)

/-- Testing an equation in Bool suffices to prove it in every Boolean algebra.
This proof uses the syntactic Alpha completeness theorem above. -/
theorem mark_transfer {a b : Form V} (h : ∀ ρ : V → Bool, mark ρ a = mark ρ b)
    (σ : V → A) : mark σ a = mark σ b := by
  obtain ⟨p, q⟩ := (mark_eq_iff a b).mp h
  exact le_antisymm (q.mark_order σ) (p.mark_order σ)

end Alpha

namespace Beta
variable {P : Type u} {arity : P → ℕ} {D : Type v} {n m : ℕ}

/-- A scoped reading of Beta. There are n lines in scope. Predicate ports
use indices in this context. Repeating an index makes two ports share a
witness. A new line has index zero inside its binder. -/
inductive Graph {P : Type u} (arity : P → ℕ) : ℕ → Type u where
  | sheet {n} : Graph arity n
  | pred {n} (p : P) (ports : Fin (arity p) → Fin n) : Graph arity n
  | same {n} (i j : Fin n) : Graph arity n
  | juxt {n} (a b : Graph arity n) : Graph arity n
  | cut {n} (a : Graph arity n) : Graph arity n
  | line {n} (a : Graph arity (n+1)) : Graph arity n

open Graph
abbrev Model (arity : P → ℕ) (D : Type v) := (p : P) → (Fin (arity p) → D) → Prop

def denote (R : Model arity D) : {n : ℕ} → Graph arity n → (Fin n → D) → Prop
  | _, sheet, _ => True
  | _, pred p ports, ρ => R p (ρ ∘ ports)
  | _, same i j, ρ => ρ i = ρ j
  | _, juxt a b, ρ => denote R a ρ ∧ denote R b ρ
  | _, cut a, ρ => ¬ denote R a ρ
  | _, line a, ρ => ∃ x : D, denote R a (Fin.cons x ρ)

def allLines (a : Graph arity (n+1)) : Graph arity n := cut (line (cut a))

theorem allLines_iff (R : Model arity D) (a : Graph arity (n+1)) (ρ : Fin n → D) :
    denote R (allLines a) ρ ↔ ∀ x : D, denote R a (Fin.cons x ρ) := by
  simp [allLines, denote]

/-- Lift a relabeling under a binder, preserving the freshly introduced line. -/
def up (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := Fin.cons 0 (Fin.succ ∘ f)

def relabel : {n m : ℕ} → (Fin n → Fin m) → Graph arity n → Graph arity m
  | _, _, _, sheet => sheet
  | _, _, f, pred p ports => pred p (f ∘ ports)
  | _, _, f, same i j => same (f i) (f j)
  | _, _, f, juxt a b => juxt (relabel f a) (relabel f b)
  | _, _, f, cut a => cut (relabel f a)
  | _, _, f, line a => line (relabel (up f) a)

/-- Includes identification of two formerly distinct free lines. -/
theorem relabel_iff (R : Model arity D) (a : Graph arity n) (f : Fin n → Fin m)
    (ρ : Fin m → D) : denote R (relabel f a) ρ ↔ denote R a (ρ ∘ f) := by
  induction a generalizing m with
  | sheet | pred | same => rfl
  | juxt a b ih jh => simp only [relabel, denote, ih, jh]
  | cut a ih => simp only [relabel, denote, ih]
  | line a ih =>
    simp only [relabel, denote]
    apply exists_congr
    intro x
    rw [ih]
    have h : (Fin.cons x ρ : Fin (m+1) → D) ∘ up f = Fin.cons x (ρ ∘ f) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [h]

/-- A cut-free scope change is legal when the other conjunct is independent
of the freshly bound line. -/
theorem move_line (R : Model arity D) (a : Graph arity n) (b : Graph arity (n+1))
    (ρ : Fin n → D) :
    denote R (line (juxt (relabel Fin.succ a) b)) ρ ↔ denote R (juxt a (line b)) ρ := by
  simp only [denote, relabel_iff]
  constructor
  · rintro ⟨x, ha, hb⟩
    exact ⟨ha, ⟨x, hb⟩⟩
  · rintro ⟨ha, x, hb⟩
    exact ⟨x, ha, hb⟩

/-- Constraining a fresh line to an existing one has the same effect as
routing its ports directly to the existing line. -/
theorem identify (R : Model arity D) (a : Graph arity (n+1)) (i : Fin n) (ρ : Fin n → D) :
    denote R (line (juxt (same 0 i.succ) a)) ρ ↔
      denote R (relabel (Fin.cons i id) a) ρ := by
  rw [relabel_iff]
  have h : ρ ∘ (Fin.cons i id : Fin (n+1) → Fin n) = Fin.cons (ρ i) ρ := by
    funext j
    cases j using Fin.cases <;> rfl
  simp [denote, h]

theorem split_line (R : Model arity D) (a b : Graph arity (n+1)) (ρ : Fin n → D) :
    denote R (line (juxt a b)) ρ → denote R (juxt (line a) (line b)) ρ := by
  rintro ⟨x, ha, hb⟩
  exact ⟨⟨x, ha⟩, ⟨x, hb⟩⟩

/-- Two unary predicates on a two-element domain show that line splitting
cannot in general be reversed. -/
theorem split_strict :
    ∃ (R : Model (fun _ : Bool => 1) Bool) (a b : Graph (fun _ : Bool => 1) 1),
      denote R (juxt (line a) (line b)) Fin.elim0 ∧
      ¬ denote R (line (juxt a b)) Fin.elim0 := by
  refine ⟨fun p v => v 0 = p, pred true (fun _ => 0), pred false (fun _ => 0),
    ⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩, ?_⟩
  rintro ⟨x, (h : x = true), (k : x = false)⟩
  exact Bool.false_ne_true (k.symm.trans h)

end Beta

namespace Univalence

/-- The direct Lean analogue of the univalence condition for two types.
In Lean, every proof of X = Y is interchangeable with any other such proof. -/
def Local (X Y : Sort u) : Prop := Function.Bijective (Equiv.cast : (X = Y) → (X ≃ Y))

theorem prop_local (P Q : Prop) : Local P Q := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun e => ?_⟩
  exact ⟨propext ⟨e, e.symm⟩, Equiv.ext fun _ => Subsingleton.elim _ _⟩

/-- A positive instance with the canonical forward map. -/
def propEquiv (P Q : Prop) : (P = Q) ≃ (P ≃ Q) where
  toFun := Equiv.cast
  invFun e := propext ⟨e, e.symm⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Equiv.ext fun _ => Subsingleton.elim _ _

/-- Every nontrivial type has a nonidentity permutation, while equality
proofs in Lean admit only the identity transport around a loop. -/
theorem loop_iff (X : Type u) : Local X X ↔ Subsingleton X := by
  classical
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨p, hp⟩ := h.2 (Equiv.swap a b)
    exact Equiv.swap_eq_refl_iff.mp (hp.symm.trans (Equiv.cast_refl p))
  · intro h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨rfl, Equiv.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- The pairwise condition can hold vacuously when no equivalence exists.
For an inhabited equivalence type it forces equality and a subsingleton. -/
theorem local_iff (X Y : Type u) :
    Local X Y ↔ (Nonempty (X ≃ Y) → X = Y) ∧ (X = Y → Subsingleton X) := by
  constructor
  · intro h
    constructor
    · rintro ⟨e⟩
      exact (h.2 e).choose
    · rintro rfl
      exact (loop_iff X).mp h
  · rintro ⟨he, hs⟩
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun e => ?_⟩
    have eq := he ⟨e⟩
    subst Y
    exact ((loop_iff X).mpr (hs rfl)).2 e

theorem bool_obstruction : ¬ Local Bool Bool := by
  intro h
  exact Bool.false_ne_true ((loop_iff Bool).mp h |>.elim false true)

theorem no_global : ¬ (∀ X Y : Type, Local X Y) := fun h => bool_obstruction (h Bool Bool)

end Univalence
end CrossMath
