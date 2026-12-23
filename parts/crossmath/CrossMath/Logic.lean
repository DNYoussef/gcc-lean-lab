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

For closed marks, `unique_normal` uses the two labels in [Kauffman1995], in the section
Recalling Laws of Form. For open forms, `table_correct` recursively selects between the two
restrictions of a truth table as in [Bryant1986], equation (1).

The completeness proof in [CaterinaEtAl2022], Lemma 6 and Theorem 9, eliminates signed
variables. Here `truth_lemma` follows the syntax of the graph and `proof_iff` splits on just the
atoms of the two graphs. A cut reverses order. Complementing both the variables and the result
exchanges the two Boolean readings, so proofs in both directions yield `mark_transfer`.

The joined lines on pp. 48-49 of [Roberts1973] require a shared witness. The scoped syntax here
gives semantic rules for moving or identifying lines. In `split_strict`, two predicates can have
separate witnesses without a shared one. This is a counterexample to the converse of splitting.

Axiom 2.10.3 of [HoTT2013] concerns identity types in a univalent universe. In Lean, equality is
a proposition and its proofs are interchangeable. At a type with two different elements a swap
cannot arise from such an equality loop. The exact condition for a single type appears in
`loop_iff`.

References
[Kauffman1995] L. H. Kauffman, Arithmetic in the Form, Cybernetics and Systems 26, 1995,
doi:10.1080/01969729508927486.
[Bryant1986] R. E. Bryant, Graph-Based Algorithms for Boolean Function Manipulation, IEEE
Transactions on Computers C-35, 1986, doi:10.1109/TC.1986.1676819.
[CaterinaEtAl2022] G. Caterina, R. Gangle and F. Tohme, Native diagrammatic soundness and
completeness proofs for Peirce's Existential Graphs (Alpha), Synthese 200, 471, 2022,
doi:10.1007/s11229-022-03903-8.
[Roberts1973] D. D. Roberts, The Existential Graphs of Charles S. Peirce, Mouton, 1973,
isbn:9783110226218.
[HoTT2013] The Univalent Foundations Program, Homotopy Type Theory, Univalent Foundations of
Mathematics, Institute for Advanced Study, 2013, arXiv:1308.0729.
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

/-- Complementing each variable and the final mark value gives the Alpha interpretation by De
Morgan's law. -/
theorem dual (ρ : V → A) (a : Form V) :
    alpha ρ a = (mark (fun x => (ρ x)ᶜ) a)ᶜ := by
  induction a <;> simp_all [alpha, mark, compl_sup]

/-- Under the mark interpretation, repeating a form beside itself leaves its value unchanged. -/
theorem calling (ρ : V → A) (a : Form V) : mark ρ (juxt a a) = mark ρ a := by
  simp [mark]

/-- A double cut restores the original mark value by double complementation. -/
theorem crossing (ρ : V → A) (a : Form V) : mark ρ (cut (cut a)) = mark ρ a := by
  simp [mark]

/-- A form joined with its complement has top value. Cutting it therefore gives the blank value. -/
theorem position (ρ : V → A) (a : Form V) :
    mark ρ (cut (juxt (cut a) a)) = mark ρ blank := by
  simp [mark]

/-- Transposition expresses (a ∨ c) ∧ (b ∨ c) = (a ∧ b) ∨ c. -/
theorem transposition (ρ : V → A) (a b c : Form V) :
    mark ρ (cut (juxt (cut (juxt a c)) (cut (juxt b c)))) =
    mark ρ (juxt (cut (juxt (cut a) (cut b))) c) := by
  simp only [mark, compl_sup, compl_inf, compl_compl, ← sup_inf_right]

/-- Represent conjunction by cutting the juxtaposition of the two negated forms. -/
def meet (a b : Form V) := cut (juxt (cut a) (cut b))

/-- De Morgan's law makes the constructed form evaluate to the meet of the input values. -/
theorem meet_mark (ρ : V → A) (a b : Form V) :
    mark ρ (meet a b) = mark ρ a ⊓ mark ρ b := by
  simp [meet, mark, compl_sup]

/-- Change variable labels recursively without changing cuts or the placement of siblings. -/
def rename {W : Type*} (f : V → W) : Form V → Form W
  | blank => blank
  | var x => var (f x)
  | juxt a b => juxt (rename f a) (rename f b)
  | cut a => cut (rename f a)

/-- Evaluating a renamed form is equivalent to using the renamed assignment at each original
variable. -/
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

/-- The constructed form represents its prescribed truth table because the first bit selects the
correct smaller table. -/
theorem table_correct (n : ℕ) (f : (Fin n → Bool) → Bool) (ρ : Fin n → Bool) :
    mark ρ (table n f) = f ρ := by
  -- For no variables there is just one input, so choose the constant form matching its value.
  induction n with
  | zero =>
    have h : ρ = Fin.elim0 := funext fun i => i.elim0
    subst ρ
    rw [table]
    cases f Fin.elim0 <;> rfl
  | succ n ih =>
    -- Recursively evaluate both smaller tables under the tail of the assignment.
    simp only [table, mark, meet_mark, mark_rename, ih]
    -- The head and tail reconstruct the original assignment. The head bit discards the other
    -- branch.
    have he : (Fin.cons (ρ 0) (ρ ∘ Fin.succ) : Fin (n+1) → Bool) = ρ := by
      funext i
      cases i using Fin.cases <;> rfl
    cases h : ρ 0 <;> rw [h] at he <;> simp [he]

namespace Closed
/-- A form over the empty alphabet cannot contain a variable. -/
abbrev Expr := Form Empty
/-- One empty cut is the closed representative of the marked value. -/
def one : Expr := cut blank
/-- Evaluate a closed form in the two-element algebra using the sole assignment from the empty
type. -/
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

/-- Each allowed closed derivation preserves its Boolean value, so the two representatives
cannot be identified. -/
theorem Same.sound {a b : Expr} (h : Same a b) : value a = value b := by
  -- Induct on the derivation. Equality composes and passes through complements and joins.
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | inside _ ih => exact congrArg compl ih
  | beside _ _ ih jh => exact congrArg₂ (· ⊔ ·) ih jh
  -- Blank space is the identity for joining. The two empty-mark moves preserve their computed
  -- values.
  | emptyLeft a => exact bot_sup_eq _
  | emptyRight a => exact sup_bot_eq _
  | call => rfl
  | cross => rfl

/-- Choose one empty mark for true and blank space for false. -/
def normal (b : Bool) : Expr := if b then one else blank

/-- Reduce a closed form from the inside out to the representative selected by its Boolean
value. -/
theorem normalize (a : Expr) : Same a (normal (value a)) := by
  -- The empty alphabet rules out the variable case.
  induction a with
  | blank => exact .refl _
  | var x => exact x.elim
  | cut a ih =>
    -- Normalize the contents before cutting. An inner mark cancels the outer one.
    apply Same.trans (Same.inside ih)
    change Same _ (normal !(value a))
    cases value a
    · exact .refl _
    · exact .cross
  | juxt a b ih jh =>
    -- Normalize both siblings. Delete a blank or collapse the two remaining marks.
    apply Same.trans (Same.beside ih jh)
    change Same _ (normal (value a || value b))
    cases value a <;> cases value b
    · exact .emptyLeft _
    · exact .emptyLeft _
    · exact .emptyRight _
    · exact .call

/-- Closed forms are interderivable exactly when they reduce to the same Boolean value. -/
theorem same_iff (a b : Expr) : Same a b ↔ value a = value b := by
  refine ⟨Same.sound, fun h => ?_⟩
  exact (normalize a).trans (h.symm ▸ (normalize b).symm : Same (normal (value a)) b)

/-- Every closed form has one Boolean label whose representative is derivably equal to it. -/
theorem unique_normal (a : Expr) : ∃! b : Bool, Same a (normal b) := by
  refine ⟨value a, normalize a, fun b h => ?_⟩
  exact (show b = value (normal b) by cases b <;> rfl).trans h.sound.symm

end Closed
end Form

namespace Alpha
open Form
variable {V : Type u} {A : Type v} [BooleanAlgebra A]

/-- A context records a single missing subgraph and which cuts and siblings surround it. -/
inductive Context (V : Type u) where
  | hole
  | under (c : Context V)
  | left (c : Context V) (b : Form V)
  | right (a : Form V) (c : Context V)

namespace Context

/-- Fill the missing position, rebuilding the surrounding graph in its given order. -/
def plug : Context V → Form V → Form V
  | hole, a => a
  | under c, a => cut (plug c a)
  | left c b, a => juxt (plug c a) b
  | right b c, a => juxt b (plug c a)

/-- Count enclosing cuts modulo two. A sibling leaves the parity unchanged. -/
def even : Context V → Bool
  | hole => true
  | under c => !even c
  | left c _ | right _ c => even c

/-- Filling an even context preserves semantic order. An odd number of complements reverses it. -/
theorem variance (c : Context V) (ρ : V → A) {a b : Form V}
    (h : alpha ρ a ≤ alpha ρ b) :
    if c.even then alpha ρ (c.plug a) ≤ alpha ρ (c.plug b)
    else alpha ρ (c.plug b) ≤ alpha ρ (c.plug a) := by
  -- Each cut complements the value and reverses the order, accounting for the change of
  -- parity.
  induction c with
  | hole => exact h
  | under c ih =>
    cases he : c.even <;> simp [he, even, plug, alpha, compl_le_compl_iff_le] at ih ⊢ <;> exact ih
  | left c b ih =>
    -- Juxtaposition takes a meet with the fixed sibling and is monotone in the changing
    -- argument.
    cases he : c.even <;> simp only [he, even, plug, alpha, Bool.false_eq_true,
      if_false, if_true] at ih ⊢ <;> exact inf_le_inf_right _ ih
  | right a c ih =>
    cases he : c.even <;> simp only [he, even, plug, alpha, Bool.false_eq_true,
      if_false, if_true] at ih ⊢ <;> exact inf_le_inf_left _ ih

/-- If two graphs agree wherever p holds, this agreement survives any context. -/
theorem relative (c : Context V) (ρ : V → A) (p : A) {a b : Form V}
    (h : p ⊓ alpha ρ a = p ⊓ alpha ρ b) :
    p ⊓ alpha ρ (c.plug a) = p ⊓ alpha ρ (c.plug b) := by
  -- Push the outer assumption through the context by induction.
  induction c with
  | hole => exact h
  | under c ih =>
    -- Under p the complement of the restriction to p agrees with the complement of the
    -- unrestricted value.
    have aux (x : A) : p ⊓ (p ⊓ x)ᶜ = p ⊓ xᶜ := by
      rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
    simp only [plug, alpha]
    rw [← aux, ih, aux]
  -- For siblings reassociate the meets so that the induction hypothesis applies.
  | left c b ih => simp only [plug, alpha, ← inf_assoc, ih]
  | right a c ih =>
    simp only [plug, alpha]
    rw [inf_left_comm, ih, inf_left_comm]

/-- Unconditional equality inside a context follows by taking the outer assumption to be the top
value. -/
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

/-- Reversible moves preserve Alpha values in every Boolean algebra, including iteration under
an outer assumption. -/
theorem Reversible.sound (ρ : V → A) {a b : Form V} (h : Reversible a b) :
    alpha ρ a = alpha ρ b := by
  -- Double cuts cancel. To justify iteration compare the two interiors under the repeated
  -- assumption.
  induction h with
  | doubleCut => exact compl_compl _
  | iterate p a c =>
    apply c.relative ρ (alpha ρ p) (a := a) (b := juxt p a)
    simp [alpha]
  -- The structural moves use commutativity, associativity and the identity law for meet.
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

/-- Each forward rule respects the order of Alpha values because insertion and erasure use the
correct cut parity. -/
theorem Proof.sound (ρ : V → A) {a b : Form V} (h : Proof a b) : alpha ρ a ≤ alpha ρ b := by
  -- Equality gives an inequality in either direction. A blank graph has the greatest value.
  induction h with
  | refl => exact le_rfl
  | change h => exact (h.sound ρ).le
  | erase c a he =>
    -- Context parity preserves the comparison for erasure and reverses it for insertion.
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

/-- Putting a proof under a cut reverses it. Erasure and insertion exchange roles. -/
theorem under (h : Proof a b) : Proof (cut b) (cut a) := by
  -- Reverse each move and the order of composition. One extra cut flips the parity test.
  induction h with
  | refl => exact .refl _
  | change h => exact .change (.place (.under .hole) h.reverse)
  | erase c a he => exact .insert (.under c) a (by simp [Context.even, he])
  | insert c a he => exact .erase (.under c) a (by simp [Context.even, he])
  | trans _ _ ih jh => exact jh.trans ih

/-- Appending a fixed sibling preserves a proof since it leaves the depth of every move
unchanged. -/
theorem beside (h : Proof a b) (d : Form V) : Proof (juxt a d) (juxt b d) := by
  -- Extend each context on the right. The original parity tests still apply.
  induction h with
  | refl => exact .refl _
  | change h => exact .change (.place (.left .hole d) h)
  | erase c a he => exact .erase (.left c d) a he
  | insert c a he => exact .insert (.left c d) a he
  | trans _ _ ih jh => exact ih.trans jh

/-- Erase the right graph in an even area and remove the remaining blank. -/
theorem fst (a b : Form V) : Proof (juxt a b) a :=
  (erase (.right a .hole) b rfl).trans (.change (.sheet a))

/-- Swap the graphs to derive the second by the same erasure. -/
theorem snd (a b : Form V) : Proof (juxt a b) b :=
  (change (.swap a b)).trans (fst b a)

/-- Two consequences of one assumption can be joined by duplicating that assumption and acting
on each copy. -/
theorem pair (h : Proof d a) (k : Proof d b) : Proof d (juxt a b) := by
  -- Add blank space, copy the premise into it by iteration, then remove the blank.
  have dup : Proof d (juxt d d) :=
    (change (Reversible.sheet d).reverse).trans
      ((change (Reversible.iterate d blank .hole)).trans
        (.change (.place (.right d .hole) (.sheet d))))
  -- Apply one proof to each copy, exchanging the siblings to put them in the required order.
  exact dup.trans ((h.beside d).trans ((change (.swap a d)).trans
    ((k.beside a).trans (.change (.swap b a)))))

/-- From the empty cut derive any graph by insertion under the cut and double-cut elimination. -/
theorem bottom (a : Form V) : Proof (cut blank) a :=
  (insert (.under .hole) (cut a) rfl).trans (.change (.doubleCut a))

/-- Deiteration removes the repeated antecedent from the inner area. -/
theorem remove (h : Proof d a) (k : Proof d (cut (juxt a b))) : Proof d (cut b) :=
  (h.pair k).trans ((change (Reversible.iterate a b (.under .hole)).reverse).trans (snd _ _))

/-- A graph and its cut together yield the empty cut by removing their shared occurrence. -/
theorem contra (h : Proof d a) (k : Proof d (cut a)) : Proof d (cut blank) :=
  h.remove (k.trans (under (change (.sheet a))))

/-- A contradiction from the premise and the negated conclusion allows the conclusion to be
derived. -/
theorem discharge (h : Proof (juxt a (cut b)) (cut blank)) : Proof a b := by
  -- Reverse the contradiction proof under a cut to negate the offending conjunction.
  have k : Proof a (cut (juxt a (cut b))) :=
    (erase .hole a rfl).trans ((change (Reversible.doubleCut blank).reverse).trans h.under)
  -- Remove the known premise and cancel the two remaining cuts around the conclusion.
  exact ((refl a).remove k).trans (.change (.doubleCut b))

/-- If a conclusion follows with either sign of an extra assumption, it follows without that
assumption. -/
theorem split (p : Form V) (h : Proof (juxt p a) b) (k : Proof (juxt (cut p) a) b) :
    Proof a b := by
  -- Assume the premise and the cut of the conclusion. It suffices to reach a contradiction.
  apply discharge
  have ha := fst a (cut b)
  have hb := snd a (cut b)
  -- Under these assumptions the positive branch would contradict the cut of the conclusion.
  have hp : Proof (juxt a (cut b)) (cut p) := by
    apply discharge
    have ht := fst (juxt a (cut b)) (cut (cut p))
    have hp' := (snd (juxt a (cut b)) (cut (cut p))).trans (change (.doubleCut p))
    exact ((hp'.pair (ht.trans ha)).trans h).contra (ht.trans hb)
  -- The resulting negative assumption enables the other branch, giving the same contradiction.
  exact ((hp.pair ha).trans k).contra hb

end Proof

/-- Collect every variable occurrence in a finite list. Repetitions need no special treatment. -/
def atoms : Form V → List V
  | blank => []
  | var p => [p]
  | juxt a b => atoms a ++ atoms b
  | cut a => atoms a

/-- Select a graph for a true value and its cut for a false value. -/
def literal (t : Bool) (a : Form V) : Form V := if t then a else cut a

/-- Derive the appropriate graph or its cut under complete literal assumptions. -/
theorem truth_lemma (a r : Form V) (ρ : V → Bool)
    (h : ∀ p ∈ atoms a, Proof r (literal (ρ p) (var p))) :
    Proof r (literal (alpha ρ a) a) := by
  -- The blank is always true. At a variable the hypothesis supplies the required sign.
  induction a with
  | blank => exact .erase .hole r rfl
  | var p => exact h p (by simp [atoms])
  | cut a ih =>
    -- A cut flips the sign. Depending on the inner value, keep the derived cut or introduce two
    -- cuts.
    have ha := ih h
    simp only [alpha]
    cases he : alpha ρ a <;> rw [he] at ha
    · exact ha
    · exact ha.trans (.change (Reversible.doubleCut a).reverse)
  | juxt a b ih jh =>
    -- Restrict the available assumptions to each child's list of atoms.
    have ha := ih (fun p hp => h p (List.mem_append_left _ hp))
    have hb := jh (fun p hp => h p (List.mem_append_right _ hp))
    simp only [alpha]
    -- One false conjunct refutes the pair by reversing a projection. Two true conjuncts can be
    -- paired.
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
  -- Induct on the remaining list while allowing the premise and assignment to change.
  induction todo generalizing r ρ with
  | nil =>
    -- With all variables fixed a false antecedent contradicts the premise already proved.
    have ha := truth_lemma a r ρ (fun p hp => h p (List.mem_append_left _ hp) (by simp))
    cases he : alpha ρ a
    · rw [he] at ha
      exact (hr.contra ha).trans (.bottom b)
    -- A true antecedent forces a true conclusion by semantic validity, so the signed proof
    -- suffices.
    · have hb := truth_lemma b r ρ (fun p hp => h p (List.mem_append_right _ hp) (by simp))
      rw [valid ρ he] at hb
      exact hb
  | cons p ps ih =>
    -- Extend the premise with one signed variable and update the assignment for that variable.
    have branch (t : Bool) : Proof (juxt (literal t (var p)) r) b := by
      apply ih _ (Function.update ρ p t) ((Proof.snd _ _).trans hr)
      intro q hq hn
      -- The selected variable comes from the added premise. Other assigned variables keep their
      -- proofs.
      by_cases eq : q = p
      · subst q
        rw [Function.update_self]
        exact Proof.fst _ _
      · rw [Function.update_of_ne eq]
        exact (Proof.snd _ _).trans (h q hq (by simp [eq, hn]))
    -- Discharge the two signs using the derived rule for a case split.
    exact Proof.split (var p) (branch true) (branch false)

/-- Sound and complete for propositional entailment, with an arbitrary
alphabet. Only the atoms occurring in these two graphs are needed. -/
theorem proof_iff (a b : Form V) :
    Proof a b ↔ ∀ ρ : V → Bool, alpha ρ a = true → alpha ρ b = true := by
  constructor
  · intro h ρ ha
    -- If the premise is true, soundness forces the conclusion to have the greatest Boolean
    -- value.
    have hs := h.sound ρ
    rw [ha] at hs
    exact top_unique hs
  · intro valid
    -- Begin with every occurring variable still to be decided, so no signed assumptions are
    -- needed.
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
    -- Duality turns equality of mark values into two semantic entailments. Completeness supplies
    -- both proofs.
    have hh (ρ : V → Bool) : alpha ρ a = alpha ρ b := by rw [dual, dual, h]
    exact ⟨(proof_iff _ _).mpr fun ρ ha => (hh ρ).symm.trans ha,
      (proof_iff _ _).mpr fun ρ hb => (hh ρ).trans hb⟩
  · rintro ⟨h, k⟩ ρ
    -- The two proofs give opposite inequalities in the mark interpretation.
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
/-- A model interprets each predicate as a proposition about a tuple of the specified arity. -/
abbrev Model (arity : P → ℕ) (D : Type v) := (p : P) → (Fin (arity p) → D) → Prop

/-- Interpret the graph in an environment of current line values. A line introduces an
existential witness at index zero. -/
def denote (R : Model arity D) : {n : ℕ} → Graph arity n → (Fin n → D) → Prop
  | _, sheet, _ => True
  | _, pred p ports, ρ => R p (ρ ∘ ports)
  | _, same i j, ρ => ρ i = ρ j
  | _, juxt a b, ρ => denote R a ρ ∧ denote R b ρ
  | _, cut a, ρ => ¬ denote R a ρ
  | _, line a, ρ => ∃ x : D, denote R a (Fin.cons x ρ)

/-- Express a universal line by negating the existence of a counterexample. -/
def allLines (a : Graph arity (n+1)) : Graph arity n := cut (line (cut a))

/-- Under the graph interpretation the derived binder asserts its body for every possible
witness. -/
theorem allLines_iff (R : Model arity D) (a : Graph arity (n+1)) (ρ : Fin n → D) :
    denote R (allLines a) ρ ↔ ∀ x : D, denote R a (Fin.cons x ρ) := by
  simp [allLines, denote]

/-- Lift a relabeling under a binder, preserving the freshly introduced line. -/
def up (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := Fin.cons 0 (Fin.succ ∘ f)

/-- Remap free indices, lifting the map under each binder so the fresh line stays in scope. -/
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
  -- Relabeling commutes immediately with the unbound cases and with each logical connective.
  induction a generalizing m with
  | sheet | pred | same => rfl
  | juxt a b ih jh => simp only [relabel, denote, ih, jh]
  | cut a ih => simp only [relabel, denote, ih]
  | line a ih =>
    -- Under a line compare both sides for the same possible witness.
    simp only [relabel, denote]
    apply exists_congr
    intro x
    rw [ih]
    -- Fix zero and send the successor of an old index to the successor of its relabeled value.
    have h : (Fin.cons x ρ : Fin (m+1) → D) ∘ up f = Fin.cons x (ρ ∘ f) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [h]

/-- A cut-free scope change is legal when the other conjunct is independent
of the freshly bound line. -/
theorem move_line (R : Model arity D) (a : Graph arity n) (b : Graph arity (n+1))
    (ρ : Fin n → D) :
    denote R (line (juxt (relabel Fin.succ a) b)) ρ ↔ denote R (juxt a (line b)) ρ := by
  -- A lifted copy of the first conjunct ignores the fresh witness. Reuse it in both
  -- directions.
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
  -- Substitution at index zero extends the environment by precisely the already assigned
  -- value.
  rw [relabel_iff]
  have h : ρ ∘ (Fin.cons i id : Fin (n+1) → Fin n) = Fin.cons (ρ i) ρ := by
    funext j
    cases j using Fin.cases <;> rfl
  simp [denote, h]

/-- A single joint witness serves separately for each conjunct, allowing a shared line to be
split. -/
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
  -- Use one predicate requiring true and one requiring false, each with a separate witness.
  refine ⟨fun p v => v 0 = p, pred true (fun _ => 0), pred false (fun _ => 0),
    ⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩, ?_⟩
  rintro ⟨x, (h : x = true), (k : x = false)⟩
  -- A shared witness would identify the two Boolean values.
  exact Bool.false_ne_true (k.symm.trans h)

end Beta

namespace Univalence

/-- The direct Lean analogue of the univalence condition for two types.
In Lean, every proof of X = Y is interchangeable with any other such proof. -/
def Local (X Y : Sort u) : Prop := Function.Bijective (Equiv.cast : (X = Y) → (X ≃ Y))

/-- For propositions, extensionality supplies equality and proof irrelevance makes every
resulting transport agree. -/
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
  -- Necessity follows by testing the permutation that exchanges any given pair of elements.
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    -- Any equality proof from the type to itself transports as the identity, forcing the swap to
    -- be trivial.
    obtain ⟨p, hp⟩ := h.2 (Equiv.swap a b)
    exact Equiv.swap_eq_refl_iff.mp (hp.symm.trans (Equiv.cast_refl p))
  · intro h
    -- If all elements agree, every permutation agrees with identity transport by function
    -- extensionality.
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨rfl, Equiv.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- The pairwise condition can hold vacuously when no equivalence exists.
For an inhabited equivalence type it forces equality and a subsingleton. -/
theorem local_iff (X Y : Type u) :
    Local X Y ↔ (Nonempty (X ≃ Y) → X = Y) ∧ (X = Y → Subsingleton X) := by
  constructor
  -- Surjectivity sends each equivalence back to an equality. At equal types use the loop
  -- criterion.
  · intro h
    constructor
    · rintro ⟨e⟩
      exact (h.2 e).choose
    · rintro rfl
      exact (loop_iff X).mp h
  · rintro ⟨he, hs⟩
    -- Equality proofs already form a subsingleton. For surjectivity a given equivalence lets us
    -- identify the types.
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun e => ?_⟩
    have eq := he ⟨e⟩
    subst Y
    exact ((loop_iff X).mpr (hs rfl)).2 e

/-- Swapping the Boolean values cannot be an equality transport because false and true differ. -/
theorem bool_obstruction : ¬ Local Bool Bool := by
  intro h
  exact Bool.false_ne_true ((loop_iff Bool).mp h |>.elim false true)

/-- A condition required for all pairs of small types would in particular hold for the Boolean
pair. -/
theorem no_global : ¬ (∀ X Y : Type, Local X Y) := fun h => bool_obstruction (h Bool Bool)

end Univalence
end CrossMath
