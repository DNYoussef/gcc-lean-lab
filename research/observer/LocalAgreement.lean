import GlobalRecovery

/-! A local record leaves a choice of label at each site. Each directed
overlap transports a proposed label to the next site. Multiple overlaps
and distinct label types at different sites are allowed. -/
set_option autoImplicit false
namespace Observer.LocalAgreement

variable {I : Type} {A : I -> Type} {E : I -> I -> Type} {o i j : I}
variable (T : forall (a b : I), E a b -> A a -> A b)

inductive Route (G : I -> I -> Type) : I -> I -> Type where
  | stay (a : I) : Route G a a
  | edge {a b : I} (e : G a b) : Route G a b
  | join {a b c : I} (p : Route G a b) (q : Route G b c) : Route G a c

def move : {a b : I} -> Route E a b -> A a -> A b
  | _, _, .stay _ => id
  | _, _, .edge e => T _ _ e
  | _, _, .join p q => fun x => move p x |> move q

def Consistent (s : forall a, A a) :=
  forall {a b : I} (e : E a b), T _ _ e (s a) = s b

def Fixed (x : A o) := forall p : Route E o o, move T p x = x

theorem along {s : forall a, A a} (h : Consistent T s) (p : Route E i j) :
    move T p (s i) = s j := by
  induction p with
  | stay => rfl
  | edge e => exact h e
  | join p q hp hq => exact (congrArg (move T q) hp).trans hq

/-- Choose one route out and one route back per site. Only the selected
return transports need be injective. They need not invert the outward maps. -/
structure Routes (root : I) where
  outward : forall a, Route E root a
  back : forall a, Route E a root
  cancel : forall a, Function.Injective (move T (back a))

variable {T} (r : Routes T o)

def extend (x : A o) (a : I) : A a := move T (r.outward a) x

theorem determined {s : forall a, A a} (h : Consistent T s) :
    extend r (s o) = s := by
  funext a
  exact along T h (r.outward a)

/-- One round trip per site and one detour per edge suffice. -/
def Checks (x : A o) :=
  (forall a, move T (r.back a) (extend r x a) = x) /\
  (forall {a b : I} (e : E a b), move T (r.back b) (T _ _ e (extend r x a)) = x)

theorem fixed_checks (x : A o) (h : Fixed T x) : Checks r x := by
  constructor
  . exact fun a => h (.join (r.outward a) (r.back a))
  . exact fun {a b} e => h (.join (r.outward a) (.join (.edge e) (r.back b)))

theorem checks_extend (x : A o) (h : Checks r x) :
    Consistent T (extend r x) /\ extend r x o = x := by
  have ok : Consistent T (extend r x) := by
    intro a b e
    exact r.cancel b ((h.2 e).trans (h.1 b).symm)
  exact And.intro ok ((along T ok (r.back o)).symm.trans (h.1 o))

theorem fixed_iff_checks (x : A o) : Fixed T x <-> Checks r x := by
  refine Iff.intro (fixed_checks r x) ?_
  intro h p
  cases checks_extend r x h
  rename_i ok eq
  rw [<- eq]
  exact along T ok p


include r in
/-- Existence and uniqueness with a specified anchor. -/
theorem extends_iff (x : A o) : Fixed T x <->
    ExistsUnique fun s => Consistent T s /\ s o = x := by
  constructor
  . intro h
    refine Exists.intro (extend r x) (And.intro (checks_extend r x (fixed_checks r x h)) ?_)
    intro s hs
    rw [<- hs.2]
    exact (determined r hs.1).symm
  intro h p
  cases h
  rename_i s hs
  rw [<- hs.1.2]
  exact along T hs.1.1 p

/-- A noisy readout of the anchor recovers the full assignment precisely
when no readout confuses two labels that pass the loop tests. -/
theorem recovers_iff {R : Type} [Nonempty (forall a, A a)] (can : A o -> R -> Prop) :
    Recovery.Recovers (fun s y => Consistent T s /\ can (s o) y) id <->
    forall y x z, Checks r x -> Checks r z -> can x y -> can z y -> x = z := by
  rw [Recovery.unique_iff]
  constructor
  . intro h y x z hx hz hxy hzy
    have ex := checks_extend r x hx
    have ez := checks_extend r z hz
    have eq : extend r x = extend r z :=
      h y (extend r x) (extend r z)
        (And.intro ex.1 (by rwa [ex.2]))
        (And.intro ez.1 (by rwa [ez.2]))
    exact ex.2.symm.trans ((congrFun eq o).trans ez.2)
  intro h y s t hs ht
  have eq := h y (s o) (t o)
    (fixed_checks r _ (fun p => along T hs.1 p))
    (fixed_checks r _ (fun p => along T ht.1 p)) hs.2 ht.2
  exact (determined r hs.1).symm.trans ((congrArg (extend r) eq).trans (determined r ht.1))

inductive Site where
  | a | b | c

inductive Link : Site -> Site -> Type where
  | ab : Link .a .b
  | bc : Link .b .c
  | ca : Link .c .a

def twist (u v : Site) (e : Link u v) : Bool -> Bool :=
  match e with
  | .ab => id
  | .bc => id
  | .ca => Bool.not

theorem triangle : (forall {u v : Site} (e : Link u v), Function.Bijective (twist u v e)) /\
    Not (Exists fun s => Consistent (A := fun _ => Bool) twist s) := by
  constructor
  . intro u v e
    cases e <;> apply Function.Involutive.bijective <;> intro x <;> cases x <;> rfl
  intro h
  cases h
  rename_i s hs
  have bad : Bool.not (s .a) = s .a :=
    along (A := fun _ => Bool) twist hs (.join (.edge .ab) (.join (.edge .bc) (.edge .ca)))
  cases hx : s .a <;> rw [hx] at bad <;> contradiction

/-- With no twist, both constant assignments survive. A blank readout
cannot distinguish them, although every overlap is reversible. -/
theorem flat_ambiguous :
    Not (Recovery.Recovers (fun (s : Site -> Bool) (_ : Unit) =>
      Consistent (E := Link) (A := fun _ => Bool) (fun _ _ _ => id) s) id) := by
  rw [Recovery.unique_iff]
  intro h
  have eq := h () (fun _ => true) (fun _ => false)
    (fun _ => rfl) (fun _ => rfl)
  have bad : true = false := congrFun eq .a
  contradiction

end Observer.LocalAgreement
