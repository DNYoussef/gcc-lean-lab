import Mathlib.Tactic.Choose

set_option autoImplicit false
namespace Temporal

-- A cut is a set of coordinates available locally by one decision time.
-- Agreement on a cut must determine all outputs made inside it.
variable {J P W X Y Z U A : Type}

def respects (cut : J -> P -> Prop) (f : (P -> X) -> P -> Y) :=
  forall (j : J) (x y : P -> X), (forall p, cut j p -> x p = y p) ->
    forall p, cut j p -> f x p = f y p

def wins (cut : J -> P -> Prop) (report : W -> (P -> X) -> Prop)
    (ok : W -> (P -> A) -> Prop) :=
  exists f : (P -> X) -> P -> A, respects cut f /\ forall w x, report w x -> ok w (f x)

theorem chain (cut : J -> P -> Prop) (src : W -> (P -> X) -> Prop)
    (mid : W -> (P -> Y) -> Prop) (ok : W -> (P -> A) -> Prop)
    (h : wins cut src mid) (k : wins cut mid ok) : wins cut src ok := by
  cases h; rename_i f hf
  cases k; rename_i g hg
  exact Exists.intro (fun x => g (f x))
    (And.intro (fun j x y e => hg.1 j (f x) (f y) (hf.1 j x y e))
      (fun w x hx => hg.2 w (f x) (hf.2 w x hx)))

theorem allTasks (cut : J -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (fresh : W -> (P -> Y) -> Prop) :
    (forall (B : Type) (ok : W -> (P -> B) -> Prop),
        wins cut old ok -> wins cut fresh ok) <-> wins cut fresh old := by
  constructor
  . intro h
    exact h X old (Exists.intro id
      (And.intro (fun _ _ _ e => e) (fun _ _ hx => hx)))
  . intro h B ok
    exact chain cut fresh old ok h

-- Allow different observers and clocks. Here "seen j p" means j has
-- received p and everything already available at p. A site sees itself.
def locally (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (fresh : W -> (P -> Y) -> Prop) :=
  forall j, exists h : (P -> Y) -> P -> X,
    (forall s t, (forall p, seen j p -> s p = t p) -> h s = h t) /\
    (forall w s, fresh w s -> exists x, old w x /\ forall p, seen j p -> h s p = x p)

def here (seen : P -> P -> Prop) (j : P) (report : W -> (P -> X) -> Prop)
    (task : W -> A -> Prop) :=
  exists d : (P -> X) -> A,
    (forall s t, (forall p, seen j p -> s p = t p) -> d s = d t) /\
    (forall w s, report w s -> task w (d s))

theorem localTasks (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (fresh : W -> (P -> Y) -> Prop) (self : forall j, seen j j) :
    locally seen old fresh <->
      (forall j (B : Type) (task : W -> B -> Prop), here seen j old task ->
        here seen j fresh task) := by
  classical
  constructor
  . intro k j B task win
    cases k j; rename_i h hh
    cases win; rename_i d hd
    refine Exists.intro (fun s => d (h s))
      (And.intro (fun s t e => congrArg d (hh.1 s t e)) ?_)
    intro w s hs
    cases hh.2 w s hs; rename_i x hx
    change task w (d (h s))
    rw [hd.1 _ _ hx.2]
    exact hd.2 w x hx.1
  . intro k j
    apply k j (P -> X)
      (fun w t => exists x, old w x /\ forall p, seen j p -> t p = x p)
    refine Exists.intro (fun s p => if seen j p then s p else s j) (And.intro ?_ ?_)
    . intro s t e
      funext p
      dsimp only
      split
      . exact e p (by assumption)
      . exact e j (self j)
    . intro w s hs
      refine Exists.intro s (And.intro hs ?_)
      exact fun p hp => if_pos hp

theorem globalLocal (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (fresh : W -> (P -> Y) -> Prop) (self : forall j, seen j j)
    (win : wins seen fresh old) : locally seen old fresh := by
  rw [localTasks seen old fresh self]
  intro j B task ok
  cases win; rename_i f hf
  cases ok; rename_i d hd
  exact Exists.intro (fun s => d (f s))
    (And.intro (fun s t e => hd.1 _ _ (hf.1 j s t e))
      (fun w s hs => hd.2 _ _ (hf.2 w s hs)))

-- Each site may independently give a different possible local old record.
-- A suffix outside that site's view is ignored.
def copies (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (w : W) (t : P -> P -> X) :=
  forall j, exists x, old w x /\ forall p, seen j p -> t j p = x p

theorem copiesLocal (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (self : forall j, seen j j) :
    locally seen old (copies seen old) :=
  fun j => Exists.intro (fun t => t j)
    (And.intro (fun _ _ eq => eq j (self j)) (fun _ _ ht => ht j))

theorem containsOriginal (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (w : W) (x : P -> X) (hx : old w x) : copies seen old w (fun _ => x) :=
  fun _ => Exists.intro x (And.intro hx (fun _ _ => rfl))

theorem toCopies (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (fresh : W -> (P -> Y) -> Prop)
    (prior : forall j p q, seen j p -> seen p q -> seen j q)
    (h : locally seen old fresh) : wins seen fresh (copies seen old) := by
  classical
  unfold locally at h
  choose f hf using h
  refine Exists.intro (fun s j => f j s) (And.intro ?_ ?_)
  . intro j s t e p hp
    exact (hf p).1 s t (fun q hq => e q (prior j p q hp hq))
  . exact fun w s hs j => (hf j).2 w s hs

theorem allReplacements (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (self : forall j, seen j j)
    (prior : forall j p q, seen j p -> seen p q -> seen j q) :
    (forall (Y' : Type) (fresh : W -> (P -> Y') -> Prop),
      locally seen old fresh -> wins seen fresh old) <-> wins seen (copies seen old) old := by
  constructor
  . exact fun h => h _ _ (copiesLocal seen old self)
  . intro h Y' fresh passes
    exact chain seen fresh _ old (toCopies seen old fresh prior passes) h

theorem exactArchive (point : P) (seen : P -> P -> Prop) (old : W -> (P -> X) -> Prop)
    (self : forall j, seen j j)
    (unique : forall w x y, old w x -> old w y -> x = y) :
    wins seen (copies seen old) old := by
  classical
  refine Exists.intro (fun t p => t p p) (And.intro ?_ ?_)
  . intro j s t e p hp
    exact congrFun (e p hp) p
  . intro w t ht
    cases ht point; rename_i x hx
    have eq : (fun p => t p p) = x := by
      funext p
      cases ht p; rename_i y hy
      rw [unique w x y hx.1 hy.1]
      exact hy.2 p (self p)
    change old w (fun p => t p p)
    rw [eq]
    exact hx.1

-- Two dates, possibly different alphabets at each date.
def first (o : W -> X -> Y -> Prop) (w : W) (x : X) :=
  exists y, o w x y

def separate (o : W -> X -> Y -> Prop) (n : W -> Z -> U -> Prop) :=
  (forall z, exists x, forall w, first n w z -> first o w x) /\
  (forall z u, exists x y, forall w, n w z u -> o w x y)

def online (o : W -> X -> Y -> Prop) (n : W -> Z -> U -> Prop) :=
  exists (f : Z -> X) (g : Z -> U -> Y), forall w z u, n w z u -> o w (f z) (g z u)

def stress (o : W -> X -> Y -> Prop) (w : W) (x : X) (p : Prod X Y) :=
  first o w x /\ o w p.1 p.2

-- Does one first branch handle every compatible refinement?
def ready (o : W -> X -> Y -> Prop) :=
  forall x, exists a, forall c d, exists b, forall w, first o w x -> o w c d -> o w a b

theorem onlineSeparate (o : W -> X -> Y -> Prop) (n : W -> Z -> U -> Prop)
    (h : online o n) : separate o n := by
  cases h; rename_i f hf
  cases hf; rename_i g hg
  constructor
  . intro z
    refine Exists.intro (f z) ?_
    intro w hw
    cases hw; rename_i u hu
    exact Exists.intro (g z u) (hg w z u hu)
  . exact fun z u => Exists.intro (f z) (Exists.intro (g z u) (fun w => hg w z u))

theorem stressSeparate (o : W -> X -> Y -> Prop) : separate o (stress o) := by
  constructor
  . intro x
    refine Exists.intro x ?_
    intro w hw
    cases hw; rename_i p hp
    exact hp.1
  . exact fun _ p => Exists.intro p.1 (Exists.intro p.2 (fun _ h => h.2))

theorem stressKeepsWorlds (o : W -> X -> Y -> Prop) (w : W) (x : X) :
    first (stress o) w x <-> first o w x := by
  constructor
  . intro h
    cases h; rename_i _ hp
    exact hp.1
  . intro h
    cases h; rename_i y hy
    exact Exists.intro (x,y) (And.intro (Exists.intro y hy) hy)

theorem stressReady (o : W -> X -> Y -> Prop) (h : online o (stress o)) :
    ready o := by
  cases h; rename_i f hf
  cases hf; rename_i g hg
  exact fun x => Exists.intro (f x) (fun c d => Exists.intro (g x (c,d))
    (fun w firstx endcd => hg w x (c,d) (And.intro firstx endcd)))

theorem readyOnline (o : W -> X -> Y -> Prop) (n : W -> Z -> U -> Prop)
    (h : ready o) (k : separate o n) : online o n := by
  classical
  choose early e using k.1
  choose full later l using k.2
  unfold ready at h
  choose a b hb using h
  refine Exists.intro (fun z => a (early z)) (Exists.intro
    (fun z u => b (early z) (full z u) (later z u)) ?_)
  intro w z u m
  exact hb (early z) (full z u) (later z u) w (e z w (Exists.intro u m)) (l z u w m)

theorem testAll (o : W -> X -> Y -> Prop) :
    ready o <-> (forall (Z' U' : Type) (n : W -> Z' -> U' -> Prop),
                      separate o n -> online o n) := by
  constructor
  . exact fun h _ _ n k => readyOnline o n h k
  . exact fun h => stressReady o (h X (Prod X Y) (stress o) (stressSeparate o))

theorem uniqueFirst (o : W -> X -> Y -> Prop)
    (unique : forall w a c, first o w a -> first o w c -> a = c) : ready o := by
  intro x
  refine Exists.intro x ?_
  intro c d
  refine Exists.intro d ?_
  intro w hx hc
  rw [unique w x c hx (Exists.intro d hc)]
  exact hc


theorem contracts (o : W -> X -> Y -> Prop) (n : W -> Z -> U -> Prop) :
    online o n <-> (forall (A' B' : Type) (task : W -> A' -> B' -> Prop),
                      online task o -> online task n) := by
  constructor
  . intro h A' B' task t
    cases h; rename_i f hf
    cases hf; rename_i g hg
    cases t; rename_i a ha
    cases ha; rename_i b hb
    exact Exists.intro (fun z => a (f z)) (Exists.intro
      (fun z u => b (f z) (g z u)) (fun w z u hu => hb w _ _ (hg w z u hu)))
  . intro h
    exact h X Y o (Exists.intro id (Exists.intro (fun _ y => y) (fun _ _ _ hx => hx)))

-- A world holds two bits. A free index is supplied. Its bit arrives at date two.
-- Payment requires delivering the bit of the index chosen at date one.
abbrev Bits := Bool -> Bool

def indexed (w : Bits) (i b : Bool) := b = w i
def delayed (w : Bits) (_ : Unit) (p : Prod Bool Bool) := p.2 = w p.1

theorem indexedWins : online indexed indexed :=
  Exists.intro id (Exists.intro (fun _ b => b) (fun _ _ _ h => h))

theorem indexSeparate : separate indexed delayed := by
  constructor
  . exact fun _ => Exists.intro false (fun w _ => Exists.intro (w false) rfl)
  . exact fun _ p => Exists.intro p.1 (Exists.intro p.2 (fun _ h => h))

theorem delaySeparate : separate delayed indexed := by
  constructor
  . exact fun i => Exists.intro () (fun w _ => Exists.intro (i,w i) rfl)
  . exact fun i b => Exists.intro () (Exists.intro (i,b) (fun _ h => h))

theorem delayFails : Not (online indexed delayed) := by
  intro h
  cases h; rename_i f hf
  cases hf; rename_i g hg
  let j := f ()
  let p := (!j, false)
  have same : delayed (fun b => b == j) () p := by
    change false = ((!j) == j)
    cases j <;> rfl
  have eq0 : g () p = false := hg (fun _ => false) () p rfl
  have eq1 : g () p = (j == j) := hg (fun b => b == j) () p same
  simp [eq0] at eq1

theorem failsStress : Not (ready indexed) :=
  fun h => delayFails (readyOnline indexed delayed h indexSeparate)


-- Minimal number of worlds for this failure at two dates.
theorem twoWorlds (o : Bool -> X -> Y -> Prop) : ready o := by
  classical
  by_cases same : exists c d, o false c d /\ o true c d
  . cases same; rename_i c hc
    cases hc; rename_i d hd
    intro _
    refine Exists.intro c ?_
    intro _ _
    refine Exists.intro d ?_
    intro w _ _
    cases w
    . exact hd.1
    . exact hd.2
  . intro x
    refine Exists.intro x ?_
    intro c d
    by_cases live : exists w, first o w x /\ o w c d
    . cases live; rename_i w hw
      cases hw.1; rename_i b hb
      refine Exists.intro b ?_
      intro v _ hv
      have eq : w = v := by
        cases w <;> cases v
        . rfl
        . exact False.elim (same (Exists.intro c (Exists.intro d (And.intro hw.2 hv))))
        . exact False.elim (same (Exists.intro c (Exists.intro d (And.intro hv hw.2))))
        . rfl
      rw [<- eq]
      exact hb
    . exact Exists.intro d (fun w hw hd => False.elim (live (Exists.intro w (And.intro hw hd))))

inductive State
  | left | middle | right
open State

-- Early false isolates left, early true isolates right. At date two
-- the output names whether the isolated world occurred.
def book (w : State) (choice answer : Bool) : Prop :=
  match w with
  | left => answer = !choice
  | middle => answer = false
  | right => answer = choice

def merge (w : State) (choice answer : Bool) : Prop :=
  choice = false /\ book w answer false

theorem threePass : separate book merge := by
  constructor
  . intro z
    refine Exists.intro false ?_
    intro w _
    cases w
    . exact Exists.intro true rfl
    . exact Exists.intro false rfl
    . exact Exists.intro false rfl
  . exact fun _ b => Exists.intro b (Exists.intro false (fun _ h => h.2))

theorem threeFail : Not (online book merge) := by
  intro h
  cases h; rename_i f hf
  cases hf; rename_i g hg
  have mid : forall b, g false b = false :=
    fun b => hg middle false b (And.intro rfl rfl)
  have l : g false true = !(f false) := hg left false true (And.intro rfl rfl)
  have r : g false false = f false := hg right false false (And.intro rfl rfl)
  rw [mid, <- r, mid] at l
  cases l

end Temporal
