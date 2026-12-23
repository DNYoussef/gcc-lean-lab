import Discovery.Green

/-! What scalar energy readings reveal on a finite labelled network.
A single excitation uses unit potential at one vertex, zero elsewhere.
A pair uses opposite unit potentials. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Geometry
open Discovery.Green Discovery.Entropy
variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : I -> I -> Real}

def solo (A : I -> I -> Real) (i : I) := form A (delta i) (delta i)
def pair (A : I -> I -> Real) (i j : I) :=
  form A (delta i - delta j) (delta i - delta j)

private theorem single (h : forall i j, A i j = A j i) (i : I) :
    solo A i = lap A (delta i) i := by
  rw [solo,parts h]
  simp [delta,ite_mul]

private theorem cross (i j : I) (ne : Ne i j) : lap A (delta j) i = -A i j := by
  simp [lap,delta,Ne.symm ne, mul_ite]

theorem recover (h : forall i j, A i j = A j i) (i j : I) (ne : Ne i j) :
    (pair A i j - solo A i - solo A j)/2 = A i j := by
  rw [pair,parts h,single h,single h]
  have s (f : I -> Real) :
      Finset.univ.sum (fun k => (delta i - delta j) k * f k) = f i - f j := by
    simp [Pi.sub_apply,sub_mul,delta,ite_mul,Finset.sum_sub_distrib]
  rw [s, show delta i - delta j = (fun k => delta i k - delta j k) from rfl,lap_sub,lap_sub,cross i j ne,cross j i (Ne.symm ne),h j i]
  ring

def agrees (A B : I -> I -> Real) :=
  (forall i, solo A i = solo B i) /\ (forall i j, pair A i j = pair B i j)

theorem reconstruction (ha : forall i j, A i j = A j i)
    (hb : forall i j, B i j = B j i) (za : forall i, A i i = 0)
    (zb : forall i, B i i = 0) : agrees A B <-> A = B := by
  constructor
  . intro e
    funext i j
    by_cases n : i = j
    . subst j
      rw [za,zb]
    . rw [<- recover ha i j n, <- recover hb i j n,e.1,e.1,e.2]
  . intro e
    subst B
    exact And.intro (fun _ => rfl) (fun _ _ => rfl)

/-- Only use the supremum as a physical resistance where resistance_spec
applies. Equality of networks already implies equality of these functions. -/
theorem resistance_table (ha : forall i j, A i j = A j i)
    (hb : forall i j, B i j = B j i) (za : forall i, A i i = 0)
    (zb : forall i, B i i = 0) (e : agrees A B) :
    resistance Prod.fst Prod.snd (weight A) = resistance Prod.fst Prod.snd (weight B) := by
  rw [(reconstruction ha hb za zb).mp e]

/-- Two complete four-vertex networks, one uniform and one with two
strong disjoint edges. -/
def uniform (i j : Fin 4) : Real := if i = j then 0 else 1
def uneven (i j : Fin 4) : Real :=
  if i = j then 0 else if i.val+j.val = 3 then 2 else 1/2

theorem blind :
    (forall i, solo uniform i = solo uneven i) /\
    Ne (pair uniform 0 3) (pair uneven 0 3) /\
    Not (Exists fun f : Equiv.Perm (Fin 4) => forall i j, uniform (f i) (f j) = uneven i j) := by
  have h (i j : Fin 4) : uniform i j = uniform j i := by simp [uniform,eq_comm]
  have g (i j : Fin 4) : uneven i j = uneven j i := by simp [uneven,eq_comm,add_comm]
  have equal (i : Fin 4) : solo uniform i = solo uneven i := by
    rw [single h,single g]
    simp only [lap,delta,uniform,uneven,Fin.sum_univ_four,Fin.ext_iff]
    fin_cases i <;> norm_num
  refine And.intro equal (And.intro ?_ ?_)
  . intro same
    have n : Ne (0 : Fin 4) 3 := by decide
    have z := recover h 0 3 n
    rw [same,equal,equal,recover g 0 3 n] at z
    norm_num [uneven,uniform,Fin.ext_iff] at z
  . intro ex
    cases ex
    rename_i f hf
    have z := hf 0 3
    norm_num [uniform,uneven, show Ne (0:Fin 4) 3 by decide] at z

/-- A well-founded adaptive tree for a fixed, repeatable experiment.
Each run uses finitely many queries. There need not be a common bound.
A test does not change the unknown state in this model. -/
inductive Test (Q Y : Type) where
  | answer : Y -> Test Q Y
  | ask : Q -> (Y -> Test Q Y) -> Test Q Y

def run {Q Y : Type} (read : Q -> Y) : Test Q Y -> Y
  | .answer y => y
  | .ask q rest => run read (rest (read q))

theorem adaptive_iff {Q Y : Type} (f g : Q -> Y) :
    (forall t, run f t = run g t) <-> f = g := by
  constructor
  . intro h
    funext q
    exact h (.ask q Test.answer)
  . intro h
    rw [h]
    exact fun _ => rfl

theorem solo_limit : forall t, run (solo uniform) t = run (solo uneven) t :=
  (adaptive_iff ..).mpr (funext blind.1)

end Observer.Geometry

#print axioms Observer.Geometry.recover
#print axioms Observer.Geometry.reconstruction
#print axioms Observer.Geometry.resistance_table
#print axioms Observer.Geometry.blind
#print axioms Observer.Geometry.adaptive_iff
#print axioms Observer.Geometry.solo_limit
