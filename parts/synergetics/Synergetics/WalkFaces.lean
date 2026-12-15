import Synergetics.WalkRays

/-! # Reachable crystal faces in the original coordinate frame

The three coordinates are sorted only at the start. Heights are measured
as slack in whole steps, so first exit occurs one round after the slack.
-/
set_option autoImplicit false
namespace Synergetics.FCC.History

def Shape (m : Nat) (a b c h : Int) : Prop :=
  0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ 2*(m:Int) ∧ 0 ≤ h ∧
  2*h = 3*(m:Int) - a - b - c

def Z (p : Point) : Int := p.2.2

def box (m : Nat) (a b c h : Int) : Window := fun p =>
  H p ≤ 2*h ∧ J p ≤ 2*(h+c) ∧ K p ≤ 2*(h+b) ∧ L p ≤ 2*(h+b+c) ∧
  -L p ≤ 2*(h+a) ∧ X p ≤ 2*(m:Int)-a ∧ Y p ≤ 2*(m:Int)-b ∧ Z p ≤ 2*(m:Int)-c

def Limits (n : Nat) (p : Point) : Prop :=
  H p ≤ 2*(n:Int) ∧ J p ≤ 2*(n:Int) ∧ K p ≤ 2*(n:Int) ∧ L p ≤ 2*(n:Int) ∧
  -L p ≤ 2*(n:Int) ∧ X p ≤ (n:Int) ∧ Y p ≤ (n:Int) ∧ Z p ≤ (n:Int)

variable {m n : Nat} {a b c h x y z g : Int} {p : Point}

theorem limits (hp : Reach n p) : Limits n p := by
  simp only [Reach,Limits,H,J,K,L,X,Y,Z] at *
  omega

private theorem abs_bound (x y z r : Int) :
    (x.natAbs:Int)+y.natAbs+z.natAbs ≤ r ↔
      x+y+z ≤ r ∧ x+y-z ≤ r ∧ x-y+z ≤ r ∧ x-y-z ≤ r ∧
      -(x+y+z) ≤ r ∧ -(x+y-z) ≤ r ∧ -(x-y+z) ≤ r ∧ -(x-y-z) ≤ r := by
  omega

private theorem inside_iff (m : Nat) (p : Point) :
    Inside m p ↔
    ((X p).natAbs ≤ 2*m ∧ (Y p).natAbs ≤ 2*m ∧ (Z p).natAbs ≤ 2*m) ∧
    (H p ≤ 3*(m:Int) ∧ J p ≤ 3*(m:Int) ∧ K p ≤ 3*(m:Int) ∧ L p ≤ 3*(m:Int) ∧
      -H p ≤ 3*(m:Int) ∧ -J p ≤ 3*(m:Int) ∧ -K p ≤ 3*(m:Int) ∧ -L p ≤ 3*(m:Int)) ∧
    H p % 2 = (m:Int) % 2 := by
  simp only [Inside,peak,mass,Nat.max_le,X,Y,Z,H,J,K,L,← abs_bound]
  omega

theorem atSite_box (hs : Shape m a b c h) (hn : n ≤ depth m) (hp : Reach n p) :
    atSite m (a,b,c) p ↔ box m a b c h p := by
  have neg : -(H p) ≤ 2*(n:Int) ∧ -(J p) ≤ 2*(n:Int) ∧ -(K p) ≤ 2*(n:Int) := by
    simp only [H,J,K,Reach] at hp ⊢
    omega
  simp only [atSite,inside_iff,box,shift,X,Y,Z,H,J,K,L,Shape,depth,Reach] at *
  omega

theorem walk_box (hs : Shape m a b c h) (hn : n ≤ depth m) :
    walks m n (a,b,c) = stay n (box m a b c h) :=
  (stay_atSite m n (a,b,c)).symm.trans (stay_congr fun _ hp => atSite_box hs hn hp)

def Fits (m n : Nat) (a b c h x y z g : Int) : Prop :=
  (h ≤ g ∨ (n:Int) ≤ g) ∧
  (h+c ≤ g+z ∨ (n:Int) ≤ g+z) ∧
  (h+b ≤ g+y ∨ (n:Int) ≤ g+y) ∧
  (h+b+c ≤ g+y+z ∨ (n:Int) ≤ g+y+z) ∧
  (h+a ≤ g+x ∨ (n:Int) ≤ g+x) ∧
  (x ≤ a ∨ (n:Int) ≤ 2*(m:Int)-x) ∧
  (y ≤ b ∨ (n:Int) ≤ 2*(m:Int)-y) ∧
  (z ≤ c ∨ (n:Int) ≤ 2*(m:Int)-z)

theorem fits_imp (hf : Fits m n a b c h x y z g) (hp : Reach n p) :
    box m a b c h p → box m x y z g p := by
  have hl := limits hp
  unfold Limits at hl
  unfold Fits at hf
  unfold box
  omega

def Match (m n : Nat) (a b c h x y z g : Int) : Prop :=
  Fits m n a b c h x y z g ∧ Fits m n x y z g a b c h

def Distinguish (m : Nat) (a b c x y z : Int) : Prop :=
  ∃ t, (t ≤ depth m ∧ ((a+b+c ≠ x+y+z ∨ c ≠ z) →
        2*(t:Int)+a ≤ 3*(m:Int)+2 ∧ 2*(t:Int)+x ≤ 3*(m:Int)+2)) ∧ walks m t (a,b,c) ≠ walks m t (x,y,z) ∧
     (t ≤ 2 ∨ ∀ r, Reach (t/2) r → (Inside m (shift (a,b,c) r) ↔ Inside m (shift (x,y,z) r)))

theorem Distinguish.symm (d : Distinguish m a b c x y z) : Distinguish m x y z a b c := by
  obtain ⟨t,ht,ne,hc⟩ := d
  exact ⟨t,⟨ht.1,fun h => (ht.2 (by omega)).symm⟩,Ne.symm ne,hc.imp_right (fun u r hr => (u r hr).symm)⟩

theorem distinguish_at (sa : Shape m a b c h) (sb : Shape m x y z g)
    (hn : (n ≤ depth m ∧ ((a+b+c ≠ x+y+z ∨ c ≠ z) →
        2*(n:Int)+a ≤ 3*(m:Int)+2 ∧ 2*(n:Int)+x ≤ 3*(m:Int)+2))) (agree : 2 < n → Match m (n/2) a b c h x y z g)
    (ne : stay n (box m a b c h) ≠ stay n (box m x y z g)) :
    Distinguish m a b c x y z := by
  refine ⟨n, hn, ?_, ?_⟩
  · rw [walk_box sa hn.1,walk_box sb hn.1]
    exact ne
  · by_cases hsmall : n ≤ 2
    · exact .inl hsmall
    right
    intro p hp
    have u : n/2 ≤ depth m := by omega
    have v := agree (by omega)
    exact (atSite_box sa u hp).trans (Iff.trans
      ⟨fits_imp v.1 hp,fits_imp v.2 hp⟩ (atSite_box sb u hp).symm)

theorem distinguish_ray (sa : Shape m a b c h) (sb : Shape m x y z g)
    (hn : (n ≤ depth m ∧ ((a+b+c ≠ x+y+z ∨ c ≠ z) →
        2*(n:Int)+a ≤ 3*(m:Int)+2 ∧ 2*(n:Int)+x ≤ 3*(m:Int)+2))) (agree : Match m (n/2) a b c h x y z g)
    (fits : Fits m n a b c h x y z g) (d : Point) (hd : d ∈ moves)
    (fail : ¬ box m a b c h (ray d n))
    (ok : ∀ i, i ≤ n → box m x y z g (ray d i)) :
    Distinguish m a b c x y z :=
  distinguish_at sa sb hn (fun _ => agree) (Nat.ne_of_lt
    (stay_strict (fun _ hp => fits_imp fits hp) d hd fail ok))

end Synergetics.FCC.History
