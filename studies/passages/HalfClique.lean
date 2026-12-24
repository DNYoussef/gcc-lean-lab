import HalfCoordinates

/- In four mutually touching pieces the six contacts form an octahedral
   frame. Two more contacts with one further piece would need to be
   one edge apart. Compare their projections onto the frame. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Clique
open Synergetics Rim

variable {r : Real} {a b c x y z u v w p q : Point}

theorem resolveDot (base : Basis3 u v w)
    (hu : sq u = 4*r) (hv : sq v = 4*r) (hw : sq w = 4*r) (p q : Point) :
    4*r*dotProduct p q = dotProduct u p*dotProduct u q +
      dotProduct v p*dotProduct v q + dotProduct w p*dotProduct w q := by
  unfold sq at hu hv hw
  have eq : HSMul.hSMul (4*r) p =
      HSMul.hSMul (dotProduct u p) u + HSMul.hSMul (dotProduct v p) v +
      HSMul.hSMul (dotProduct w p) w := by
    apply sub_eq_zero.mp
    apply base.zero
    all_goals simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    . rw [hu,base.uv,dotProduct_comm u w,base.wu]; ring
    . rw [hv,base.vw,dotProduct_comm v u,base.uv]; ring
    . rw [hw,base.wu,dotProduct_comm w v,base.vw]; ring
  have eq' := congrArg (fun s : Point => dotProduct s q) eq
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using eq'

theorem incompatible {l m : Real} (hr : 0 < r)
    (a : 4*r*(2*r) = l*l+(l-2*r)*(l-2*r)+(l-2*r)*(l-2*r))
    (b : 4*r*(2*r) = m*m+(2*r-m)*(2*r-m)+(2*r-m)*(2*r-m))
    (c : 4*r*r = l*m+(l-2*r)*(2*r-m)+(l-2*r)*(2*r-m)) : False := by
  have L : l*(3*l-8*r) = 0 := by linear_combination -a
  have M : m*(3*m-8*r) = 0 := by linear_combination -b
  have roots {t : Real} (h : t*(3*t-8*r) = 0) : t = 0 \/ t = 8*r/3 := by
    rcases mul_eq_zero.mp h with h0|h1
    . exact Or.inl h0
    . exact Or.inr (by linarith only [h1])
  rcases roots L with h|h <;> rcases roots M with k|k
  all_goals rw [h,k] at c
  all_goals nlinarith only [c,mul_pos hr hr]

theorem atCorner (o : Oct r a b c x y z) (hr : 0 < r)
    (pa : edgeSq p a = r) (pb : edgeSq p b = r) (pc : edgeSq p c = r)
    (qa : edgeSq q a = r) (qy : edgeSq q y = r) (qz : edgeSq q z = r) :
    Ne (edgeSq p q) r := by
  intro pq
  let U := x-a
  let V := y-b
  let W := z-c
  let P := arm p a
  let Q := arm q a
  let l := dotProduct U P
  let m := dotProduct U Q
  have midpointB : U - V = arm b a + arm b a := by
    unfold U V arm
    rw [show x = y+b-a from eq_sub_of_add_eq o.midpoint]
    abel
  have midpointC : U - W = arm c a + arm c a := by
    unfold U W arm
    rw [show x = z+c-a from eq_sub_of_add_eq o.turn.turn.midpoint.symm]
    abel
  have midY : U + V = arm y a + arm y a := by
    unfold U V arm
    rw [show x = y+b-a from eq_sub_of_add_eq o.midpoint]
    abel
  have midZ : U + W = arm z a + arm z a := by
    unfold U W arm
    rw [show x = z+c-a from eq_sub_of_add_eq o.turn.turn.midpoint.symm]
    abel
  have H (s : Point) : edgeSq s s = 0 := by simp [edgeSq]
  have projectP {s : Point} (sa : edgeSq s a = r) (ps : edgeSq p s = r) :
      dotProduct (arm s a) P = r := by rw [show P = arm p a from rfl,project,sa,pa,ps]; ring
  have projectQ {s : Point} (sa : edgeSq s a = r) (qs : edgeSq q s = r) :
      dotProduct (arm s a) Q = r := by rw [show Q = arm q a from rfl,project,sa,qa,qs]; ring
  have aV : dotProduct V P = l-2*r := by
    have e := congrArg (fun s : Point => dotProduct s P) midpointB
    simp only [sub_dotProduct,add_dotProduct,projectP ((Four.flipEdge _ _).trans o.ab.ab) pb] at e
    unfold l
    linarith only [e]
  have aW : dotProduct W P = l-2*r := by
    have e := congrArg (fun s : Point => dotProduct s P) midpointC
    simp only [sub_dotProduct,add_dotProduct,projectP o.ca.ab pc] at e
    unfold l
    linarith only [e]
  have bV : dotProduct V Q = 2*r-m := by
    have e := congrArg (fun s : Point => dotProduct s Q) midY
    simp only [add_dotProduct,projectQ ((Four.flipEdge _ _).trans o.ab.ay) qy] at e
    unfold m
    linarith only [e]
  have bW : dotProduct W Q = 2*r-m := by
    have e := congrArg (fun s : Point => dotProduct s Q) midZ
    simp only [add_dotProduct,projectQ o.ca.xb qz] at e
    unfold m
    linarith only [e]
  have pp : dotProduct P P = 2*r := by unfold P; rw [project,pa,H]; ring
  have qq : dotProduct Q Q = 2*r := by unfold Q; rw [project,qa,H]; ring
  have cross : dotProduct P Q = r := by
    unfold P Q
    rw [project,pa,qa,Four.flipEdge q p,pq]
    ring
  have decomp := resolveDot o.axes o.diagonal o.turn.diagonal o.turn.turn.diagonal
  have f := decomp P P
  have g := decomp Q Q
  have k := decomp P Q
  change 4*r*dotProduct P P = l*l+dotProduct V P*dotProduct V P+dotProduct W P*dotProduct W P at f
  change 4*r*dotProduct Q Q = m*m+dotProduct V Q*dotProduct V Q+dotProduct W Q*dotProduct W Q at g
  change 4*r*dotProduct P Q = l*m+dotProduct V P*dotProduct V Q+dotProduct W P*dotProduct W Q at k
  rw [pp,aV,aW] at f
  rw [qq,bV,bW] at g
  rw [cross,aV,aW,bV,bW] at k
  exact incompatible hr f g k

end Fuller.Placement.Clique
