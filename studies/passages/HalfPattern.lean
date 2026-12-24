import HalfSolids

/- The nine joins of Fuller.Notes.pairs. Two end pieces never touch.
   Number the pieces U,D,A,B,C in the order 0,1,2,3,4. The letters
   x,y,z denote the three contacts with U, and u,v,w those with D.
   The contact opposite A in the middle triangle is a, and so on. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement
open Synergetics

structure Sites where
  a : Point
  b : Point
  c : Point
  x : Point
  y : Point
  z : Point
  u : Point
  v : Point
  w : Point
  top : Point
  bottom : Point

namespace Sites
variable (p : Sites)

def A : Piece := ![p.b, p.c, p.x, p.u]
def B : Piece := ![p.c, p.a, p.y, p.v]
def C : Piece := ![p.a, p.b, p.z, p.w]
def U : Piece := ![p.x, p.y, p.z, p.top]
def D : Piece := ![p.u, p.v, p.w, p.bottom]

def corners : List Point :=
  [p.a, p.b, p.c, p.x, p.y, p.z, p.u, p.v, p.w, p.top, p.bottom]

structure Assembly : Prop where
  separate : p.corners.Nodup
  AU : Meet p.A p.U p.x
  BU : Meet p.B p.U p.y
  CU : Meet p.C p.U p.z
  AD : Meet p.A p.D p.u
  BD : Meet p.B p.D p.v
  CD : Meet p.C p.D p.w
  AB : Meet p.A p.B p.c
  BC : Meet p.B p.C p.a
  CA : Meet p.C p.A p.b
  gap : forall r, Inside p.U r -> Not (Inside p.D r)

structure Sizes (core caps : Real) : Prop where
  middleA : Regular p.A core
  middleB : Regular p.B core
  middleC : Regular p.C core
  upper : Regular p.U caps
  lower : Regular p.D caps

end Sites
end Fuller.Placement
