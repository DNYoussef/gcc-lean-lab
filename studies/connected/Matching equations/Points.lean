import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Basic

/- Four ordered integral representatives of distinct rational lines.
   Coincidence at a prime is tested by vanishing of a pair determinant. -/
namespace Points
abbrev ZRow := Prod Int Int
def det (x y : ZRow) := x.1 * y.2 - x.2 * y.1
def edge (x y : ZRow) := (det x y).natAbs
def primitive (x : ZRow) := x.1.natAbs.Coprime x.2.natAbs
def clear (a b c : ZRow) := forall p : Nat, Nat.Prime p ->
  Not (Dvd.dvd p (edge a b) /\ Dvd.dvd p (edge a c) /\ Dvd.dvd p (edge b c))
structure Good (a b c d : ZRow) : Prop where
  pa : primitive a
  pb : primitive b
  pc : primitive c
  pd : primitive d
  ab : 0 < edge a b
  ac : 0 < edge a c
  ad : 0 < edge a d
  bc : 0 < edge b c
  bd : 0 < edge b d
  cd : 0 < edge c d
  abc : clear a b c
  abd : clear a b d
  acd : clear a c d
  bcd : clear b c d

def X (a b c d : ZRow) := edge a b * edge c d
def Y (a b c d : ZRow) := edge a c * edge b d
def Z (a b c d : ZRow) := edge a d * edge b c
def product (a b c d : ZRow) := X a b c d * Y a b c d * Z a b c d
def height (a b c d : ZRow) := max (X a b c d) (max (Y a b c d) (Z a b c d))
end Points
