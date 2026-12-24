import Readings

/- The transfer uses neither linear projections nor an inner product.
   d can be a pseudometric. A report is just a function on a uniform finite type.
   In a nested comparison the first argument is the finer report. -/
namespace Reading
open Finset
open scoped Classical

structure DistanceLaws where
  d : {X A B : Type} -> [Fintype X] -> [Nonempty X] -> (X -> A) -> (X -> B) -> Real
  nonneg {X A B : Type} [Fintype X] [Nonempty X] (f : X -> A) (g : X -> B) :
    0 <= d f g
  symm {X A B : Type} [Fintype X] [Nonempty X] (f : X -> A) (g : X -> B) :
    d f g = d g f
  triangle {X A B C : Type} [Fintype X] [Nonempty X] (f : X -> A) (g : X -> B)
      (h : X -> C) : d f h <= d f g + d g h
  nested {X A B : Type} [Fintype X] [Nonempty X] (f : X -> A) (g : X -> B)
      (refines : forall x y, f x = f y -> g x = g y) : (d f g)^2 <= H f - H g
  uniform {X B : Type} [Fintype X] [Nonempty X] {M L : Nat}
      (u : X -> Fin M) (g : X -> B) (hL : 0 < L) (he : Fintype.card X = M * L)
      (h : forall i, (univ.filter (fun x => u x = i)).card = L) :
    H u - H g <= (d u g)^2
  replicate {X A B : Type} [Fintype X] [Nonempty X] (f : X -> A) (g : X -> B)
      (n : Nat) : (d (copies f n) (copies g n))^2 <= (n : Real) * (d f g)^2

end Reading
