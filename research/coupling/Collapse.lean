import Score
import UniformNetwork

open Finset Real UniformNetwork
noncomputable section
namespace EntropyTransport
set_option autoImplicit false
set_option maxHeartbeats 1200000

def pair (r x y : Real) : Real :=
  let m := r*x^2 + (1-r)*y^2
  r*(x^2*log (x^2)) + (1-r)*(y^2*log (y^2)) - m*log m

private theorem scalar {m x : Real} (hm : 0 < m) (hx : 0 < x) :
    m*(x*log x - x*log m) <= x*(x-m) := by
  have h := log_le_sub_one_of_pos (div_pos hx hm)
  rw [log_div hx.ne' hm.ne'] at h
  have z := mul_le_mul_of_nonneg_left h (mul_pos hx hm).le
  rw [mul_sub (x*m) (x/m), show x*m*(x/m) = x*x by field_simp] at z
  linarith

theorem close_pair {r x y : Real} (r0 : 0 <= r) (r1 : r < 1)
    (hx : 0 < x) (hy : 0 < y) (close : (x-y)^2 <= x^2/100) :
    pair r x y <= 5*r*(x-y)^2 := by
  let m := r*x^2 + (1-r)*y^2
  have hy' := sub_pos.mpr r1
  have hm : 0 < m := by unfold m; positivity
  have v : m * pair r x y <= r*(1-r)*(x^2-y^2)^2 := by
    have l := mul_le_mul_of_nonneg_left (scalar hm (pow_pos hx 2)) r0
    have u := mul_le_mul_of_nonneg_left (scalar hm (pow_pos hy 2)) hy'.le
    unfold m at l u
    unfold m pair
    linear_combination l + u
  have rel : x <= 10*y/9 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hx]
  have s : (x+y)^2 <= 5*y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr rel)
      (show 0 <= 10*y/9+x+2*y by positivity)]
  apply le_of_mul_le_mul_left _ hm
  refine v.trans ?_
  rw [show x^2-y^2 = (x-y)*(x+y) by ring, mul_pow]
  have k := mul_le_mul_of_nonneg_left s
      (show 0 <= r*(1-r)*(x-y)^2 by positivity)
  unfold m
  nlinarith only [k, show 0 <= 5*r^2*x^2*(x-y)^2 by positivity]

variable {I : Type} [Fintype I]

/-- Equality of the two-point law, even if the two root values coincide. -/
def Roots (p G : I -> Real) (r x y : Real) : Prop :=
  forall h : Real -> Real, univ.sum (fun i => p i * h (G i)) =
    r * h x + (1-r)*h y

theorem roots_entropy {p G : I -> Real} {r x y : Real} (h : Roots p G r x y) :
    entropy p G = pair r x y := by
  unfold entropy moment
  rw [h (fun u => u^2*log (u^2)), h (fun u => u^2)]
  rfl

/-- Assemble the existing spine theorem's two collapse estimates from
    one coupling and the ordinary two-point inequality. -/
theorem assemble {n : Nat} {L L0 R Q r a b : Real} {f : Nat -> Real}
    (p F G : I -> Real) (hp : forall i, 0 <= p i) (one : univ.sum p = 1)
    (ha : 0 < a) (hf : forall i, And (a <= F i) (F i <= b))
    (hg : forall i, And (a <= G i) (G i <= b))
    (roots : Roots p G r (f 0) (f n))
    (r0 : 0 <= r) (r1 : r < 1) (mass : 6*r <= 4*L0)
    (cost : 4*(b-a)^2 * moment p (fun i => F i - G i) <= (L0/6)^2)
    (two : pair r (f 0) (f n) <= 4*L0*(f 0-f n)^2)
    (pos : forall i, i <= n -> 0 < f i) (rest : 0 <= R)
    (norm : energy n f + R = 1) (attach : 4*R <= Q)
    (ord : entropy p F <= 4*L) :
    Estimates n L L0 (entropy p F) R Q f := by
  have h := (transport p F G hp one ha hf hg).trans cost
  rw [roots_entropy roots] at h
  have gap : entropy p F - pair r (f 0) (f n) <= L0/6 := by
    nlinarith [show 0 <= L0/6 by linarith]
  refine { positive := pos, rest := rest, normalized := norm,
           attachments := attach, ordinary := ord, collapse := by linarith,
           contrast := ?_ }
  intro hclose
  have h2 := close_pair r0 r1 (pos 0 (Nat.zero_le n)) (pos n le_rfl) hclose
  have h3 := mul_le_mul_of_nonneg_right
    (show 5*r <= 10/3*L0 by linarith) (sq_nonneg (f 0 - f n))
  linarith

end EntropyTransport
#print axioms EntropyTransport.close_pair
#print axioms EntropyTransport.roots_entropy
#print axioms EntropyTransport.assemble
