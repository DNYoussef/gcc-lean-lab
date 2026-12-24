import Ordinary
import TimePowers

set_option autoImplicit false
namespace TimeGrid
noncomputable section
open Ordinary
variable {a b l u h k v w m d N j : Nat} {x y p : Real}

-- Entry j is the time coordinate after j half-steps. We only use j <= 2*N.
def node (p : Real) (N j : Nat) : Real :=
  (((2*N-j:Nat):Real) + j*((3/2:Real)^p)) / ((2*N:Nat):Real)

def gain (p : Real) (N : Nat) : Real := TimePowers.H p / ((8*N:Nat):Real)
def coeff (p : Real) (N j : Nat) : Real := gain p N * (node p N j)^(1/p-1)

theorem equispaced (p : Real) (N j : Nat) (hn : 0 < N) (hj : j <= 2*N) :
    node p N j = 1 + (((3/2:Real)^p)-1)*j/(2*N) := by
  unfold node
  rw [Nat.cast_sub hj]
  push_cast
  field_simp
  ring

private theorem grid (h0 : Box v w ((3/2:Real)^p))
    (hn : 0 < N) (lo : 2*N*l <= (2*N-j)*S + j*v)
    (hi : (2*N-j)*S + j*w <= 2*N*u) :
    Box l u (node p N j) := by
  have norm : 0 < ((2*N:Nat):Real) := by positivity
  have low : ((2*N:Nat):Real) * l <= ((2*N-j:Nat):Real) * S + (j:Real)*v := by
    exact_mod_cast lo
  have high : ((2*N-j:Nat):Real) * S + (j:Real)*w <= ((2*N:Nat):Real) * u := by
    exact_mod_cast hi
  have eq : ((2*N:Nat):Real) * (node p N j*S) = ((2*N-j:Nat):Real)*S +
      (j:Real)*(((3/2:Real)^p)*S) := by
    unfold node
    field_simp
  constructor
  next =>
    apply le_of_mul_le_mul_left _ norm
    rw [eq]
    exact low.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h0.1 (by positivity)))
  next =>
    apply le_of_mul_le_mul_left _ norm
    rw [eq]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h0.2 (by positivity))).trans high

private theorem times (hx : Box h k x) (hy : Box v w y)
    (low : l*S <= h*v) (high : k*w <= u*S) :
    Box l u (x*y) := by
  have sl : 0 < (S:Real) := by norm_num [S]
  have z : 0 <= x*S := le_trans (by positivity) hx.1
  have z' : 0 <= y*S := le_trans (by positivity) hy.1
  have eq : x*y*S*S = (x*S)*(y*S) := by ring
  constructor
  next =>
    apply le_of_mul_le_mul_right _ sl
    rw [eq]
    exact le_trans (by exact_mod_cast low : (l:Real)*S <= (h:Real)*v)
      (mul_le_mul hx.1 hy.1 (by positivity) z)
  next =>
    apply le_of_mul_le_mul_right _ sl
    rw [eq]
    exact le_trans (mul_le_mul hx.2 hy.2 z' (by positivity)) (by exact_mod_cast high)

private theorem inversePower (hx : Box l u x) (hl : 0 < l)
    (hd : 0 < d) (hp : p*(d:Real) = -(m:Real))
    (lo : a^d*u^m <= S^(d+m)) (hi : S^(d+m) <= b^d*l^m) :
    Box a b (x^p) := by
  have sl : 0 < (S:Real) := by norm_num [S]
  have ls : 0 < (l:Real) := by exact_mod_cast hl
  have xs := lt_of_lt_of_le ls hx.1
  have xp := pos_of_mul_pos_left xs sl.le
  have eq : (x^p*S)^d * (x*S)^m = (S:Real)^(d+m) := by
    rw [mul_pow, mul_pow, <- Real.rpow_mul_natCast xp.le, hp, Real.rpow_neg xp.le,
      Real.rpow_natCast, pow_add]
    field_simp
  have orderD (r t : Real) (hr : 0 <= r) (ht : 0 <= t) : r^d <= t^d <-> r <= t := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_iff hr ht (by positivity : 0 < (d:Real))
  constructor
  next =>
    apply (orderD _ _ (by positivity) (by positivity)).mp
    apply le_of_mul_le_mul_right _ (pow_pos xs m)
    rw [eq]
    apply le_trans _ (by exact_mod_cast lo : (a:Real)^d * (u:Real)^m <= (S:Real)^(d+m))
    gcongr
    exact hx.2
  next =>
    apply (orderD _ _ (by positivity) (by positivity)).mp
    apply le_of_mul_le_mul_right _ (pow_pos xs m)
    rw [eq]
    apply le_trans (by exact_mod_cast hi : (S:Real)^(d+m) <= (b:Real)^d * (l:Real)^m)
    gcongr
    exact hx.1

theorem neg (j l u a b L U : Nat) (h0 : Box v w ((3/2:Real)^p))
    (hr : Box h k (gain p N)) (hp : (1/p-1)*(d:Real) = -(m:Real))
    (ok : 0 < N /\ 0 < l /\ 0 < d /\ j < 2*N /\
      2*N*l <= (2*N-j)*S + j*v /\ (2*N-j)*S + j*w <= 2*N*u /\
      a^d*u^m <= S^(d+m) /\ S^(d+m) <= b^d*l^m /\
      L*S <= h*a /\ k*b <= U*S) : Box L U (coeff p N j) := by
  have hn := ok.1
  have hl := ok.2.1
  have hd := ok.2.2.1
  have s := ok.2.2.2.2
  exact times hr (inversePower (grid h0 hn s.1 s.2.1) hl hd hp s.2.2.1 s.2.2.2.1)
    s.2.2.2.2.1 s.2.2.2.2.2

theorem pos (j l u L U : Nat) (h0 : Box v w ((3/2:Real)^p))
    (hr : Box h k (gain p N)) (hp : 1/p-1 = 1)
    (ok : 0 < N /\ j < 2*N /\ 0 < l /\ 2*N*l <= (2*N-j)*S+j*v /\
      (2*N-j)*S+j*w <= 2*N*u /\ L*S <= h*l /\ k*u <= U*S) :
    Box L U (coeff p N j) := by
  have s := ok.2.2.2
  rw [coeff, hp, Real.rpow_one]
  exact times hr (grid h0 ok.1 s.1 s.2.1) s.2.2.1 s.2.2.2

end
end TimeGrid

#print axioms TimeGrid.equispaced
#print axioms TimeGrid.neg
#print axioms TimeGrid.pos
