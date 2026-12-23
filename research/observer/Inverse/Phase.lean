import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-! Phase ambiguity of normalized complex overlaps. The table theorem
does not assume positivity or assert that arbitrary tables are realizable. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Phase

variable {V : Type*} {A B : V -> V -> Complex}

def Normalized (A : V -> V -> Complex) : Prop :=
  (forall x, A x x = 1) /\ (forall x y, A y x = star (A x y))

def Gauge (A B : V -> V -> Complex) : Prop :=
  exists u : V -> Complex, (forall x, Complex.normSq (u x) = 1) /\
    (forall x y, B x y = star (u x) * A x y * u y)

private theorem unit_cancel {z : Complex} (h : Complex.normSq z = 1) :
    z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, h, Complex.ofReal_one]

theorem triangle_eq (h : Gauge A B) (x y z : V) :
    A x y * A y z * A z x = B x y * B y z * B z x := by
  cases h
  rename_i u h
  cases h
  rename_i hu shift
  rw [shift, shift y z, shift z x]
  symm
  calc
    _ = A x y * A y z * A z x *
        (u x * star (u x)) * (u y * star (u y)) * (u z * star (u z)) := by ring
    _ = _ := by simp only [unit_cancel (hu _), mul_one]

/-- Pair probabilities and oriented Bargmann products through one
reference determine exactly the vertex phase class. Only the reference
row must avoid zeros. The other overlaps may vanish. -/
theorem gauge_iff (o : V) (ha : Normalized A) (hb : Normalized B)
    (hn : forall x, Ne (A o x) 0) :
    Gauge A B <->
      (forall x y, Complex.normSq (A x y) = Complex.normSq (B x y)) /\
      (forall x y, Ne o x -> Ne x y -> Ne y o ->
        A o x * A x y * A y o = B o x * B x y * B y o) := by
  constructor
  . intro h
    refine And.intro ?_ (fun x y _ _ _ => triangle_eq h o x y)
    cases h
    rename_i u h
    cases h
    rename_i hu shift
    intro x y
    rw [shift, Complex.normSq_mul, Complex.normSq_mul, Complex.star_def,
        Complex.normSq_conj, hu x, hu y, one_mul, mul_one]
  . intro h
    cases h
    rename_i mag tri
    let u (x : V) := B o x / A o x
    have hu (x : V) : Complex.normSq (u x) = 1 := by
      unfold u
      rw [Complex.normSq_div, <- mag o x]
      exact div_self (mt Complex.normSq_eq_zero.mp (hn x))
    have row (x : V) : B o x = u x * A o x :=
      (div_eq_iff (hn x)).mp rfl
    have col (y : V) : B y o = A y o * star (u y) := by
      rw [hb.2, ha.2, row y, star_mul]
    have base : u o = 1 := by
      unfold u
      rw [ha.1, hb.1, div_one]
    refine Exists.intro u (And.intro hu ?_)
    intro x y
    by_cases ox : o = x
    . subst x
      rw [base, star_one, one_mul, row y, mul_comm]
    by_cases xy : x = y
    . subst y
      rw [ha.1, hb.1, mul_one, mul_comm, unit_cancel (hu x)]
    by_cases yo : y = o
    . subst y
      rw [base, mul_one, col x, mul_comm]
    have hy : Ne (A y o) 0 := by
      rw [ha.2]
      exact star_ne_zero.mpr (hn y)
    apply (IsRegular.of_ne_zero (hn x)).1
    apply (IsRegular.of_ne_zero hy).2
    calc
      _ = (u x * star (u x)) * (u y * star (u y)) *
          (A o x * B x y * A y o) := by
            rw [unit_cancel (hu x), unit_cancel (hu y), one_mul, one_mul]
      _ = star (u x) * (B o x * B x y * B y o) * u y := by
            rw [row x, col y]
            ring
      _ = _ := by rw [<- tri x y ox xy yo]; ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace Complex E]
  [NormedAddCommGroup F] [InnerProductSpace Complex F]

def gram (v : V -> E) (x y : V) : Complex :=
  Inner.inner Complex (v x) (v y)

theorem gram_normalized {v : V -> E} (hv : forall x, Norm.norm (v x) = 1) :
    Normalized (gram v) := by
  constructor
  . intro x
    unfold gram
    rw [inner_self_eq_norm_sq_to_K, hv x, RCLike.ofReal_one, one_pow]
  . intro x y
    exact (@inner_conj_symm Complex E _ _ _ (v y) (v x)).symm

theorem gram_rephase (v : V -> E) (u : V -> Complex) (x y : V) :
    gram (fun z => HSMul.hSMul (u z) (v z)) x y =
      star (u x) * gram v x y * u y := by
  unfold gram
  rw [inner_smul_left, inner_smul_right, Complex.star_def]
  ring

/-- The conclusion compares Gram tables. The vectors themselves may
even live in different complex inner product spaces. -/
theorem gram_iff (o : V) {v : V -> E} {w : V -> F}
    (hv : forall x, Norm.norm (v x) = 1) (hw : forall x, Norm.norm (w x) = 1)
    (hn : forall x, Ne (gram v o x) 0) :
    (exists u : V -> Complex, (forall x, Complex.normSq (u x) = 1) /\
      gram w = gram (fun z => HSMul.hSMul (u z) (v z))) <->
      (forall x y, Complex.normSq (gram v x y) = Complex.normSq (gram w x y)) /\
      (forall x y, Ne o x -> Ne x y -> Ne y o ->
        gram v o x * gram v x y * gram v y o = gram w o x * gram w x y * gram w y o) := by
  rw [<- gauge_iff o (gram_normalized hv) (gram_normalized hw) hn]
  simp only [Gauge, funext_iff, gram_rephase]


end Observer.Phase
