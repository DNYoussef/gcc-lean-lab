import Discovery.Curvature
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact calibration theory of positive second-order jets.
A gain a and time scaling b act by the weights (a, ab, ab²). -/
noncomputable section
open Real
namespace Discovery.Ring.Jet

def Positive (x : Jet) := 0 < x.val ∧ 0 < x.first ∧ 0 < x.second
def index (x : Jet) : ℝ := x.val*x.second/x.first^2
def scale (a b : ℝ) (x : Jet) : Jet := ⟨a*x.val,a*b*x.first,a*b^2*x.second⟩
def mul (x f : Jet) : Jet := ⟨x.val*f.val,x.first*f.first,x.second*f.second⟩
def Box (ε : ℝ) (f : Jet) : Prop :=
  (1-ε ≤ f.val ∧ f.val ≤ 1+ε) ∧ (1-ε ≤ f.first ∧ f.first ≤ 1+ε) ∧
    (1-ε ≤ f.second ∧ f.second ≤ 1+ε)

def Fits (ε : ℝ) (x y : Jet) : Prop :=
  ∃ f : Jet, Box ε f ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = scale a b (mul x f)

def Ambiguous (ε : ℝ) (x z : Jet) : Prop := ∃ y, Fits ε x y ∧ Fits ε z y

def stretch (ε : ℝ) := (1+ε)/(1-ε)

variable {x y z f : Jet} {ε : ℝ}

theorem index_pos (h : Positive x) : 0 < index x :=
  div_pos (mul_pos h.1 h.2.2) (pow_pos h.2.1 _)

theorem scale_index (x : Jet) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    index (scale a b x) = index x := by
  simp only [index,scale,mul_pow]
  rw [show a*x.val*(a*b^2*x.second) = a^2*b^2*(x.val*x.second) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem mul_index (x f : Jet) : index (mul x f) = index x * index f := by
  simp only [index,mul,mul_pow,div_mul_div_comm]
  congr 1
  ring

/-- Equality of the dimensionless invariant is complete for both nuisances. -/
theorem orbit (hx : Positive x) (hy : Positive y) :
    index x = index y ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = scale a b x := by
  constructor
  · intro h
    obtain ⟨u,v,w⟩ := hx
    obtain ⟨p,q,r⟩ := hy
    have e := (div_eq_div_iff (pow_pos v 2).ne' (pow_pos q 2).ne').mp h
    refine ⟨y.val/x.val,y.first*x.val/(y.val*x.first),by positivity,by positivity,?_⟩
    ext <;> simp only [scale] <;> field_simp <;> first | ring1 | linear_combination -e
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact (scale_index x ha hb).symm

theorem stretch_ge (he : 0 ≤ ε) (lt : ε < 1) : 1 ≤ stretch ε := by
  rw [stretch,le_div_iff₀ (sub_pos.mpr lt)]
  linarith

private theorem box_pos (lt : ε < 1) (h : Box ε f) : Positive f :=
  ⟨(sub_pos.mpr lt).trans_le h.1.1,(sub_pos.mpr lt).trans_le h.2.1.1,
    (sub_pos.mpr lt).trans_le h.2.2.1⟩

private theorem bounds (he : 0 ≤ ε) (lt : ε < 1) (h : Box ε f) :
    index f ≤ stretch ε ^ 2 ∧ 1 ≤ stretch ε ^ 2 * index f := by
  obtain ⟨a,b,c⟩ := box_pos lt h
  have l := sub_pos.mpr lt
  have u : 0 < 1+ε := by linarith
  have upper := mul_le_mul h.1.2 h.2.2.2 c.le u.le
  have lower := mul_le_mul h.1.1 h.2.2.1 l.le a.le
  unfold stretch index
  rw [div_pow]
  constructor
  · rw [div_le_div_iff₀ (pow_pos b _) (pow_pos l _)]
    rw [← sq] at upper
    exact mul_le_mul upper (pow_le_pow_left₀ l.le h.2.1.1 2) (sq_nonneg _) (sq_nonneg _)
  · rw [div_mul_div_comm,le_div_iff₀ (by positivity),one_mul,mul_comm ((1+ε)^2)]
    rw [← sq] at lower
    exact mul_le_mul lower (pow_le_pow_left₀ b.le h.2.1.2 2) (sq_nonneg _) (mul_pos a c).le

private theorem realize {v : ℝ} (he : 0 ≤ ε) (lt : ε < 1)
    (lo : 1 ≤ stretch ε * v) (hi : v ≤ stretch ε) :
    ∃ f : Jet, Box ε f ∧ index f = v^2 := by
  have l := sub_pos.mpr lt
  have u : 0 < 1+ε := by linarith
  unfold stretch at *
  rw [le_div_iff₀ l] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ l] at lo
  by_cases h : 1 ≤ v
  · have a := mul_le_mul_of_nonneg_right h l.le
    refine ⟨⟨v*(1-ε),1-ε,v*(1-ε)⟩,?_,?_⟩
    · simp only [Box]; constructor
      · exact ⟨by linarith,hi⟩
      · exact ⟨⟨le_rfl,by linarith⟩,⟨by linarith,hi⟩⟩
    · simp only [index]; field_simp
  · have a := mul_le_mul_of_nonneg_right (le_of_not_ge h) u.le
    refine ⟨⟨v*(1+ε),1+ε,v*(1+ε)⟩,?_,?_⟩
    · simp only [Box]; constructor
      · exact ⟨by linarith,by linarith⟩
      · exact ⟨⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩⟩
    · simp only [index]; field_simp

theorem fits_iff (he : 0 ≤ ε) (lt : ε < 1) (hx : Positive x) :
    Fits ε x y ↔ Positive y ∧ index y ≤ stretch ε ^ 2 * index x ∧
      index x ≤ stretch ε ^ 2 * index y := by
  have xp := index_pos hx
  constructor
  · rintro ⟨f,hf,a,b,ha,hb,rfl⟩
    obtain ⟨u,v,w⟩ := box_pos lt hf
    obtain ⟨i,j,k⟩ := hx
    obtain ⟨p,q⟩ := bounds he lt hf
    rw [scale_index _ ha hb,mul_index]
    refine ⟨by simp only [Positive,scale,mul]; exact ⟨by positivity,by positivity,by positivity⟩,
      ?_,?_⟩
    · rw [mul_comm (index x)]
      exact mul_le_mul_of_nonneg_right p xp.le
    · convert mul_le_mul_of_nonneg_right q xp.le using 1 <;> ring
  · rintro ⟨hy,hi,lo⟩
    have yp := index_pos hy
    have rp := one_pos.trans_le (stretch_ge he lt)
    let v := √(index y/index x)
    have vp : 0 < v := sqrt_pos.2 (div_pos yp xp)
    have vv : v^2 = index y/index x := sq_sqrt (div_pos yp xp).le
    have top : v ≤ stretch ε := by
      have b : v^2 ≤ stretch ε ^ 2 := vv.le.trans ((div_le_iff₀ xp).mpr hi)
      nlinarith
    have bot : 1 ≤ stretch ε * v := by
      have b : 1 ≤ (stretch ε * v)^2 := by
        rw [mul_pow,vv,← mul_div_assoc,le_div_iff₀ xp,one_mul]
        exact lo
      nlinarith [mul_pos rp vp]
    obtain ⟨f,hf,eq⟩ := realize he lt bot top
    obtain ⟨u,w,k⟩ := box_pos lt hf
    have pos : Positive (mul x f) := ⟨mul_pos hx.1 u,mul_pos hx.2.1 w,mul_pos hx.2.2 k⟩
    refine ⟨f,hf,(orbit pos hy).mp ?_⟩
    rw [mul_index,eq,vv,mul_div_cancel₀ _ xp.ne']

/-- With the smaller index first, overlap includes the exact boundary. -/
theorem ambiguous_iff (he : 0 ≤ ε) (lt : ε < 1) (hx : Positive x) (hz : Positive z)
    (order : index x ≤ index z) :
    Ambiguous ε x z ↔ index z ≤ stretch ε ^ 4 * index x := by
  have s := stretch_ge he lt
  have q := pow_le_pow_left₀ (zero_le_one : (0:ℝ) ≤ 1) s 2
  rw [one_pow] at q
  have a := index_pos hx
  have r := sq_nonneg (stretch ε)
  have eq : stretch ε ^ 4 * index x = stretch ε ^ 2 * (stretch ε ^ 2 * index x) := by ring
  constructor
  · rintro ⟨y,h,k⟩
    have p := (fits_iff he lt hx).mp h
    have m := (fits_iff he lt hz).mp k
    rw [eq]
    exact m.2.2.trans (mul_le_mul_of_nonneg_left p.2.1 r)
  · intro h
    let y : Jet := ⟨stretch ε ^ 2 * index x,1,1⟩
    have yp : Positive y := ⟨mul_pos (one_pos.trans_le q) a,one_pos,one_pos⟩
    have iy : index y = stretch ε ^ 2 * index x := by simp [index,y]
    rw [eq,← iy] at h
    refine ⟨y,(fits_iff he lt hx).mpr ⟨yp,iy.le,order.trans h⟩,
      (fits_iff he lt hz).mpr ⟨yp,iy.le.trans (mul_le_mul_of_nonneg_left order r),h⟩⟩
end Discovery.Ring.Jet
