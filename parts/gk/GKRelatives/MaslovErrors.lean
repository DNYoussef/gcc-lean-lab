import GKRelatives.Maslov

/-! Routine interval arithmetic for soft maxima at positive temperature. -/
namespace GK.Maslov

def Within (a lo hi f : Real) : Prop := a - lo <= f /\ f <= a + hi

variable {a b l m p q f g h : Real}

theorem Within.add (x : Within a l p f) (y : Within b m q g) :
    Within (a+b) (l+m) (p+q) (f+g) := by
  constructor <;> linarith [x.1, x.2, y.1, y.2]

theorem Within.sub (x : Within a l p f) (y : Within b m q g) :
    Within (a-b) (l+q) (p+m) (f-g) := by
  constructor <;> linarith [x.1, x.2, y.1, y.2]

theorem Within.soft (x : Within a l p f) (y : Within b m q g) (hh : 0 < h) :
    Within (max a b) (max l m) (max p q + h * Real.log 2) (plus h f g) := by
  have z := plus_bounds hh f g
  constructor
  . apply le_trans _ z.1
    rw [sub_le_iff_le_add]
    apply max_le
    . linarith [x.1, le_max_left l m, le_max_left f g]
    . linarith [y.1, le_max_right l m, le_max_right f g]
  . apply le_trans z.2
    rw [<- add_assoc]
    apply add_le_add_left
    apply max_le
    . linarith [x.2, le_max_left p q, le_max_left a b]
    . linarith [y.2, le_max_right p q, le_max_right a b]

/-- Subtract two soft maxima. Each individual absolute budget is h log 2,
so adding those budgets gives twice the bound below. -/
theorem difference_bound (hh : 0 < h) (x y u v : Real) :
    abs ((plus h x y - plus h u v) - (max x y - max u v)) <= h * Real.log 2 := by
  have one (s t : Real) : Within (max s t) 0 (h * Real.log 2) (plus h s t) := by
    simpa [Within] using plus_bounds hh s t
  have d := (one x y).sub (one u v)
  rw [abs_le]
  constructor <;> linarith [d.1, d.2]

/-- At unit temperature a tie realizes the entire individual budget. -/
theorem tie_budget : plus 1 0 0 - max 0 0 = Real.log 2 := by
  norm_num [plus]

end GK.Maslov
