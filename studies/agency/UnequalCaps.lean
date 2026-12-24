import TransferPath

namespace TransferPath

noncomputable def bands (p c : Split) : Box :=
  Box.mk (Split.mk (p.x-c.x) (p.y-c.y) (p.z-c.z))
    (Split.mk (p.x+c.x) (p.y+c.y) (p.z+c.z))

noncomputable def compensated (c : Split) : Split :=
  Split.mk (min c.x (c.y+c.z)) (min c.y (c.z+c.x)) (min c.z (c.x+c.y))

noncomputable def Box.expandBy (b : Box) (c : Split) : Box :=
  Box.mk (bands b.lo c).lo (bands b.hi c).hi

-- The two eight-case splits follow TransferPath.edge_preimage.
private theorem max_sum_caps (a b c d e f v : Real)
    (abc : a + b + c <= v) (abf : a + b + f <= v)
    (aec : a + e + c <= v) (aef : a + e + f <= v)
    (dbc : d + b + c <= v) (dbf : d + b + f <= v)
    (dec : d + e + c <= v) (def' : d + e + f <= v) :
    max a d + max b e + max c f <= v := by
  simp only [max_def]
  split <;> split <;> split <;> assumption

private theorem min_sum_caps (a b c d e f v : Real)
    (abc : v <= a + b + c) (abf : v <= a + b + f)
    (aec : v <= a + e + c) (aef : v <= a + e + f)
    (dbc : v <= d + b + c) (dbf : v <= d + b + f)
    (dec : v <= d + e + c) (def' : v <= d + e + f) :
    v <= min a d + min b e + min c f := by
  simp only [min_def]
  split <;> split <;> split <;> assumption

theorem unequal_preimage (b : Box) (total : Real) (c p : Split)
    (cx : 0 <= c.x) (cy : 0 <= c.y) (cz : 0 <= c.z) (psum : p.x + p.y + p.z = total) :
    (exists q, b.Holds total q /\ (bands p c).Holds total q) <->
    b.Consistent total /\ ((b.tight total).expandBy (compensated c)).Holds total p := by
  constructor
  . intro h
    cases h with
    | intro q hq =>
      have ok := (box_feasible b total).mp (Exists.intro q hq.1)
      have x := (coordinate_ranges b total q.x ok).1.mp (Exists.intro q (And.intro hq.1 rfl))
      have y := (coordinate_ranges b total q.y ok).2.1.mp (Exists.intro q (And.intro hq.1 rfl))
      have z := (coordinate_ranges b total q.z ok).2.2.mp (Exists.intro q (And.intro hq.1 rfl))
      have h := hq.2
      have raw := And.intro (And.intro h.xlo h.xhi)
        (And.intro (And.intro h.ylo h.yhi) (And.intro h.zlo h.zhi))
      dsimp only [bands] at raw
      have sum := h.sum
      refine And.intro ok (Box.Holds.mk psum ?_ ?_ ?_ ?_ ?_ ?_)
      all_goals
        dsimp only [Box.expandBy, bands, compensated]
        simp only [min_def]
        split <;> linarith [x.1, x.2, y.1, y.2, z.1, z.2,
          raw.1.1, raw.1.2, raw.2.1.1, raw.2.1.2, raw.2.2.1, raw.2.2.2]
  intro h
  have ok := h.1
  -- Each tightened endpoint gives both an individual and a pair bound.
  have xl := sub_le_iff_le_add.mp h.2.xlo
  change max b.lo.x (total - b.hi.y - b.hi.z) <= p.x + min c.x (c.y+c.z) at xl
  rw [max_le_iff] at xl
  have xu := sub_le_iff_le_add.mpr h.2.xhi
  change p.x - min c.x (c.y+c.z) <= min b.hi.x (total - b.lo.y - b.lo.z) at xu
  rw [le_min_iff] at xu
  have x1 := min_le_left c.x (c.y+c.z)
  have x2 := min_le_right c.x (c.y+c.z)
  have yl := sub_le_iff_le_add.mp h.2.ylo
  change max b.lo.y (total - b.hi.z - b.hi.x) <= p.y + min c.y (c.z+c.x) at yl
  rw [max_le_iff] at yl
  have yu := sub_le_iff_le_add.mpr h.2.yhi
  change p.y - min c.y (c.z+c.x) <= min b.hi.y (total - b.lo.z - b.lo.x) at yu
  rw [le_min_iff] at yu
  have y1 := min_le_left c.y (c.z+c.x)
  have y2 := min_le_right c.y (c.z+c.x)
  have zl := sub_le_iff_le_add.mp h.2.zlo
  change max b.lo.z (total - b.hi.x - b.hi.y) <= p.z + min c.z (c.x+c.y) at zl
  rw [max_le_iff] at zl
  have zu := sub_le_iff_le_add.mpr h.2.zhi
  change p.z - min c.z (c.x+c.y) <= min b.hi.z (total - b.lo.x - b.lo.y) at zu
  rw [le_min_iff] at zu
  have z1 := min_le_left c.z (c.x+c.y)
  have z2 := min_le_right c.z (c.x+c.y)
  have x : max b.lo.x (p.x - c.x) <= min b.hi.x (p.x + c.x) :=
    max_le (le_min ok.x (by linarith only [xl.1, x1])) (le_min (by linarith only [xu.1, x1]) (by linarith only [cx]))
  have y : max b.lo.y (p.y - c.y) <= min b.hi.y (p.y + c.y) :=
    max_le (le_min ok.y (by linarith only [yl.1, y1])) (le_min (by linarith only [yu.1, y1]) (by linarith only [cy]))
  have z : max b.lo.z (p.z - c.z) <= min b.hi.z (p.z + c.z) :=
    max_le (le_min ok.z (by linarith only [zl.1, z1])) (le_min (by linarith only [zu.1, z1]) (by linarith only [cz]))
  have lo := max_sum_caps b.lo.x b.lo.y b.lo.z (p.x - c.x) (p.y - c.y) (p.z - c.z)
    total ok.lo (by linarith only [zu.2, z1]) (by linarith only [yu.2, y1])
    (by linarith only [xl.1, x2, psum]) (by linarith only [xu.2, x1])
    (by linarith only [yl.1, y2, psum]) (by linarith only [zl.1, z2, psum])
    (by linarith only [cx, cy, cz, psum])
  have hi := min_sum_caps b.hi.x b.hi.y b.hi.z (p.x + c.x) (p.y + c.y) (p.z + c.z)
    total ok.hi (by linarith only [zl.2, z1]) (by linarith only [yl.2, y1])
    (by linarith only [xu.1, x2, psum]) (by linarith only [xl.2, x1])
    (by linarith only [yu.1, y2, psum]) (by linarith only [zu.1, z2, psum])
    (by linarith only [cx, cy, cz, psum])
  cases (box_feasible (b.meet (bands p c)) total).mpr (Box.Consistent.mk x y z lo hi) with
  | intro q hq => exact Exists.intro q ((holds_meet b (bands p c) total q).mp hq)

end TransferPath

#print axioms TransferPath.unequal_preimage
