import Kur.Small

/-!
Kur.Checks: finite certificates for every grid size q from 2 to 60 except q = 4.

For each such q, `vq` states `valid q l` (Kur.Small) for one integer `l`, the multiplier in
millionths. `valid q l` checks `0 <= l <= 4000000` and the integer inequality
`10 * total q l q < 6838764 * D^2 * q`, so Lean's kernel evaluates it by `decide +kernel` (exact
integer arithmetic, no floating point). `checked` collects them: for 2 <= q <= 60, q != 4, some `l` is
valid. Kur.Exclude turns
this into `grid q r < 0.683877*q` through `valid_grid` (Kur.Apply); sizes q >= 61 are covered
by the integral argument of Kur.Tail. Why q = 4 is left out: the cosines at the four grid angles are 1,
0, -1, 0, so three of the four
terms of the real grid sum equal 1 for every multiplier, and the sum is at least 0.75*q, above the
bound; no certificate can exist. Exact quarter-turn configurations at a local minimum are treated
separately by Kur.Exact, whose theorem needs exact phases. The
multipliers are plain data: only the kernel-checked inequality matters, not how they were found.
We did not look for a published source for this finite verification.
-/
namespace Kur
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
/-- Certificate for q = 2 (multiplier 500000/10^6). -/
theorem v2 : valid 2 500000 := by decide +kernel
/-- Certificate for q = 3 (multiplier 1333334/10^6). -/
theorem v3 : valid 3 1333334 := by decide +kernel
/-- Certificate for q = 5 (multiplier 683282/10^6). -/
theorem v5 : valid 5 683282 := by decide +kernel
/-- Certificate for q = 6 (multiplier 1333334/10^6). -/
theorem v6 : valid 6 1333334 := by decide +kernel
/-- Certificate for q = 7 (multiplier 3675981/10^6). -/
theorem v7 : valid 7 3675981 := by decide +kernel
/-- Certificate for q = 8 (multiplier 828427/10^6). -/
theorem v8 : valid 8 828427 := by decide +kernel
/-- Certificate for q = 9 (multiplier 1333334/10^6). -/
theorem v9 : valid 9 1333334 := by decide +kernel
/-- Certificate for q = 10 (multiplier 2472138/10^6). -/
theorem v10 : valid 10 2472138 := by decide +kernel
/-- Certificate for q = 11 (multiplier 922762/10^6). -/
theorem v11 : valid 11 922762 := by decide +kernel
/-- Certificate for q = 12 (multiplier 1333334/10^6). -/
theorem v12 : valid 12 1333334 := by decide +kernel
/-- Certificate for q = 13 (multiplier 2081819/10^6). -/
theorem v13 : valid 13 2081819 := by decide +kernel
/-- Certificate for q = 14 (multiplier 987919/10^6). -/
theorem v14 : valid 14 987919 := by decide +kernel
/-- Certificate for q = 15 (multiplier 1333334/10^6). -/
theorem v15 : valid 15 1333334 := by decide +kernel
/-- Certificate for q = 16 (multiplier 1889896/10^6). -/
theorem v16 : valid 16 1889896 := by decide +kernel
/-- Certificate for q = 17 (multiplier 1035408/10^6). -/
theorem v17 : valid 17 1035408 := by decide +kernel
/-- Certificate for q = 18 (multiplier 1333334/10^6). -/
theorem v18 : valid 18 1333334 := by decide +kernel
/-- Certificate for q = 19 (multiplier 1776028/10^6). -/
theorem v19 : valid 19 1776028 := by decide +kernel
/-- Certificate for q = 20 (multiplier 1071494/10^6). -/
theorem v20 : valid 20 1071494 := by decide +kernel
/-- Certificate for q = 21 (multiplier 1333334/10^6). -/
theorem v21 : valid 21 1333334 := by decide +kernel
/-- Certificate for q = 22 (multiplier 922762/10^6). -/
theorem v22 : valid 22 922762 := by decide +kernel
/-- Certificate for q = 23 (multiplier 1099819/10^6). -/
theorem v23 : valid 23 1099819 := by decide +kernel
/-- Certificate for q = 24 (multiplier 1333334/10^6). -/
theorem v24 : valid 24 1333334 := by decide +kernel
/-- Certificate for q = 25 (multiplier 958099/10^6). -/
theorem v25 : valid 25 958099 := by decide +kernel
/-- Certificate for q = 26 (multiplier 1122634/10^6). -/
theorem v26 : valid 26 1122634 := by decide +kernel
/-- Certificate for q = 27 (multiplier 1333334/10^6). -/
theorem v27 : valid 27 1333334 := by decide +kernel
/-- Certificate for q = 28 (multiplier 987919/10^6). -/
theorem v28 : valid 28 987919 := by decide +kernel
/-- Certificate for q = 29 (multiplier 1141399/10^6). -/
theorem v29 : valid 29 1141399 := by decide +kernel
/-- Certificate for q = 30 (multiplier 1333334/10^6). -/
theorem v30 : valid 30 1333334 := by decide +kernel
/-- Certificate for q = 31 (multiplier 1013398/10^6). -/
theorem v31 : valid 31 1013398 := by decide +kernel
/-- Certificate for q = 32 (multiplier 1157102/10^6). -/
theorem v32 : valid 32 1157102 := by decide +kernel
/-- Certificate for q = 33 (multiplier 1333334/10^6). -/
theorem v33 : valid 33 1333334 := by decide +kernel
/-- Certificate for q = 34 (multiplier 1035408/10^6). -/
theorem v34 : valid 34 1035408 := by decide +kernel
/-- Certificate for q = 35 (multiplier 1170434/10^6). -/
theorem v35 : valid 35 1170434 := by decide +kernel
/-- Certificate for q = 36 (multiplier 1333334/10^6). -/
theorem v36 : valid 36 1333334 := by decide +kernel
/-- Certificate for q = 37 (multiplier 1054606/10^6). -/
theorem v37 : valid 37 1054606 := by decide +kernel
/-- Certificate for q = 38 (multiplier 1181893/10^6). -/
theorem v38 : valid 38 1181893 := by decide +kernel
/-- Certificate for q = 39 (multiplier 1333334/10^6). -/
theorem v39 : valid 39 1333334 := by decide +kernel
/-- Certificate for q = 40 (multiplier 1071494/10^6). -/
theorem v40 : valid 40 1071494 := by decide +kernel
/-- Certificate for q = 41 (multiplier 1191848/10^6). -/
theorem v41 : valid 41 1191848 := by decide +kernel
/-- Certificate for q = 42 (multiplier 1333334/10^6). -/
theorem v42 : valid 42 1333334 := by decide +kernel
/-- Certificate for q = 43 (multiplier 1086462/10^6). -/
theorem v43 : valid 43 1086462 := by decide +kernel
/-- Certificate for q = 44 (multiplier 1200577/10^6). -/
theorem v44 : valid 44 1200577 := by decide +kernel
/-- Certificate for q = 45 (multiplier 1333334/10^6). -/
theorem v45 : valid 45 1333334 := by decide +kernel
/-- Certificate for q = 46 (multiplier 1099819/10^6). -/
theorem v46 : valid 46 1099819 := by decide +kernel
/-- Certificate for q = 47 (multiplier 1208292/10^6). -/
theorem v47 : valid 47 1208292 := by decide +kernel
/-- Certificate for q = 48 (multiplier 1333334/10^6). -/
theorem v48 : valid 48 1333334 := by decide +kernel
/-- Certificate for q = 49 (multiplier 1111811/10^6). -/
theorem v49 : valid 49 1111811 := by decide +kernel
/-- Certificate for q = 50 (multiplier 1215160/10^6). -/
theorem v50 : valid 50 1215160 := by decide +kernel
/-- Certificate for q = 51 (multiplier 1333334/10^6). -/
theorem v51 : valid 51 1333334 := by decide +kernel
/-- Certificate for q = 52 (multiplier 1122634/10^6). -/
theorem v52 : valid 52 1122634 := by decide +kernel
/-- Certificate for q = 53 (multiplier 1221314/10^6). -/
theorem v53 : valid 53 1221314 := by decide +kernel
/-- Certificate for q = 54 (multiplier 1333334/10^6). -/
theorem v54 : valid 54 1333334 := by decide +kernel
/-- Certificate for q = 55 (multiplier 1132453/10^6). -/
theorem v55 : valid 55 1132453 := by decide +kernel
/-- Certificate for q = 56 (multiplier 1226859/10^6). -/
theorem v56 : valid 56 1226859 := by decide +kernel
/-- Certificate for q = 57 (multiplier 1333334/10^6). -/
theorem v57 : valid 57 1333334 := by decide +kernel
/-- Certificate for q = 58 (multiplier 1141399/10^6). -/
theorem v58 : valid 58 1141399 := by decide +kernel
/-- Certificate for q = 59 (multiplier 1231881/10^6). -/
theorem v59 : valid 59 1231881 := by decide +kernel
/-- Certificate for q = 60 (multiplier 1333334/10^6). -/
theorem v60 : valid 60 1333334 := by decide +kernel
/-- For every grid size q with 2 <= q <= 60 and q != 4, some integer multiplier passes `valid`. -/
theorem checked (q : ℕ) (a : 2 ≤ q) (b : q ≤ 60) (c : q ≠ 4) : ∃ l, valid q l := by
  -- split into the 59 integers from 2 through 60; the hypothesis q != 4 closes the branch for 4,
  -- and each of the other 58 branches supplies its multiplier with the kernel-checked certificate
  interval_cases q
  · exact ⟨500000, v2⟩
  · exact ⟨1333334, v3⟩
  · contradiction
  · exact ⟨683282, v5⟩
  · exact ⟨1333334, v6⟩
  · exact ⟨3675981, v7⟩
  · exact ⟨828427, v8⟩
  · exact ⟨1333334, v9⟩
  · exact ⟨2472138, v10⟩
  · exact ⟨922762, v11⟩
  · exact ⟨1333334, v12⟩
  · exact ⟨2081819, v13⟩
  · exact ⟨987919, v14⟩
  · exact ⟨1333334, v15⟩
  · exact ⟨1889896, v16⟩
  · exact ⟨1035408, v17⟩
  · exact ⟨1333334, v18⟩
  · exact ⟨1776028, v19⟩
  · exact ⟨1071494, v20⟩
  · exact ⟨1333334, v21⟩
  · exact ⟨922762, v22⟩
  · exact ⟨1099819, v23⟩
  · exact ⟨1333334, v24⟩
  · exact ⟨958099, v25⟩
  · exact ⟨1122634, v26⟩
  · exact ⟨1333334, v27⟩
  · exact ⟨987919, v28⟩
  · exact ⟨1141399, v29⟩
  · exact ⟨1333334, v30⟩
  · exact ⟨1013398, v31⟩
  · exact ⟨1157102, v32⟩
  · exact ⟨1333334, v33⟩
  · exact ⟨1035408, v34⟩
  · exact ⟨1170434, v35⟩
  · exact ⟨1333334, v36⟩
  · exact ⟨1054606, v37⟩
  · exact ⟨1181893, v38⟩
  · exact ⟨1333334, v39⟩
  · exact ⟨1071494, v40⟩
  · exact ⟨1191848, v41⟩
  · exact ⟨1333334, v42⟩
  · exact ⟨1086462, v43⟩
  · exact ⟨1200577, v44⟩
  · exact ⟨1333334, v45⟩
  · exact ⟨1099819, v46⟩
  · exact ⟨1208292, v47⟩
  · exact ⟨1333334, v48⟩
  · exact ⟨1111811, v49⟩
  · exact ⟨1215160, v50⟩
  · exact ⟨1333334, v51⟩
  · exact ⟨1122634, v52⟩
  · exact ⟨1221314, v53⟩
  · exact ⟨1333334, v54⟩
  · exact ⟨1132453, v55⟩
  · exact ⟨1226859, v56⟩
  · exact ⟨1333334, v57⟩
  · exact ⟨1141399, v58⟩
  · exact ⟨1231881, v59⟩
  · exact ⟨1333334, v60⟩
