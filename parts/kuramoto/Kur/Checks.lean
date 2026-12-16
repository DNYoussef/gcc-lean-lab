import Kur.Small
namespace Kur
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem v2 : valid 2 500000 := by decide +kernel
theorem v3 : valid 3 1333334 := by decide +kernel
theorem v5 : valid 5 683282 := by decide +kernel
theorem v6 : valid 6 1333334 := by decide +kernel
theorem v7 : valid 7 3675981 := by decide +kernel
theorem v8 : valid 8 828427 := by decide +kernel
theorem v9 : valid 9 1333334 := by decide +kernel
theorem v10 : valid 10 2472138 := by decide +kernel
theorem v11 : valid 11 922762 := by decide +kernel
theorem v12 : valid 12 1333334 := by decide +kernel
theorem v13 : valid 13 2081819 := by decide +kernel
theorem v14 : valid 14 987919 := by decide +kernel
theorem v15 : valid 15 1333334 := by decide +kernel
theorem v16 : valid 16 1889896 := by decide +kernel
theorem v17 : valid 17 1035408 := by decide +kernel
theorem v18 : valid 18 1333334 := by decide +kernel
theorem v19 : valid 19 1776028 := by decide +kernel
theorem v20 : valid 20 1071494 := by decide +kernel
theorem v21 : valid 21 1333334 := by decide +kernel
theorem v22 : valid 22 922762 := by decide +kernel
theorem v23 : valid 23 1099819 := by decide +kernel
theorem v24 : valid 24 1333334 := by decide +kernel
theorem v25 : valid 25 958099 := by decide +kernel
theorem v26 : valid 26 1122634 := by decide +kernel
theorem v27 : valid 27 1333334 := by decide +kernel
theorem v28 : valid 28 987919 := by decide +kernel
theorem v29 : valid 29 1141399 := by decide +kernel
theorem v30 : valid 30 1333334 := by decide +kernel
theorem v31 : valid 31 1013398 := by decide +kernel
theorem v32 : valid 32 1157102 := by decide +kernel
theorem v33 : valid 33 1333334 := by decide +kernel
theorem v34 : valid 34 1035408 := by decide +kernel
theorem v35 : valid 35 1170434 := by decide +kernel
theorem v36 : valid 36 1333334 := by decide +kernel
theorem v37 : valid 37 1054606 := by decide +kernel
theorem v38 : valid 38 1181893 := by decide +kernel
theorem v39 : valid 39 1333334 := by decide +kernel
theorem v40 : valid 40 1071494 := by decide +kernel
theorem v41 : valid 41 1191848 := by decide +kernel
theorem v42 : valid 42 1333334 := by decide +kernel
theorem v43 : valid 43 1086462 := by decide +kernel
theorem v44 : valid 44 1200577 := by decide +kernel
theorem v45 : valid 45 1333334 := by decide +kernel
theorem v46 : valid 46 1099819 := by decide +kernel
theorem v47 : valid 47 1208292 := by decide +kernel
theorem v48 : valid 48 1333334 := by decide +kernel
theorem v49 : valid 49 1111811 := by decide +kernel
theorem v50 : valid 50 1215160 := by decide +kernel
theorem v51 : valid 51 1333334 := by decide +kernel
theorem v52 : valid 52 1122634 := by decide +kernel
theorem v53 : valid 53 1221314 := by decide +kernel
theorem v54 : valid 54 1333334 := by decide +kernel
theorem v55 : valid 55 1132453 := by decide +kernel
theorem v56 : valid 56 1226859 := by decide +kernel
theorem v57 : valid 57 1333334 := by decide +kernel
theorem v58 : valid 58 1141399 := by decide +kernel
theorem v59 : valid 59 1231881 := by decide +kernel
theorem v60 : valid 60 1333334 := by decide +kernel
theorem checked (q : ℕ) (a : 2 ≤ q) (b : q ≤ 60) (c : q ≠ 4) : ∃ l, valid q l := by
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
