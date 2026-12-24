import RepeatedLogTime
import TimePowers

namespace OddLogTime
open RepeatedLogTime

-- The same grid as RepeatedLogTime.run, with separate integer bounds for
-- the start and midpoint times. Each endpoint uses the original step start.

private theorem enclosure3 : Box 1061354459 1061354465 (run 3 3) := by
  have y0 := start 3
  have x0 : Box 1000000000 1000000001 (clock 6 0) := clockBox (by decide) (by decide) (by decide)
  have w0 := product (a:=405465100) (b:=405465121) logBounds x0 (by decide) (by decide)
  have p0 := root (p:=1000000000) (q:=1000000001) y0 (by decide) (by decide) (by decide)
  have v0 := product (a:=405465100) (b:=405465122) w0 p0 (by decide) (by decide)
  have m0 := advance (a:=1008447189) (b:=1008447191) (d:=48) y0 v0 (by decide) (by decide) (by decide)
  have x1 : Box 1069913193 1069913194 (clock 6 1) := clockBox (by decide) (by decide) (by decide)
  have w1 := product (a:=433812459) (b:=433812482) logBounds x1 (by decide) (by decide)
  have p1 := root (p:=994965686) (q:=994965689) m0 (by decide) (by decide) (by decide)
  have v1 := product (a:=431628510) (b:=431628536) w1 p1 (by decide) (by decide)
  have y1 := advance (a:=1017984521) (b:=1017984523) (d:=24) y0 v1 (by decide) (by decide) (by decide)
  have x2 : Box 1144714242 1144714243 (clock 6 2) := clockBox (by decide) (by decide) (by decide)
  have w2 := product (a:=464141674) (b:=464141698) logBounds x2 (by decide) (by decide)
  have p2 := root (p:=989362157) (q:=989362159) y1 (by decide) (by decide) (by decide)
  have v2 := product (a:=459204207) (b:=459204233) w2 p2 (by decide) (by decide)
  have m1 := advance (a:=1027551275) (b:=1027551278) (d:=48) y1 v2 (by decide) (by decide) (by decide)
  have x3 : Box 1224744871 1224744872 (clock 6 3) := clockBox (by decide) (by decide) (by decide)
  have w3 := product (a:=496591301) (b:=496591327) logBounds x3 (by decide) (by decide)
  have p3 := root (p:=983825098) (q:=983825101) m1 (by decide) (by decide) (by decide)
  have v3 := product (a:=488558985) (b:=488559013) w3 p3 (by decide) (by decide)
  have y2 := advance (a:=1038341145) (b:=1038341149) (d:=24) y1 v3 (by decide) (by decide) (by decide)
  have x4 : Box 1310370697 1310370698 (clock 6 4) := clockBox (by decide) (by decide) (by decide)
  have w4 := product (a:=531309585) (b:=531309613) logBounds x4 (by decide) (by decide)
  have p4 := root (p:=977678266) (q:=977678269) y2 (by decide) (by decide) (by decide)
  have v4 := product (a:=519449833) (b:=519449863) w4 p4 (by decide) (by decide)
  have m2 := advance (a:=1049163016) (b:=1049163022) (d:=48) y2 v4 (by decide) (by decide) (by decide)
  have x5 : Box 1401982897 1401982898 (clock 6 5) := clockBox (by decide) (by decide) (by decide)
  have w5 := product (a:=568455135) (b:=568455164) logBounds x5 (by decide) (by decide)
  have p5 := root (p:=971615008) (q:=971615012) m2 (by decide) (by decide) (by decide)
  have v5 := product (a:=552319540) (b:=552319571) w5 p5 (by decide) (by decide)
  have y3 := advance (a:=1061354459) (b:=1061354465) (d:=24) y2 v5 (by decide) (by decide) (by decide)
  exact y3

private theorem enclosure5 : Box 1061370147 1061370156 (run 5 5) := by
  have y0 := start 5
  have x0 : Box 1000000000 1000000001 (clock 10 0) := clockBox (by decide) (by decide) (by decide)
  have w0 := product (a:=405465100) (b:=405465121) logBounds x0 (by decide) (by decide)
  have p0 := root (p:=1000000000) (q:=1000000001) y0 (by decide) (by decide) (by decide)
  have v0 := product (a:=405465100) (b:=405465122) w0 p0 (by decide) (by decide)
  have m0 := advance (a:=1005068313) (b:=1005068315) (d:=80) y0 v0 (by decide) (by decide) (by decide)
  have x1 : Box 1041379743 1041379744 (clock 10 1) := clockBox (by decide) (by decide) (by decide)
  have w1 := product (a:=422243141) (b:=422243163) logBounds x1 (by decide) (by decide)
  have p1 := root (p:=996971287) (q:=996971289) m0 (by decide) (by decide) (by decide)
  have v1 := product (a:=420964287) (b:=420964311) w1 p1 (by decide) (by decide)
  have y1 := advance (a:=1010524107) (b:=1010524108) (d:=40) y0 v1 (by decide) (by decide) (by decide)
  have x2 : Box 1084471771 1084471772 (clock 10 2) := clockBox (by decide) (by decide) (by decide)
  have w2 := product (a:=439715455) (b:=439715478) logBounds x2 (by decide) (by decide)
  have p2 := root (p:=993738218) (q:=993738219) y1 (by decide) (by decide) (by decide)
  have v2 := product (a:=436962052) (b:=436962076) w2 p2 (by decide) (by decide)
  have m1 := advance (a:=1015986132) (b:=1015986134) (d:=80) y1 v2 (by decide) (by decide) (by decide)
  have x3 : Box 1129346935 1129346936 (clock 10 3) := clockBox (by decide) (by decide) (by decide)
  have w3 := product (a:=457910767) (b:=457910791) logBounds x3 (by decide) (by decide)
  have p3 := root (p:=990529311) (q:=990529313) m1 (by decide) (by decide) (by decide)
  have v3 := product (a:=453574036) (b:=453574062) w3 p3 (by decide) (by decide)
  have y2 := advance (a:=1021863457) (b:=1021863460) (d:=40) y1 v3 (by decide) (by decide) (by decide)
  have x4 : Box 1176079022 1176079023 (clock 10 4) := clockBox (by decide) (by decide) (by decide)
  have w4 := product (a:=476858998) (b:=476859023) logBounds x4 (by decide) (by decide)
  have p4 := root (p:=987107105) (q:=987107108) y2 (by decide) (by decide) (by decide)
  have v4 := product (a:=470710905) (b:=470710932) w4 p4 (by decide) (by decide)
  have m2 := advance (a:=1027747343) (b:=1027747347) (d:=80) y2 v4 (by decide) (by decide) (by decide)
  have x5 : Box 1224744871 1224744872 (clock 10 5) := clockBox (by decide) (by decide) (by decide)
  have w5 := product (a:=496591301) (b:=496591327) logBounds x5 (by decide) (by decide)
  have p5 := root (p:=983712480) (q:=983712483) m2 (by decide) (by decide) (by decide)
  have v5 := product (a:=488503060) (b:=488503088) w5 p5 (by decide) (by decide)
  have y3 := advance (a:=1034076033) (b:=1034076038) (d:=40) y2 v5 (by decide) (by decide) (by decide)
  have x6 : Box 1275424500 1275424501 (clock 10 6) := clockBox (by decide) (by decide) (by decide)
  have w6 := product (a:=517140122) (b:=517140149) logBounds x6 (by decide) (by decide)
  have p6 := root (p:=980095770) (q:=980095774) y3 (by decide) (by decide) (by decide)
  have v6 := product (a:=506846846) (b:=506846875) w6 p6 (by decide) (by decide)
  have m3 := advance (a:=1040411618) (b:=1040411624) (d:=80) y3 v6 (by decide) (by decide) (by decide)
  have x7 : Box 1328201239 1328201240 (clock 10 7) := clockBox (by decide) (by decide) (by decide)
  have w7 := product (a:=538539248) (b:=538539276) logBounds x7 (by decide) (by decide)
  have p7 := root (p:=976510421) (q:=976510426) m3 (by decide) (by decide) (by decide)
  have v7 := product (a:=525889187) (b:=525889218) w7 p7 (by decide) (by decide)
  have y4 := advance (a:=1047223262) (b:=1047223269) (d:=40) y3 v7 (by decide) (by decide) (by decide)
  have x8 : Box 1383161867 1383161868 (clock 10 8) := clockBox (by decide) (by decide) (by decide)
  have w8 := product (a:=560823864) (b:=560823893) logBounds x8 (by decide) (by decide)
  have p8 := root (p:=972694432) (q:=972694436) y4 (by decide) (by decide) (by decide)
  have v8 := product (a:=545510249) (b:=545510281) w8 p8 (by decide) (by decide)
  have m4 := advance (a:=1054042140) (b:=1054042148) (d:=80) y4 v8 (by decide) (by decide) (by decide)
  have x9 : Box 1440396751 1440396752 (clock 10 9) := clockBox (by decide) (by decide) (by decide)
  have w9 := product (a:=584030612) (b:=584030642) logBounds x9 (by decide) (by decide)
  have p9 := root (p:=968913960) (q:=968913966) m4 (by decide) (by decide) (by decide)
  have v9 := product (a:=565875413) (b:=565875446) w9 p9 (by decide) (by decide)
  have y5 := advance (a:=1061370147) (b:=1061370156) (d:=40) y4 v9 (by decide) (by decide) (by decide)
  exact y5

theorem fail3 :
    TimePowers.exactY < 1000000 * |RepeatedLogTime.run 3 3 - TimePowers.exactY| := by
  have bound := enclosure3.2
  norm_num [S] at bound
  linarith only [bound, TimePowers.target.1, neg_le_abs (run 3 3 - TimePowers.exactY)]

theorem fail5 :
    TimePowers.exactY < 1000000 * |RepeatedLogTime.run 5 5 - TimePowers.exactY| := by
  have bound := enclosure5.2
  norm_num [S] at bound
  linarith only [bound, TimePowers.target.1, neg_le_abs (run 5 5 - TimePowers.exactY)]

end OddLogTime
#print axioms OddLogTime.fail3
#print axioms OddLogTime.fail5
