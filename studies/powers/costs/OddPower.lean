import TimeGrid
import Accumulation

set_option autoImplicit false
namespace OddPower
noncomputable section
open TimePowers Ordinary TimeGrid

-- The integers enclose real midpoint stages at a scale of one billion.
-- The generator only proposes bounds. Each row is checked with kernel arithmetic.
def result (i : Nat) : Real := match i with
  | 205 => Accumulation.run (coeff (-2/1) 3) 3
  | 215 => Accumulation.run (coeff (-1/1) 3) 3
  | 225 => Accumulation.run (coeff (-1/2) 3) 3
  | 245 => Accumulation.run (coeff (1/2) 3) 3
  | 265 => Accumulation.run (coeff (3/2) 3) 3
  | 275 => Accumulation.run (coeff (2/1) 3) 3
  | 285 => Accumulation.run (coeff (3/1) 3) 3
  | 295 => Accumulation.run (coeff (4/1) 3) 3
  | _ => 0

private theorem cell205 :
    exactY < 1000000 * |Accumulation.run (coeff (-2/1) 3) 3 - exactY| := by
  have hv : 444444443/1000000000 <= (3/2:Real)^(-2/(1:Real)) /\
      (3/2:Real)^(-2/(1:Real)) <= 444444446/1000000000 := by
    apply TimePowers.box (-2) 1 <;> norm_num
  have h0 : Box 444444443 444444446 ((3/2:Real)^(-2/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 11574074 11574075 (gain (-2/1) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-2/1) 3)
  have c0 := TimeGrid.neg (m:=3) (d:=2) 0 1000000000 1000000000 999999999 1000000001 11574073 11574076 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=2) 1 907407407 907407408 1156901858 1156901863 13390067 13390069 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1005787036 1005787039 996543770 996543775 1013343787 1013343790 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=2) 2 814814814 814814816 1359601464 1359601472 15736127 15736130 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=2) 3 722222221 722222223 1629272503 1629272513 18857320 18857323 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 992078215 992078220 1021149521 1021149526 987521126 987521132 1031965788 1031965795 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=3) (d:=2) 4 629629628 629629631 2001576818 2001576835 23166398 23166401 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=3) (d:=2) 5 537037035 537037039 2540935496 2540935528 29408975 29408979 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 981297783 981297790 1043332355 1043332365 974869294 974869303 1060635694 1060635706 s2 c4 c5 (by decide)
  have bound : Box 1060635694 1060635706 (Accumulation.run (coeff (-2/1) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-2/1) 3) 3 - exactY)]

private theorem cell215 :
    exactY < 1000000 * |Accumulation.run (coeff (-1/1) 3) 3 - exactY| := by
  have hv : 666666665/1000000000 <= (3/2:Real)^(-1/(1:Real)) /\
      (3/2:Real)^(-1/(1:Real)) <= 666666668/1000000000 := by
    apply TimePowers.box (-1) 1 <;> norm_num
  have h0 : Box 666666665 666666668 ((3/2:Real)^(-1/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 13888888 13888889 (gain (-1/1) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-1/1) 3)
  have c0 := TimeGrid.neg (m:=2) (d:=1) 0 1000000000 1000000000 999999999 1000000001 13888887 13888890 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=2) (d:=1) 1 944444444 944444445 1121107264 1121107269 15570933 15570935 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1006944443 1006944446 995856341 995856345 1015506412 1015506415 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=2) (d:=1) 2 888888888 888888890 1265624995 1265625004 17578123 17578126 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=2) (d:=1) 3 833333332 833333334 1439999996 1440000006 19999998 20000001 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 990810035 990810040 1024214702 1024214707 985746843 985746849 1035221346 1035221353 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=2) (d:=1) 4 777777776 777777779 1653061218 1653061234 22959182 22959184 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=2) (d:=1) 5 722222220 722222224 1917159752 1917159777 26627217 26627220 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 979445029 979445036 1046464974 1046464983 973117268 973117276 1061132750 1061132761 s2 c4 c5 (by decide)
  have bound : Box 1061132750 1061132761 (Accumulation.run (coeff (-1/1) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-1/1) 3) 3 - exactY)]

private theorem cell225 :
    exactY < 1000000 * |Accumulation.run (coeff (-1/2) 3) 3 - exactY| := by
  have hv : 816496579/1000000000 <= (3/2:Real)^(-1/(2:Real)) /\
      (3/2:Real)^(-1/(2:Real)) <= 816496582/1000000000 := by
    apply TimePowers.box (-1) 2 <;> norm_num
  have h0 : Box 816496579 816496582 ((3/2:Real)^(-1/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 15291951 15291952 (gain (-1/2) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-1/2) 3)
  have c0 := TimeGrid.neg (m:=3) (d:=1) 0 1000000000 1000000000 999999999 1000000001 15291950 15291953 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=1) 1 969416096 969416097 1097663742 1097663749 16785420 16785422 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1007645974 1007645977 995440289 995440294 1016708883 1016708886 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=1) 2 938832193 938832194 1208470569 1208470576 18479872 18479875 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=1) 3 908248289 908248291 1334707901 1334707913 20410287 20410290 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 990106765 990106769 1025857406 1025857411 984799454 984799460 1036808922 1036808929 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=3) (d:=1) 4 877664386 877664388 1479158008 1479158021 22619211 22619214 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=3) (d:=1) 5 847080482 847080485 1645227537 1645227557 25158738 25158741 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 978544910 978544917 1047875878 1047875888 972330908 972330916 1061271540 1061271551 s2 c4 c5 (by decide)
  have bound : Box 1061271540 1061271551 (Accumulation.run (coeff (-1/2) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-1/2) 3) 3 - exactY)]

private theorem cell245 :
    exactY < 1000000 * |Accumulation.run (coeff (1/2) 3) 3 - exactY| := by
  have hv : 1224744870/1000000000 <= (3/2:Real)^(1/(2:Real)) /\
      (3/2:Real)^(1/(2:Real)) <= 1224744873/1000000000 := by
    apply TimePowers.box (1) 2 <;> norm_num
  have h0 : Box 1224744870 1224744873 ((3/2:Real)^(1/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 18728739 18728740 (gain (1/2) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (1/2) 3)
  have c0 := TimeGrid.pos 0 1000000000 1000000000 18728739 18728740 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.pos 1 1037457478 1037457479 19430270 19430272 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1009364369 1009364371 994423129 994423133 1019321909 1019321912 s0 c0 c1 (by decide)
  have c2 := TimeGrid.pos 2 1074914956 1074914958 20131801 20131803 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.pos 3 1112372435 1112372437 20833333 20833335 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 988583103 988583108 1029272888 1029272893 982837409 982837414 1039797688 1039797694 s1 c2 c3 (by decide)
  have c4 := TimeGrid.pos 4 1149829913 1149829916 21534864 21534866 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.pos 5 1187287391 1187287395 22236395 22236397 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 976856317 976856324 1050315921 1050315930 970974955 970974963 1061388670 1061388679 s2 c4 c5 (by decide)
  have bound : Box 1061388670 1061388679 (Accumulation.run (coeff (1/2) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.1, le_abs_self (Accumulation.run (coeff (1/2) 3) 3 - exactY)]

private theorem cell265 :
    exactY < 1000000 * |Accumulation.run (coeff (3/2) 3) 3 - exactY| := by
  have hv : 1837117306/1000000000 <= (3/2:Real)^(3/(2:Real)) /\
      (3/2:Real)^(3/(2:Real)) <= 1837117309/1000000000 := by
    apply TimePowers.box (3) 2 <;> norm_num
  have h0 : Box 1837117306 1837117309 ((3/2:Real)^(3/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 23253258 23253259 (gain (3/2) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (3/2) 3)
  have c0 := TimeGrid.neg (m:=1) (d:=3) 0 1000000000 1000000000 999999999 1000000001 23253257 23253260 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=1) (d:=3) 1 1139519551 1139519552 957398492 957398495 22262634 22262636 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1011626628 1011626631 993088259 993088263 1022108760 1022108763 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=1) (d:=3) 2 1279039102 1279039103 921238456 921238459 21421795 21421797 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=1) (d:=3) 3 1418558653 1418558655 889988169 889988172 20695124 20695126 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 986964956 986964960 1032680040 1032680045 980890500 980890506 1042408410 1042408416 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=1) (d:=3) 4 1558078204 1558078206 862588337 862588340 20057989 20057991 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=1) (d:=3) 5 1697597755 1697597758 838278643 838278646 19492709 19492711 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 975387653 975387660 1052190567 1052190575 969936617 969936624 1061315102 1061315111 s2 c4 c5 (by decide)
  have bound : Box 1061315102 1061315111 (Accumulation.run (coeff (3/2) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (3/2) 3) 3 - exactY)]

private theorem cell275 :
    exactY < 1000000 * |Accumulation.run (coeff (2/1) 3) 3 - exactY| := by
  have hv : 2249999999/1000000000 <= (3/2:Real)^(2/(1:Real)) /\
      (3/2:Real)^(2/(1:Real)) <= 2250000001/1000000000 := by
    apply TimePowers.box (2) 1 <;> norm_num
  have h0 : Box 2249999999 2250000001 ((3/2:Real)^(2/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 26041666 26041667 (gain (2/1) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (2/1) 3)
  have c0 := TimeGrid.neg (m:=1) (d:=2) 0 1000000000 1000000000 999999999 1000000001 26041665 26041668 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=1) (d:=2) 1 1208333333 1208333334 909717651 909717654 23690563 23690565 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1013020832 1013020835 992267970 992267975 1023507386 1023507389 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=1) (d:=2) 2 1416666666 1416666667 840168049 840168052 21879375 21879377 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=1) (d:=2) 3 1624999999 1625000001 784464539 784464542 20428763 20428765 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 986155520 986155525 1034295619 1034295624 979970917 979970923 1043526979 1043526985 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=1) (d:=2) 4 1833333332 1833333334 738548944 738548948 19233044 19233046 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=1) (d:=2) 5 2041666665 2041666668 699854210 699854214 18225369 18225371 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 974760201 974760207 1052900781 1052900789 969544012 969544020 1061197276 1061197285 s2 c4 c5 (by decide)
  have bound : Box 1061197276 1061197285 (Accumulation.run (coeff (2/1) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (2/1) 3) 3 - exactY)]

private theorem cell285 :
    exactY < 1000000 * |Accumulation.run (coeff (3/1) 3) 3 - exactY| := by
  have hv : 3374999999/1000000000 <= (3/2:Real)^(3/(1:Real)) /\
      (3/2:Real)^(3/(1:Real)) <= 3375000001/1000000000 := by
    apply TimePowers.box (3) 1 <;> norm_num
  have h0 : Box 3374999999 3375000001 ((3/2:Real)^(3/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 32986111 32986112 (gain (3/1) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (3/1) 3)
  have c0 := TimeGrid.neg (m:=2) (d:=3) 0 1000000000 1000000000 999999999 1000000001 32986110 32986113 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=2) (d:=3) 1 1395833333 1395833334 800652914 800652918 26410425 26410427 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1016493054 1016493057 990232895 990232900 1026152471 1026152474 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=2) (d:=3) 2 1791666666 1791666667 677894104 677894107 22361090 22361091 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=2) (d:=3) 3 2187499999 2187500001 593427896 593427899 19574878 19574880 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 984629541 984629546 1037161165 1037161170 978345496 978345502 1045303464 1045303470 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=2) (d:=3) 4 2583333332 2583333334 531144922 531144925 17520405 17520406 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=2) (d:=3) 5 2979166665 2979166668 482988509 482988512 15931912 15931914 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 973765905 973765911 1053833850 1053833858 969028858 969028866 1060741946 1060741955 s2 c4 c5 (by decide)
  have bound : Box 1060741946 1060741955 (Accumulation.run (coeff (3/1) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (3/1) 3) 3 - exactY)]

private theorem cell295 :
    exactY < 1000000 * |Accumulation.run (coeff (4/1) 3) 3 - exactY| := by
  have hv : 5062499999/1000000000 <= (3/2:Real)^(4/(1:Real)) /\
      (3/2:Real)^(4/(1:Real)) <= 5062500001/1000000000 := by
    apply TimePowers.box (4) 1 <;> norm_num
  have h0 : Box 5062499999 5062500001 ((3/2:Real)^(4/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 42317708 42317709 (gain (4/1) 3) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (4/1) 3)
  have c0 := TimeGrid.neg (m:=3) (d:=4) 0 1000000000 1000000000 999999999 1000000001 42317707 42317710 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=4) 1 1677083333 1677083334 678553378 678553381 28714823 28714825 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1021158853 1021158856 987515712 987515717 1028356338 1028356341 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=4) 2 2354166666 2354166667 526165168 526165171 22266103 22266105 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=4) 3 3031249999 3031250001 435295003 435295006 18420686 18420688 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 983362904 983362909 1039304167 1039304172 977134612 977134617 1046355827 1046355833 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=3) (d:=4) 4 3708333332 3708333334 374210461 374210465 15835729 15835730 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=3) (d:=4) 5 4385416665 4385416668 329983216 329983219 13964133 13964134 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 973178172 973178179 1054061319 1054061327 968903381 968903389 1059885722 1059885730 s2 c4 c5 (by decide)
  have bound : Box 1059885722 1059885730 (Accumulation.run (coeff (4/1) 3) 3) := s3
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (4/1) 3) 3 - exactY)]

theorem fail (i : Nat) (hi : Membership.mem [205,215,225,245,265,275,285,295] i) :
    exactY < 1000000 * |result i - exactY| := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact cell205
  next => exact cell215
  next => exact cell225
  next => exact cell245
  next => exact cell265
  next => exact cell275
  next => exact cell285
  next => exact cell295

end
end OddPower

#print axioms OddPower.fail
