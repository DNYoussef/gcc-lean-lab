import TimeGrid
import Accumulation

set_option autoImplicit false
namespace PowerRows
noncomputable section
open TimePowers Ordinary TimeGrid

-- The integers enclose real midpoint stages at a scale of one billion.
-- The generator only proposes bounds. Each row is checked with kernel arithmetic.
def result (i : Nat) : Real := match i with
  | 21 => Accumulation.run (coeff (-2/1) 2) 2
  | 22 => Accumulation.run (coeff (-2/1) 4) 4
  | 61 => Accumulation.run (coeff (-1/1) 2) 2
  | 62 => Accumulation.run (coeff (-1/1) 4) 4
  | 101 => Accumulation.run (coeff (-1/2) 2) 2
  | 102 => Accumulation.run (coeff (-1/2) 4) 4
  | 181 => Accumulation.run (coeff (1/2) 2) 2
  | 182 => Accumulation.run (coeff (1/2) 4) 4
  | 261 => Accumulation.run (coeff (3/2) 2) 2
  | 262 => Accumulation.run (coeff (3/2) 4) 4
  | 301 => Accumulation.run (coeff (2/1) 2) 2
  | 302 => Accumulation.run (coeff (2/1) 4) 4
  | 341 => Accumulation.run (coeff (3/1) 2) 2
  | 342 => Accumulation.run (coeff (3/1) 4) 4
  | 381 => Accumulation.run (coeff (4/1) 2) 2
  | 382 => Accumulation.run (coeff (4/1) 4) 4
  | _ => 0

private theorem cell21 :
    exactY < 1000000 * |Accumulation.run (coeff (-2/1) 2) 2 - exactY| := by
  have hv : 444444443/1000000000 <= (3/2:Real)^(-2/(1:Real)) /\
      (3/2:Real)^(-2/(1:Real)) <= 444444446/1000000000 := by
    apply TimePowers.box (-2) 1 <;> norm_num
  have h0 : Box 444444443 444444446 ((3/2:Real)^(-2/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 17361111 17361112 (gain (-2/1) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-2/1) 2)
  have c0 := TimeGrid.neg (m:=3) (d:=2) 0 1000000000 1000000000 999999999 1000000001 17361110 17361113 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=2) 1 861111110 861111112 1251443391 1251443399 21726447 21726450 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1008680554 1008680557 994827563 994827568 1021614068 1021614072 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=2) 2 722222221 722222223 1629272503 1629272513 28285980 28285983 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=2) 3 583333332 583333335 2244526860 2244526880 38967479 38967483 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 987251676 987251681 1035576758 1035576765 979243327 979243334 1059772711 1059772720 s1 c2 c3 (by decide)
  have bound : Box 1059772711 1059772720 (Accumulation.run (coeff (-2/1) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-2/1) 2) 2 - exactY)]

private theorem cell22 :
    exactY < 1000000 * |Accumulation.run (coeff (-2/1) 4) 4 - exactY| := by
  have hv : 444444443/1000000000 <= (3/2:Real)^(-2/(1:Real)) /\
      (3/2:Real)^(-2/(1:Real)) <= 444444446/1000000000 := by
    apply TimePowers.box (-2) 1 <;> norm_num
  have h0 : Box 444444443 444444446 ((3/2:Real)^(-2/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 8680555 8680556 (gain (-2/1) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-2/1) 4)
  have c0 := TimeGrid.neg (m:=3) (d:=2) 0 1000000000 1000000000 999999999 1000000001 8680554 8680557 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=2) 1 930555555 930555556 1114003460 1114003465 9670168 9670170 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1004340276 1004340279 997404839 997404844 1009645072 1009645075 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=2) 2 861111110 861111112 1251443391 1251443399 10863223 10863225 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=2) 3 791666666 791666668 1419666909 1419666918 12323496 12323499 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 994257237 994257241 1015045491 1015045496 991079959 991079965 1021858641 1021858648 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=3) (d:=2) 4 722222221 722222223 1629272503 1629272513 14142989 14142992 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=3) (d:=2) 5 652777776 652777779 1896059476 1896059492 16458848 16458851 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 987109893 987109900 1028838983 1028838992 983086088 983086096 1038039105 1038039116 s2 c4 c5 (by decide)
  have c6 := TimeGrid.neg (m:=3) (d:=2) 6 583333332 583333335 2244526860 2244526880 19483738 19483742 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.neg (m:=3) (d:=2) 7 513888887 513888891 2714539438 2714539473 23563708 23563712 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 977848937 977848946 1047565181 1047565195 972503925 972503936 1060954903 1060954919 s3 c6 c7 (by decide)
  have bound : Box 1060954903 1060954919 (Accumulation.run (coeff (-2/1) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-2/1) 4) 4 - exactY)]

private theorem cell61 :
    exactY < 1000000 * |Accumulation.run (coeff (-1/1) 2) 2 - exactY| := by
  have hv : 666666665/1000000000 <= (3/2:Real)^(-1/(1:Real)) /\
      (3/2:Real)^(-1/(1:Real)) <= 666666668/1000000000 := by
    apply TimePowers.box (-1) 1 <;> norm_num
  have h0 : Box 666666665 666666668 ((3/2:Real)^(-1/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 20833333 20833334 (gain (-1/1) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-1/1) 2)
  have c0 := TimeGrid.neg (m:=2) (d:=1) 0 1000000000 1000000000 999999999 1000000001 20833332 20833335 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=2) (d:=1) 1 916666666 916666667 1190082642 1190082648 24793387 24793390 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1010416665 1010416668 993801615 993801620 1024639708 1024639712 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=2) (d:=1) 2 833333332 833333334 1439999996 1440000006 29999999 30000002 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=2) (d:=1) 3 749999998 750000001 1777777772 1777777789 37037036 37037039 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 985501499 985501504 1039422229 1039422236 977068017 977068024 1060827411 1060827419 s1 c2 c3 (by decide)
  have bound : Box 1060827411 1060827419 (Accumulation.run (coeff (-1/1) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-1/1) 2) 2 - exactY)]

private theorem cell62 :
    exactY < 1000000 * |Accumulation.run (coeff (-1/1) 4) 4 - exactY| := by
  have hv : 666666665/1000000000 <= (3/2:Real)^(-1/(1:Real)) /\
      (3/2:Real)^(-1/(1:Real)) <= 666666668/1000000000 := by
    apply TimePowers.box (-1) 1 <;> norm_num
  have h0 : Box 666666665 666666668 ((3/2:Real)^(-1/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 10416666 10416667 (gain (-1/1) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-1/1) 4)
  have c0 := TimeGrid.neg (m:=2) (d:=1) 0 1000000000 1000000000 999999999 1000000001 10416665 10416668 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=2) (d:=1) 1 958333333 958333334 1088846878 1088846883 11342154 11342156 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1005208332 1005208335 996887960 996887965 1011306856 1011306859 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=2) (d:=1) 2 916666666 916666667 1190082642 1190082648 12396693 12396695 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=2) (d:=1) 3 874999999 875000001 1306122444 1306122453 13605441 13605443 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 993276653 993276658 1017463528 1017463533 989666085 989666091 1024771699 1024771705 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=2) (d:=1) 4 833333332 833333334 1439999996 1440000006 14999998 15000001 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=2) (d:=1) 5 791666665 791666668 1595567860 1595567875 16620497 16620500 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 985425336 985425342 1032162388 1032162396 981185631 981185639 1041079491 1041079501 s2 c4 c5 (by decide)
  have c6 := TimeGrid.neg (m:=2) (d:=1) 6 749999998 750000001 1777777772 1777777789 18518517 18518520 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.neg (m:=2) (d:=1) 7 708333331 708333335 1993079574 1993079599 20761244 20761247 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 976134499 976134508 1050117772 1050117785 971084878 971084888 1061240421 1061240435 s3 c6 c7 (by decide)
  have bound : Box 1061240421 1061240435 (Accumulation.run (coeff (-1/1) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-1/1) 4) 4 - exactY)]

private theorem cell101 :
    exactY < 1000000 * |Accumulation.run (coeff (-1/2) 2) 2 - exactY| := by
  have hv : 816496579/1000000000 <= (3/2:Real)^(-1/(2:Real)) /\
      (3/2:Real)^(-1/(2:Real)) <= 816496582/1000000000 := by
    apply TimePowers.box (-1) 2 <;> norm_num
  have h0 : Box 816496579 816496582 ((3/2:Real)^(-1/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 22937927 22937928 (gain (-1/2) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-1/2) 2)
  have c0 := TimeGrid.neg (m:=3) (d:=1) 0 1000000000 1000000000 999999999 1000000001 22937926 22937929 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=1) 1 954124144 954124146 1151291609 1151291619 26408242 26408245 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1011468962 1011468965 993181136 993181141 1026228167 1026228171 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=1) 2 908248289 908248291 1334707901 1334707913 30615432 30615435 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=1) 3 862372434 862372437 1559248726 1559248745 35765933 35765936 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 984585963 984585969 1041299929 1041299935 976010511 976010517 1061136093 1061136101 s1 c2 c3 (by decide)
  have bound : Box 1061136093 1061136101 (Accumulation.run (coeff (-1/2) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-1/2) 2) 2 - exactY)]

private theorem cell102 :
    exactY < 1000000 * |Accumulation.run (coeff (-1/2) 4) 4 - exactY| := by
  have hv : 816496579/1000000000 <= (3/2:Real)^(-1/(2:Real)) /\
      (3/2:Real)^(-1/(2:Real)) <= 816496582/1000000000 := by
    apply TimePowers.box (-1) 2 <;> norm_num
  have h0 : Box 816496579 816496582 ((3/2:Real)^(-1/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 11468963 11468964 (gain (-1/2) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (-1/2) 4)
  have c0 := TimeGrid.neg (m:=3) (d:=1) 0 1000000000 1000000000 999999999 1000000001 11468962 11468965 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=1) 1 977062072 977062073 1072095648 1072095654 12295825 12295827 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1005734480 1005734483 996575015 996575020 1012253711 1012253715 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=1) 2 954124144 954124146 1151291609 1151291619 13204120 13204123 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=1) 3 931186217 931186219 1238483940 1238483951 14204126 14204128 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 992719086 992719091 1018807701 1018807708 988882443 988882450 1026299921 1026299928 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=3) (d:=1) 4 908248289 908248291 1334707901 1334707913 15307715 15307718 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=3) (d:=1) 5 885310361 885310364 1441163832 1441163850 16528654 16528657 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 984544658 984544665 1033835485 1033835495 980232587 980232595 1042501846 1042501857 s2 c4 c5 (by decide)
  have c6 := TimeGrid.neg (m:=3) (d:=1) 6 862372434 862372437 1559248726 1559248745 17882965 17882968 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.neg (m:=3) (d:=1) 7 839434506 839434510 1690594848 1690594875 19389369 19389372 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 975335197 975335206 1051222788 1051222802 970472282 970472293 1061318691 1061318706 s3 c6 c7 (by decide)
  have bound : Box 1061318691 1061318706 (Accumulation.run (coeff (-1/2) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (-1/2) 4) 4 - exactY)]

private theorem cell181 :
    exactY < 1000000 * |Accumulation.run (coeff (1/2) 2) 2 - exactY| := by
  have hv : 1224744870/1000000000 <= (3/2:Real)^(1/(2:Real)) /\
      (3/2:Real)^(1/(2:Real)) <= 1224744873/1000000000 := by
    apply TimePowers.box (1) 2 <;> norm_num
  have h0 : Box 1224744870 1224744873 ((3/2:Real)^(1/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 28093108 28093110 (gain (1/2) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (1/2) 2)
  have c0 := TimeGrid.pos 0 1000000000 1000000000 28093108 28093110 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.pos 1 1056186217 1056186219 29671553 29671556 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1014046553 1014046556 991665633 991665638 1029424259 1029424263 s0 c0 c1 (by decide)
  have c2 := TimeGrid.pos 2 1112372435 1112372437 31249998 31250002 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.pos 3 1168558652 1168558655 32828444 32828447 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 982750694 982750699 1044779737 1044779744 974058752 974058759 1061401092 1061401100 s1 c2 c3 (by decide)
  have bound : Box 1061401092 1061401100 (Accumulation.run (coeff (1/2) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.1, le_abs_self (Accumulation.run (coeff (1/2) 2) 2 - exactY)]

private theorem cell182 :
    exactY < 1000000 * |Accumulation.run (coeff (1/2) 4) 4 - exactY| := by
  have hv : 1224744870/1000000000 <= (3/2:Real)^(1/(2:Real)) /\
      (3/2:Real)^(1/(2:Real)) <= 1224744873/1000000000 := by
    apply TimePowers.box (1) 2 <;> norm_num
  have h0 : Box 1224744870 1224744873 ((3/2:Real)^(1/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 14046554 14046555 (gain (1/2) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (1/2) 4)
  have c0 := TimeGrid.pos 0 1000000000 1000000000 14046554 14046555 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.pos 1 1028093108 1028093110 14441165 14441167 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1007023276 1007023278 995809565 995809569 1014380650 1014380653 s0 c0 c1 (by decide)
  have c2 := TimeGrid.pos 2 1056186217 1056186219 14835776 14835778 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.pos 3 1084279326 1084279328 15230388 15230390 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 991469651 991469656 1021735260 1021735265 987181412 987181418 1029415805 1029415811 s1 c2 c3 (by decide)
  have c4 := TimeGrid.pos 4 1112372435 1112372437 15624999 15625001 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.pos 5 1140465543 1140465546 16019610 16019613 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 982755535 982755542 1037093582 1037093590 978383747 978383754 1045089131 1045089141 s2 c4 c5 (by decide)
  have c6 := TimeGrid.pos 6 1168558652 1168558655 16414222 16414224 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.pos 7 1196651761 1196651764 16808833 16808835 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 973885721 973885729 1053081919 1053081931 969443945 969443955 1061384352 1061384365 s3 c6 c7 (by decide)
  have bound : Box 1061384352 1061384365 (Accumulation.run (coeff (1/2) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.1, le_abs_self (Accumulation.run (coeff (1/2) 4) 4 - exactY)]

private theorem cell261 :
    exactY < 1000000 * |Accumulation.run (coeff (3/2) 2) 2 - exactY| := by
  have hv : 1837117306/1000000000 <= (3/2:Real)^(3/(2:Real)) /\
      (3/2:Real)^(3/(2:Real)) <= 1837117309/1000000000 := by
    apply TimePowers.box (3) 2 <;> norm_num
  have h0 : Box 1837117306 1837117309 ((3/2:Real)^(3/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 34879887 34879888 (gain (3/2) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (3/2) 2)
  have c0 := TimeGrid.neg (m:=1) (d:=3) 0 1000000000 1000000000 999999999 1000000001 34879886 34879889 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=1) (d:=3) 1 1209279326 1209279328 938622851 938622855 32739058 32739061 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1017439942 1017439945 989679852 989679857 1032401186 1032401190 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=1) (d:=3) 2 1418558653 1418558655 889988169 889988172 31042686 31042688 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=1) (d:=3) 3 1627837979 1627837982 850086149 850086153 29650908 29650910 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 981049456 981049462 1047628391 1047628397 972468723 972468729 1061235766 1061235773 s1 c2 c3 (by decide)
  have bound : Box 1061235766 1061235773 (Accumulation.run (coeff (3/2) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (3/2) 2) 2 - exactY)]

private theorem cell262 :
    exactY < 1000000 * |Accumulation.run (coeff (3/2) 4) 4 - exactY| := by
  have hv : 1837117306/1000000000 <= (3/2:Real)^(3/(2:Real)) /\
      (3/2:Real)^(3/(2:Real)) <= 1837117309/1000000000 := by
    apply TimePowers.box (3) 2 <;> norm_num
  have h0 : Box 1837117306 1837117309 ((3/2:Real)^(3/(2:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 17439943 17439944 (gain (3/2) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (3/2) 4)
  have c0 := TimeGrid.neg (m:=1) (d:=3) 0 1000000000 1000000000 999999999 1000000001 17439942 17439945 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=1) (d:=3) 1 1104639663 1104639664 967371128 967371132 16870897 16870899 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1008719970 1008719973 994804239 994804244 1016783239 1016783242 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=1) (d:=3) 2 1209279326 1209279328 938622851 938622855 16369529 16369531 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=1) (d:=3) 3 1313918989 1313918991 913013367 913013371 15922901 15922903 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 990063321 990063326 1024886674 1024886679 985359006 985359012 1032473012 1032473018 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=1) (d:=3) 4 1418558653 1418558655 889988169 889988172 15521342 15521344 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=1) (d:=3) 5 1523198316 1523198319 869122878 869122881 15157453 15157455 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 981008505 981008512 1040086296 1040086304 976693669 976693677 1047277200 1047277209 s2 c4 c5 (by decide)
  have c6 := TimeGrid.neg (m:=1) (d:=3) 6 1627837979 1627837982 850086149 850086153 14825453 14825455 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.neg (m:=1) (d:=3) 7 1732477642 1732477646 832614787 832614790 14520754 14520756 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 972664371 972664379 1054487294 1054487305 968668520 968668529 1061342997 1061343009 s3 c6 c7 (by decide)
  have bound : Box 1061342997 1061343009 (Accumulation.run (coeff (3/2) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (3/2) 4) 4 - exactY)]

private theorem cell301 :
    exactY < 1000000 * |Accumulation.run (coeff (2/1) 2) 2 - exactY| := by
  have hv : 2249999999/1000000000 <= (3/2:Real)^(2/(1:Real)) /\
      (3/2:Real)^(2/(1:Real)) <= 2250000001/1000000000 := by
    apply TimePowers.box (2) 1 <;> norm_num
  have h0 : Box 2249999999 2250000001 ((3/2:Real)^(2/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 39062499 39062501 (gain (2/1) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (2/1) 2)
  have c0 := TimeGrid.neg (m:=1) (d:=2) 0 1000000000 1000000000 999999999 1000000001 39062498 39062502 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=1) (d:=2) 1 1312499999 1312500001 872871559 872871563 34096544 34096547 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1019531248 1019531252 988461307 988461312 1033703114 1033703118 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=1) (d:=2) 2 1624999999 1625000001 784464539 784464542 30643145 30643147 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=1) (d:=2) 3 1937499999 1937500001 718421206 718421210 28063327 28063330 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 980307902 980307908 1048722972 1048722978 971859600 971859607 1060976727 1060976735 s1 c2 c3 (by decide)
  have bound : Box 1060976727 1060976735 (Accumulation.run (coeff (2/1) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (2/1) 2) 2 - exactY)]

private theorem cell302 :
    exactY < 1000000 * |Accumulation.run (coeff (2/1) 4) 4 - exactY| := by
  have hv : 2249999999/1000000000 <= (3/2:Real)^(2/(1:Real)) /\
      (3/2:Real)^(2/(1:Real)) <= 2250000001/1000000000 := by
    apply TimePowers.box (2) 1 <;> norm_num
  have h0 : Box 2249999999 2250000001 ((3/2:Real)^(2/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 19531249 19531251 (gain (2/1) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (2/1) 4)
  have c0 := TimeGrid.neg (m:=1) (d:=2) 0 1000000000 1000000000 999999999 1000000001 19531248 19531252 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=1) (d:=2) 1 1156249999 1156250001 929981108 929981112 18163692 18163695 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1009765623 1009765627 994186015 994186020 1018058088 1018058092 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=1) (d:=2) 2 1312499999 1312500001 872871559 872871563 17048271 17048274 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=1) (d:=2) 3 1468749999 1468750001 825136995 825136999 16115956 16115958 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 989319258 989319264 1026491179 1026491185 984434589 984434596 1033923192 1033923199 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=1) (d:=2) 4 1624999999 1625000001 784464539 784464542 15321572 15321574 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=1) (d:=2) 5 1781249999 1781250001 749268648 749268651 14634152 14634155 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 980182696 980182703 1041432161 1041432170 975936152 975936160 1048205189 1048205201 s2 c4 c5 (by decide)
  have c6 := TimeGrid.neg (m:=1) (d:=2) 6 1937499999 1937500001 718421206 718421210 14031663 14031665 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.neg (m:=1) (d:=2) 7 2093749999 2093750001 691094739 691094742 13497943 13497945 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 972147611 972147620 1055025612 1055025626 968371935 968371945 1061276218 1061276233 s3 c6 c7 (by decide)
  have bound : Box 1061276218 1061276233 (Accumulation.run (coeff (2/1) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (2/1) 4) 4 - exactY)]

private theorem cell341 :
    exactY < 1000000 * |Accumulation.run (coeff (3/1) 2) 2 - exactY| := by
  have hv : 3374999999/1000000000 <= (3/2:Real)^(3/(1:Real)) /\
      (3/2:Real)^(3/(1:Real)) <= 3375000001/1000000000 := by
    apply TimePowers.box (3) 1 <;> norm_num
  have h0 : Box 3374999999 3375000001 ((3/2:Real)^(3/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 49479166 49479167 (gain (3/1) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (3/1) 2)
  have c0 := TimeGrid.neg (m:=2) (d:=3) 0 1000000000 1000000000 999999999 1000000001 49479165 49479168 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=2) (d:=3) 1 1593749999 1593750001 732914309 732914312 36263988 36263990 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1024739582 1024739585 985443868 985443873 1035736124 1035736127 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=2) (d:=3) 2 2187499999 2187500001 593427896 593427899 29362317 29362319 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=2) (d:=3) 3 2781249999 2781250001 505638320 505638323 25018562 25018564 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 979152922 979152927 1050111223 1050111228 971088516 971088521 1060031362 1060031368 s1 c2 c3 (by decide)
  have bound : Box 1060031362 1060031368 (Accumulation.run (coeff (3/1) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (3/1) 2) 2 - exactY)]

private theorem cell342 :
    exactY < 1000000 * |Accumulation.run (coeff (3/1) 4) 4 - exactY| := by
  have hv : 3374999999/1000000000 <= (3/2:Real)^(3/(1:Real)) /\
      (3/2:Real)^(3/(1:Real)) <= 3375000001/1000000000 := by
    apply TimePowers.box (3) 1 <;> norm_num
  have h0 : Box 3374999999 3375000001 ((3/2:Real)^(3/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 24739583 24739584 (gain (3/1) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (3/1) 4)
  have c0 := TimeGrid.neg (m:=2) (d:=3) 0 1000000000 1000000000 999999999 1000000001 24739582 24739585 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=2) (d:=3) 1 1296874999 1296875001 840881091 840881095 20803047 20803049 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1012369790 1012369793 992650790 992650794 1020650161 1020650164 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=2) (d:=3) 2 1593749999 1593750001 732914309 732914312 18131994 18131996 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=2) (d:=3) 3 1890624999 1890625001 654028090 654028093 16180382 16180383 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 987810990 987810994 1029605652 1029605657 982646807 982646813 1036549761 1036549766 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=2) (d:=3) 4 2187499999 2187500001 593427896 593427899 14681158 14681160 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=2) (d:=3) 5 2484374999 2484375001 545157384 545157387 13486966 13486967 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 978691699 978691704 1043733924 1043733931 974644234 974644241 1049694754 1049694761 s2 c4 c5 (by decide)
  have c6 := TimeGrid.neg (m:=2) (d:=3) 6 2781249999 2781250001 505638320 505638323 12509281 12509282 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.neg (m:=2) (d:=3) 7 3078124999 3078125001 472580536 472580539 11691445 11691446 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 971319665 971319672 1055770009 1055770017 967962215 967962223 1061011630 1061011640 s3 c6 c7 (by decide)
  have bound : Box 1061011630 1061011640 (Accumulation.run (coeff (3/1) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (3/1) 4) 4 - exactY)]

private theorem cell381 :
    exactY < 1000000 * |Accumulation.run (coeff (4/1) 2) 2 - exactY| := by
  have hv : 5062499999/1000000000 <= (3/2:Real)^(4/(1:Real)) /\
      (3/2:Real)^(4/(1:Real)) <= 5062500001/1000000000 := by
    apply TimePowers.box (4) 1 <;> norm_num
  have h0 : Box 5062499999 5062500001 ((3/2:Real)^(4/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 63476562 63476563 (gain (4/1) 2) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (4/1) 2)
  have c0 := TimeGrid.neg (m:=3) (d:=4) 0 1000000000 1000000000 999999999 1000000001 63476561 63476564 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=4) 1 2015624999 2015625001 591143198 591143201 37523737 37523739 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1031738280 1031738283 981427611 981427616 1036826831 1036826834 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=4) 2 3031249999 3031250001 435295003 435295006 27631030 27631031 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=4) 3 4046874999 4046875001 350477511 350477514 22247107 22247108 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 978534771 978534775 1050345792 1050345797 970958389 970958394 1058427846 1058427851 s1 c2 c3 (by decide)
  have bound : Box 1058427846 1058427851 (Accumulation.run (coeff (4/1) 2) 2) := s2
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (4/1) 2) 2 - exactY)]

private theorem cell382 :
    exactY < 1000000 * |Accumulation.run (coeff (4/1) 4) 4 - exactY| := by
  have hv : 5062499999/1000000000 <= (3/2:Real)^(4/(1:Real)) /\
      (3/2:Real)^(4/(1:Real)) <= 5062500001/1000000000 := by
    apply TimePowers.box (4) 1 <;> norm_num
  have h0 : Box 5062499999 5062500001 ((3/2:Real)^(4/(1:Real))) := by
    unfold Box
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have hh : Box 31738281 31738282 (gain (4/1) 4) := by
    unfold Box gain H
    unfold S
    push_cast
    constructor <;> linarith only [hv.1,hv.2]
  have s0 := Accumulation.start (coeff (4/1) 4)
  have c0 := TimeGrid.neg (m:=3) (d:=4) 0 1000000000 1000000000 999999999 1000000001 31738280 31738283 h0 hh (by norm_num) (by decide)
  have c1 := TimeGrid.neg (m:=3) (d:=4) 1 1507812499 1507812501 734919032 734919036 23325066 23325068 h0 hh (by norm_num) (by decide)
  have s1 := Accumulation.step 999999999 1000000001 1015869139 1015869142 990597752 990597757 1023105757 1023105761 s0 c0 c1 (by decide)
  have c2 := TimeGrid.neg (m:=3) (d:=4) 2 2015624999 2015625001 591143198 591143201 18761868 18761870 h0 hh (by norm_num) (by decide)
  have c3 := TimeGrid.neg (m:=3) (d:=4) 3 2523437499 2523437501 499465602 499465605 15852179 15852181 h0 hh (by norm_num) (by decide)
  have s2 := Accumulation.step 986387775 986387781 1032358995 1032359001 981073511 981073518 1038657909 1038657916 s1 c2 c3 (by decide)
  have c4 := TimeGrid.neg (m:=3) (d:=4) 4 3031249999 3031250001 435295003 435295006 13815515 13815516 h0 hh (by norm_num) (by decide)
  have c5 := TimeGrid.neg (m:=3) (d:=4) 5 3539062499 3539062501 387555428 387555431 12300343 12300344 h0 hh (by norm_num) (by decide)
  have s3 := Accumulation.step 977499352 977499359 1045410237 1045410246 973706228 973706236 1050634829 1050634838 s2 c4 c5 (by decide)
  have c6 := TimeGrid.neg (m:=3) (d:=4) 6 4046874999 4046875001 350477511 350477514 11123553 11123555 h0 hh (by norm_num) (by decide)
  have c7 := TimeGrid.neg (m:=3) (d:=4) 7 4554687499 4554687501 320742167 320742170 10179805 10179806 h0 hh (by norm_num) (by decide)
  have s4 := Accumulation.step 970798107 970798115 1056034191 1056034202 967816917 967816926 1060487016 1060487027 s3 c6 c7 (by decide)
  have bound : Box 1060487016 1060487027 (Accumulation.run (coeff (4/1) 4) 4) := s4
  norm_num [Ordinary.Box, S] at bound
  linarith only [target.1, target.2, bound.2, neg_le_abs (Accumulation.run (coeff (4/1) 4) 4 - exactY)]

theorem fail (i : Nat) (hi : Membership.mem [21,22,61,62,101,102,181,182,261,262,301,302,341,342,381,382] i) :
    exactY < 1000000 * |result i - exactY| := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact cell21
  next => exact cell22
  next => exact cell61
  next => exact cell62
  next => exact cell101
  next => exact cell102
  next => exact cell181
  next => exact cell182
  next => exact cell261
  next => exact cell262
  next => exact cell301
  next => exact cell302
  next => exact cell341
  next => exact cell342
  next => exact cell381
  next => exact cell382

end
end PowerRows

#print axioms PowerRows.fail
