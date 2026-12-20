import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def part0_0 : Batch :=
  ⟨3,13,2,5,[⟨4,2,384⟩,⟨5,3,425⟩,⟨6,2,458⟩,⟨10,3,487⟩,⟨13,4,570⟩]⟩
theorem ok_part0_0 : test part0_0 = true := by decide +kernel

def part0_1 : Batch :=
  ⟨13,62,3,11,[⟨18,4,615⟩,⟨19,3,671⟩,⟨33,5,681⟩,⟨35,4,779⟩,⟨48,6,789⟩,⟨52,5,846⟩,⟨62,7,861⟩]⟩
theorem ok_part0_1 : test part0_1 = true := by decide +kernel

def part0_2 : Batch :=
  ⟨62,171,5,18,[⟨70,6,893⟩,⟨98,8,915⟩,⟨139,10,976⟩,⟨158,10,1040⟩,⟨171,11,1064⟩]⟩
theorem ok_part0_2 : test part0_2 = true := by decide +kernel

def part0_3 : Batch :=
  ⟨171,665,7,36,[⟨221,13,1078⟩,⟨278,15,1125⟩,⟨319,16,1167⟩,⟨417,20,1193⟩,⟨474,21,1242⟩,⟨495,25,1266⟩,⟨496,20,1274⟩,⟨618,26,1274⟩,⟨665,29,1315⟩]⟩
theorem ok_part0_3 : test part0_3 = true := by decide +kernel

def part0_4 : Batch :=
  ⟨665,1098,11,46,[⟨858,34,1328⟩,⟨914,33,1375⟩,⟨1098,43,1387⟩]⟩
theorem ok_part0_4 : test part0_4 = true := by decide +kernel

def part0_5 : Batch :=
  ⟨1098,2456,13,70,[⟨1420,48,1421⟩,⟨1800,57,1468⟩,⟨2044,61,1512⟩,⟨2456,75,1535⟩]⟩
theorem ok_part0_5 : test part0_5 = true := by decide +kernel

def part0_6 : Batch :=
  ⟨2456,3429,17,82,[⟨2923,81,1569⟩,⟨3429,92,1601⟩]⟩
theorem ok_part0_6 : test part0_6 = true := by decide +kernel

def part0_7 : Batch :=
  ⟨3429,6083,19,110,[⟨4484,115,1631⟩,⟨5172,125,1680⟩,⟨6083,146,1707⟩]⟩
theorem ok_part0_7 : test part0_7 = true := by decide +kernel

def part0_8 : Batch :=
  ⟨6083,12194,23,156,[⟨7740,175,1737⟩,⟨9625,207,1781⟩,⟨11764,242,1821⟩,⟨12194,257,1858⟩]⟩
theorem ok_part0_8 : test part0_8 = true := by decide +kernel

def part0_9 : Batch :=
  ⟨12194,14895,29,172,[⟨14532,285,1865⟩,⟨14895,314,1897⟩]⟩
theorem ok_part0_9 : test part0_9 = true := by decide +kernel

def part0_10 : Batch :=
  ⟨14895,25326,31,225,[⟨18350,346,1902⟩,⟨21959,398,1940⟩,⟨25135,440,1974⟩,⟨25326,478,1999⟩]⟩
theorem ok_part0_10 : test part0_10 = true := by decide +kernel

def part0_11 : Batch :=
  ⟨25326,34460,37,262,[⟨29320,500,2000⟩,⟨34153,567,2027⟩,⟨34460,612,2055⟩]⟩
theorem ok_part0_11 : test part0_11 = true := by decide +kernel

def part0_12 : Batch :=
  ⟨34460,39753,41,281,[⟨39265,633,2057⟩,⟨39753,718,2081⟩]⟩
theorem ok_part0_12 : test part0_12 = true := by decide +kernel

def part0_13 : Batch :=
  ⟨39753,51911,43,322,[⟨47007,739,2083⟩,⟨51911,832,2114⟩]⟩
theorem ok_part0_13 : test part0_13 = true := by decide +kernel

def part0_14 : Batch :=
  ⟨51911,74438,47,385,[⟨61639,925,2132⟩,⟨71055,1035,2164⟩,⟨74438,1116,2190⟩]⟩
theorem ok_part0_14 : test part0_14 = true := by decide +kernel

def part0_15 : Batch :=
  ⟨74438,102689,53,453,[⟨86274,1217,2199⟩,⟨96106,1323,2226⟩,⟨102689,1424,2246⟩]⟩
theorem ok_part0_15 : test part0_15 = true := by decide +kernel

def part0_16 : Batch :=
  ⟨102689,113490,59,476,[⟨113390,1517,2258⟩,⟨113490,1705,2277⟩]⟩
theorem ok_part0_16 : test part0_16 = true := by decide +kernel

def part0_17 : Batch :=
  ⟨113490,150381,61,548,[⟨131344,1728,2277⟩,⟨143816,1848,2304⟩,⟨150381,2000,2321⟩]⟩
theorem ok_part0_17 : test part0_17 = true := by decide +kernel

def part0_18 : Batch :=
  ⟨150381,178955,67,598,[⟨168504,2119,2329⟩,⟨178955,2292,2350⟩]⟩
theorem ok_part0_18 : test part0_18 = true := by decide +kernel

def part0_19 : Batch :=
  ⟨178955,194508,71,623,[⟨194508,2467,2361⟩]⟩
theorem ok_part0_19 : test part0_19 = true := by decide +kernel

def part0_20 : Batch :=
  ⟨194508,246519,73,702,[⟨218741,2643,2376⟩,⟨242285,2874,2398⟩,⟨246519,3048,2417⟩]⟩
theorem ok_part0_20 : test part0_20 = true := by decide +kernel

def part0_21 : Batch :=
  ⟨246519,285893,79,756,[⟨275684,3211,2420⟩,⟨285893,3418,2441⟩]⟩
theorem ok_part0_21 : test part0_21 = true := by decide +kernel

def part0_22 : Batch :=
  ⟨285893,352484,83,839,[⟨320493,3648,2448⟩,⟨352379,3943,2469⟩,⟨352484,4272,2486⟩]⟩
theorem ok_part0_22 : test part0_22 = true := by decide +kernel

def part0_23 : Batch :=
  ⟨352484,456336,89,955,[⟨386604,4267,2486⟩,⟨418637,4558,2503⟩,⟨446721,4806,2518⟩,⟨456336,5042,2530⟩]⟩
theorem ok_part0_23 : test part0_23 = true := by decide +kernel

def part0_24 : Batch :=
  ⟨456336,515150,97,1015,[⟨495625,5265,2534⟩,⟨499999,5493,2549⟩,⟨515150,5548,2551⟩]⟩
theorem ok_part0_24 : test part0_24 = true := by decide +kernel

def part0_25 : Batch :=
  ⟨515150,546363,101,1045,[⟨546363,5806,2556⟩]⟩
theorem ok_part0_25 : test part0_25 = true := by decide +kernel

def part0_26 : Batch :=
  ⟨546363,612521,103,1106,[⟨594788,6157,2567⟩,⟨612521,6570,2583⟩]⟩
theorem ok_part0_26 : test part0_26 = true := by decide +kernel

def part0_27 : Batch :=
  ⟨612521,647514,107,1137,[⟨647514,6848,2588⟩]⟩
theorem ok_part0_27 : test part0_27 = true := by decide +kernel

def part0_28 : Batch :=
  ⟨647514,721448,109,1201,[⟨716405,7240,2598⟩,⟨721448,7744,2617⟩]⟩
theorem ok_part0_28 : test part0_28 = true := by decide +kernel

def batch0 : List Batch := [part0_0,part0_1,part0_2,part0_3,part0_4,part0_5,part0_6,part0_7,part0_8,part0_9,part0_10,part0_11,part0_12,part0_13,part0_14,part0_15,part0_16,part0_17,part0_18,part0_19,part0_20,part0_21,part0_22,part0_23,part0_24,part0_25,part0_26,part0_27,part0_28]
theorem checked0 : run 721448 3 batch0 = true := by
  simp only [batch0,run,ok_part0_0,ok_part0_1,ok_part0_2,ok_part0_3,ok_part0_4,ok_part0_5,ok_part0_6,ok_part0_7,ok_part0_8,ok_part0_9,ok_part0_10,ok_part0_11,ok_part0_12,ok_part0_13,ok_part0_14,ok_part0_15,ok_part0_16,ok_part0_17,ok_part0_18,ok_part0_19,ok_part0_20,ok_part0_21,ok_part0_22,ok_part0_23,ok_part0_24,ok_part0_25,ok_part0_26,ok_part0_27,ok_part0_28,Bool.and_true]
  decide

#print axioms checked0

theorem edge992 : digit 496 9 31 495 = 8388628 := by decide +kernel
theorem edgeMin : digit 501086 100 1001 501085 = 8394156 := by decide +kernel
#print axioms edge992
#print axioms edgeMin
end Coarse.Cube
