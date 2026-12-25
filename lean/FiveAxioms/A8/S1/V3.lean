import FiveAxioms.A8.S1.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S1
set_option maxRecDepth 100000

theorem v3_0 : D1.chkVec 3 0 = true := by decide +kernel
theorem v3_1 : D1.chkVec 3 1 = true := by decide +kernel
theorem v3_2 : D1.chkVec 3 2 = true := by decide +kernel
theorem v3_3 : D1.chkVec 3 3 = true := by decide +kernel
theorem v3_4 : D1.chkVec 3 4 = true := by decide +kernel
theorem v3_5 : D1.chkVec 3 5 = true := by decide +kernel
theorem v3_6 : D1.chkVec 3 6 = true := by decide +kernel
theorem v3_7 : D1.chkVec 3 7 = true := by decide +kernel
theorem v3_8 : D1.chkVec 3 8 = true := by decide +kernel
theorem v3_9 : D1.chkVec 3 9 = true := by decide +kernel
theorem v3_10 : D1.chkVec 3 10 = true := by decide +kernel
theorem v3_11 : D1.chkVec 3 11 = true := by decide +kernel
theorem v3_12 : D1.chkVec 3 12 = true := by decide +kernel
theorem v3_13 : D1.chkVec 3 13 = true := by decide +kernel
theorem v3_14 : D1.chkVec 3 14 = true := by decide +kernel
theorem v3_15 : D1.chkVec 3 15 = true := by decide +kernel
theorem v3_16 : D1.chkVec 3 16 = true := by decide +kernel
theorem v3_17 : D1.chkVec 3 17 = true := by decide +kernel
theorem v3_18 : D1.chkVec 3 18 = true := by decide +kernel
theorem v3_19 : D1.chkVec 3 19 = true := by decide +kernel
theorem v3_20 : D1.chkVec 3 20 = true := by decide +kernel
theorem v3_21 : D1.chkVec 3 21 = true := by decide +kernel
theorem v3_22 : D1.chkVec 3 22 = true := by decide +kernel
theorem v3_23 : D1.chkVec 3 23 = true := by decide +kernel
theorem v3_24 : D1.chkVec 3 24 = true := by decide +kernel
theorem v3_25 : D1.chkVec 3 25 = true := by decide +kernel
theorem v3_26 : D1.chkVec 3 26 = true := by decide +kernel
theorem v3_27 : D1.chkVec 3 27 = true := by decide +kernel
theorem v3_28 : D1.chkVec 3 28 = true := by decide +kernel
theorem v3_29 : D1.chkVec 3 29 = true := by decide +kernel
theorem v3_30 : D1.chkVec 3 30 = true := by decide +kernel
theorem v3_31 : D1.chkVec 3 31 = true := by decide +kernel
theorem v3_32 : D1.chkVec 3 32 = true := by decide +kernel
theorem v3_33 : D1.chkVec 3 33 = true := by decide +kernel
theorem v3_34 : D1.chkVec 3 34 = true := by decide +kernel
theorem v3_35 : D1.chkVec 3 35 = true := by decide +kernel
theorem v3_36 : D1.chkVec 3 36 = true := by decide +kernel
theorem v3_37 : D1.chkVec 3 37 = true := by decide +kernel
theorem v3_38 : D1.chkVec 3 38 = true := by decide +kernel
theorem v3_39 : D1.chkVec 3 39 = true := by decide +kernel
theorem v3_40 : D1.chkVec 3 40 = true := by decide +kernel
theorem v3_41 : D1.chkVec 3 41 = true := by decide +kernel
theorem v3_42 : D1.chkVec 3 42 = true := by decide +kernel
theorem v3_43 : D1.chkVec 3 43 = true := by decide +kernel
theorem v3_44 : D1.chkVec 3 44 = true := by decide +kernel
theorem v3_45 : D1.chkVec 3 45 = true := by decide +kernel
theorem v3_46 : D1.chkVec 3 46 = true := by decide +kernel
theorem v3_47 : D1.chkVec 3 47 = true := by decide +kernel
theorem v3_48 : D1.chkVec 3 48 = true := by decide +kernel
theorem v3_49 : D1.chkVec 3 49 = true := by decide +kernel
theorem v3_50 : D1.chkVec 3 50 = true := by decide +kernel
theorem v3_51 : D1.chkVec 3 51 = true := by decide +kernel
theorem v3_52 : D1.chkVec 3 52 = true := by decide +kernel
theorem v3_53 : D1.chkVec 3 53 = true := by decide +kernel
theorem v3_54 : D1.chkVec 3 54 = true := by decide +kernel
theorem v3_55 : D1.chkVec 3 55 = true := by decide +kernel
theorem v3_56 : D1.chkVec 3 56 = true := by decide +kernel
theorem v3_57 : D1.chkVec 3 57 = true := by decide +kernel
theorem v3_58 : D1.chkVec 3 58 = true := by decide +kernel
theorem v3_59 : D1.chkVec 3 59 = true := by decide +kernel
theorem v3_60 : D1.chkVec 3 60 = true := by decide +kernel
theorem v3_61 : D1.chkVec 3 61 = true := by decide +kernel
theorem v3_62 : D1.chkVec 3 62 = true := by decide +kernel

theorem vec3 (k : Fin 63) : D1.chkVec 3 k = true := by
  fin_cases k
  · exact v3_0
  · exact v3_1
  · exact v3_2
  · exact v3_3
  · exact v3_4
  · exact v3_5
  · exact v3_6
  · exact v3_7
  · exact v3_8
  · exact v3_9
  · exact v3_10
  · exact v3_11
  · exact v3_12
  · exact v3_13
  · exact v3_14
  · exact v3_15
  · exact v3_16
  · exact v3_17
  · exact v3_18
  · exact v3_19
  · exact v3_20
  · exact v3_21
  · exact v3_22
  · exact v3_23
  · exact v3_24
  · exact v3_25
  · exact v3_26
  · exact v3_27
  · exact v3_28
  · exact v3_29
  · exact v3_30
  · exact v3_31
  · exact v3_32
  · exact v3_33
  · exact v3_34
  · exact v3_35
  · exact v3_36
  · exact v3_37
  · exact v3_38
  · exact v3_39
  · exact v3_40
  · exact v3_41
  · exact v3_42
  · exact v3_43
  · exact v3_44
  · exact v3_45
  · exact v3_46
  · exact v3_47
  · exact v3_48
  · exact v3_49
  · exact v3_50
  · exact v3_51
  · exact v3_52
  · exact v3_53
  · exact v3_54
  · exact v3_55
  · exact v3_56
  · exact v3_57
  · exact v3_58
  · exact v3_59
  · exact v3_60
  · exact v3_61
  · exact v3_62

end FiveAxioms.A8.S1
