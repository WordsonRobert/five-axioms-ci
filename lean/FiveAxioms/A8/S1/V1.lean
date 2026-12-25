import FiveAxioms.A8.S1.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S1
set_option maxRecDepth 100000

theorem v1_0 : D1.chkVec 1 0 = true := by decide +kernel
theorem v1_1 : D1.chkVec 1 1 = true := by decide +kernel
theorem v1_2 : D1.chkVec 1 2 = true := by decide +kernel
theorem v1_3 : D1.chkVec 1 3 = true := by decide +kernel
theorem v1_4 : D1.chkVec 1 4 = true := by decide +kernel
theorem v1_5 : D1.chkVec 1 5 = true := by decide +kernel
theorem v1_6 : D1.chkVec 1 6 = true := by decide +kernel
theorem v1_7 : D1.chkVec 1 7 = true := by decide +kernel
theorem v1_8 : D1.chkVec 1 8 = true := by decide +kernel
theorem v1_9 : D1.chkVec 1 9 = true := by decide +kernel
theorem v1_10 : D1.chkVec 1 10 = true := by decide +kernel
theorem v1_11 : D1.chkVec 1 11 = true := by decide +kernel
theorem v1_12 : D1.chkVec 1 12 = true := by decide +kernel
theorem v1_13 : D1.chkVec 1 13 = true := by decide +kernel
theorem v1_14 : D1.chkVec 1 14 = true := by decide +kernel
theorem v1_15 : D1.chkVec 1 15 = true := by decide +kernel
theorem v1_16 : D1.chkVec 1 16 = true := by decide +kernel
theorem v1_17 : D1.chkVec 1 17 = true := by decide +kernel
theorem v1_18 : D1.chkVec 1 18 = true := by decide +kernel
theorem v1_19 : D1.chkVec 1 19 = true := by decide +kernel
theorem v1_20 : D1.chkVec 1 20 = true := by decide +kernel
theorem v1_21 : D1.chkVec 1 21 = true := by decide +kernel
theorem v1_22 : D1.chkVec 1 22 = true := by decide +kernel
theorem v1_23 : D1.chkVec 1 23 = true := by decide +kernel
theorem v1_24 : D1.chkVec 1 24 = true := by decide +kernel
theorem v1_25 : D1.chkVec 1 25 = true := by decide +kernel
theorem v1_26 : D1.chkVec 1 26 = true := by decide +kernel
theorem v1_27 : D1.chkVec 1 27 = true := by decide +kernel
theorem v1_28 : D1.chkVec 1 28 = true := by decide +kernel
theorem v1_29 : D1.chkVec 1 29 = true := by decide +kernel
theorem v1_30 : D1.chkVec 1 30 = true := by decide +kernel
theorem v1_31 : D1.chkVec 1 31 = true := by decide +kernel
theorem v1_32 : D1.chkVec 1 32 = true := by decide +kernel
theorem v1_33 : D1.chkVec 1 33 = true := by decide +kernel
theorem v1_34 : D1.chkVec 1 34 = true := by decide +kernel
theorem v1_35 : D1.chkVec 1 35 = true := by decide +kernel
theorem v1_36 : D1.chkVec 1 36 = true := by decide +kernel
theorem v1_37 : D1.chkVec 1 37 = true := by decide +kernel
theorem v1_38 : D1.chkVec 1 38 = true := by decide +kernel
theorem v1_39 : D1.chkVec 1 39 = true := by decide +kernel
theorem v1_40 : D1.chkVec 1 40 = true := by decide +kernel
theorem v1_41 : D1.chkVec 1 41 = true := by decide +kernel
theorem v1_42 : D1.chkVec 1 42 = true := by decide +kernel
theorem v1_43 : D1.chkVec 1 43 = true := by decide +kernel
theorem v1_44 : D1.chkVec 1 44 = true := by decide +kernel
theorem v1_45 : D1.chkVec 1 45 = true := by decide +kernel
theorem v1_46 : D1.chkVec 1 46 = true := by decide +kernel
theorem v1_47 : D1.chkVec 1 47 = true := by decide +kernel
theorem v1_48 : D1.chkVec 1 48 = true := by decide +kernel
theorem v1_49 : D1.chkVec 1 49 = true := by decide +kernel
theorem v1_50 : D1.chkVec 1 50 = true := by decide +kernel
theorem v1_51 : D1.chkVec 1 51 = true := by decide +kernel
theorem v1_52 : D1.chkVec 1 52 = true := by decide +kernel
theorem v1_53 : D1.chkVec 1 53 = true := by decide +kernel
theorem v1_54 : D1.chkVec 1 54 = true := by decide +kernel
theorem v1_55 : D1.chkVec 1 55 = true := by decide +kernel
theorem v1_56 : D1.chkVec 1 56 = true := by decide +kernel
theorem v1_57 : D1.chkVec 1 57 = true := by decide +kernel
theorem v1_58 : D1.chkVec 1 58 = true := by decide +kernel
theorem v1_59 : D1.chkVec 1 59 = true := by decide +kernel
theorem v1_60 : D1.chkVec 1 60 = true := by decide +kernel
theorem v1_61 : D1.chkVec 1 61 = true := by decide +kernel
theorem v1_62 : D1.chkVec 1 62 = true := by decide +kernel

theorem vec1 (k : Fin 63) : D1.chkVec 1 k = true := by
  fin_cases k
  · exact v1_0
  · exact v1_1
  · exact v1_2
  · exact v1_3
  · exact v1_4
  · exact v1_5
  · exact v1_6
  · exact v1_7
  · exact v1_8
  · exact v1_9
  · exact v1_10
  · exact v1_11
  · exact v1_12
  · exact v1_13
  · exact v1_14
  · exact v1_15
  · exact v1_16
  · exact v1_17
  · exact v1_18
  · exact v1_19
  · exact v1_20
  · exact v1_21
  · exact v1_22
  · exact v1_23
  · exact v1_24
  · exact v1_25
  · exact v1_26
  · exact v1_27
  · exact v1_28
  · exact v1_29
  · exact v1_30
  · exact v1_31
  · exact v1_32
  · exact v1_33
  · exact v1_34
  · exact v1_35
  · exact v1_36
  · exact v1_37
  · exact v1_38
  · exact v1_39
  · exact v1_40
  · exact v1_41
  · exact v1_42
  · exact v1_43
  · exact v1_44
  · exact v1_45
  · exact v1_46
  · exact v1_47
  · exact v1_48
  · exact v1_49
  · exact v1_50
  · exact v1_51
  · exact v1_52
  · exact v1_53
  · exact v1_54
  · exact v1_55
  · exact v1_56
  · exact v1_57
  · exact v1_58
  · exact v1_59
  · exact v1_60
  · exact v1_61
  · exact v1_62

end FiveAxioms.A8.S1
