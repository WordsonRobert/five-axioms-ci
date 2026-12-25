import FiveAxioms.A8.S4.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S4
set_option maxRecDepth 100000

theorem v5_0 : D4.chkVec 5 0 = true := by decide +kernel
theorem v5_1 : D4.chkVec 5 1 = true := by decide +kernel
theorem v5_2 : D4.chkVec 5 2 = true := by decide +kernel
theorem v5_3 : D4.chkVec 5 3 = true := by decide +kernel
theorem v5_4 : D4.chkVec 5 4 = true := by decide +kernel
theorem v5_5 : D4.chkVec 5 5 = true := by decide +kernel
theorem v5_6 : D4.chkVec 5 6 = true := by decide +kernel
theorem v5_7 : D4.chkVec 5 7 = true := by decide +kernel
theorem v5_8 : D4.chkVec 5 8 = true := by decide +kernel
theorem v5_9 : D4.chkVec 5 9 = true := by decide +kernel
theorem v5_10 : D4.chkVec 5 10 = true := by decide +kernel
theorem v5_11 : D4.chkVec 5 11 = true := by decide +kernel
theorem v5_12 : D4.chkVec 5 12 = true := by decide +kernel
theorem v5_13 : D4.chkVec 5 13 = true := by decide +kernel
theorem v5_14 : D4.chkVec 5 14 = true := by decide +kernel
theorem v5_15 : D4.chkVec 5 15 = true := by decide +kernel
theorem v5_16 : D4.chkVec 5 16 = true := by decide +kernel
theorem v5_17 : D4.chkVec 5 17 = true := by decide +kernel
theorem v5_18 : D4.chkVec 5 18 = true := by decide +kernel
theorem v5_19 : D4.chkVec 5 19 = true := by decide +kernel
theorem v5_20 : D4.chkVec 5 20 = true := by decide +kernel
theorem v5_21 : D4.chkVec 5 21 = true := by decide +kernel
theorem v5_22 : D4.chkVec 5 22 = true := by decide +kernel
theorem v5_23 : D4.chkVec 5 23 = true := by decide +kernel
theorem v5_24 : D4.chkVec 5 24 = true := by decide +kernel
theorem v5_25 : D4.chkVec 5 25 = true := by decide +kernel
theorem v5_26 : D4.chkVec 5 26 = true := by decide +kernel
theorem v5_27 : D4.chkVec 5 27 = true := by decide +kernel
theorem v5_28 : D4.chkVec 5 28 = true := by decide +kernel
theorem v5_29 : D4.chkVec 5 29 = true := by decide +kernel
theorem v5_30 : D4.chkVec 5 30 = true := by decide +kernel
theorem v5_31 : D4.chkVec 5 31 = true := by decide +kernel
theorem v5_32 : D4.chkVec 5 32 = true := by decide +kernel
theorem v5_33 : D4.chkVec 5 33 = true := by decide +kernel
theorem v5_34 : D4.chkVec 5 34 = true := by decide +kernel
theorem v5_35 : D4.chkVec 5 35 = true := by decide +kernel
theorem v5_36 : D4.chkVec 5 36 = true := by decide +kernel
theorem v5_37 : D4.chkVec 5 37 = true := by decide +kernel
theorem v5_38 : D4.chkVec 5 38 = true := by decide +kernel
theorem v5_39 : D4.chkVec 5 39 = true := by decide +kernel
theorem v5_40 : D4.chkVec 5 40 = true := by decide +kernel
theorem v5_41 : D4.chkVec 5 41 = true := by decide +kernel
theorem v5_42 : D4.chkVec 5 42 = true := by decide +kernel
theorem v5_43 : D4.chkVec 5 43 = true := by decide +kernel
theorem v5_44 : D4.chkVec 5 44 = true := by decide +kernel
theorem v5_45 : D4.chkVec 5 45 = true := by decide +kernel
theorem v5_46 : D4.chkVec 5 46 = true := by decide +kernel
theorem v5_47 : D4.chkVec 5 47 = true := by decide +kernel
theorem v5_48 : D4.chkVec 5 48 = true := by decide +kernel
theorem v5_49 : D4.chkVec 5 49 = true := by decide +kernel
theorem v5_50 : D4.chkVec 5 50 = true := by decide +kernel
theorem v5_51 : D4.chkVec 5 51 = true := by decide +kernel
theorem v5_52 : D4.chkVec 5 52 = true := by decide +kernel
theorem v5_53 : D4.chkVec 5 53 = true := by decide +kernel
theorem v5_54 : D4.chkVec 5 54 = true := by decide +kernel
theorem v5_55 : D4.chkVec 5 55 = true := by decide +kernel
theorem v5_56 : D4.chkVec 5 56 = true := by decide +kernel
theorem v5_57 : D4.chkVec 5 57 = true := by decide +kernel
theorem v5_58 : D4.chkVec 5 58 = true := by decide +kernel
theorem v5_59 : D4.chkVec 5 59 = true := by decide +kernel
theorem v5_60 : D4.chkVec 5 60 = true := by decide +kernel
theorem v5_61 : D4.chkVec 5 61 = true := by decide +kernel
theorem v5_62 : D4.chkVec 5 62 = true := by decide +kernel

theorem vec5 (k : Fin 63) : D4.chkVec 5 k = true := by
  fin_cases k
  · exact v5_0
  · exact v5_1
  · exact v5_2
  · exact v5_3
  · exact v5_4
  · exact v5_5
  · exact v5_6
  · exact v5_7
  · exact v5_8
  · exact v5_9
  · exact v5_10
  · exact v5_11
  · exact v5_12
  · exact v5_13
  · exact v5_14
  · exact v5_15
  · exact v5_16
  · exact v5_17
  · exact v5_18
  · exact v5_19
  · exact v5_20
  · exact v5_21
  · exact v5_22
  · exact v5_23
  · exact v5_24
  · exact v5_25
  · exact v5_26
  · exact v5_27
  · exact v5_28
  · exact v5_29
  · exact v5_30
  · exact v5_31
  · exact v5_32
  · exact v5_33
  · exact v5_34
  · exact v5_35
  · exact v5_36
  · exact v5_37
  · exact v5_38
  · exact v5_39
  · exact v5_40
  · exact v5_41
  · exact v5_42
  · exact v5_43
  · exact v5_44
  · exact v5_45
  · exact v5_46
  · exact v5_47
  · exact v5_48
  · exact v5_49
  · exact v5_50
  · exact v5_51
  · exact v5_52
  · exact v5_53
  · exact v5_54
  · exact v5_55
  · exact v5_56
  · exact v5_57
  · exact v5_58
  · exact v5_59
  · exact v5_60
  · exact v5_61
  · exact v5_62

end FiveAxioms.A8.S4
