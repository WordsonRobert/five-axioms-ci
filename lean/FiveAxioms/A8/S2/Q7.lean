import FiveAxioms.A8.S2.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S2
set_option maxRecDepth 100000

theorem q7_0 : D2.chkQuery 7 0 = true := by decide +kernel
theorem q7_1 : D2.chkQuery 7 1 = true := by decide +kernel
theorem q7_2 : D2.chkQuery 7 2 = true := by decide +kernel
theorem q7_3 : D2.chkQuery 7 3 = true := by decide +kernel
theorem q7_4 : D2.chkQuery 7 4 = true := by decide +kernel
theorem q7_5 : D2.chkQuery 7 5 = true := by decide +kernel
theorem q7_6 : D2.chkQuery 7 6 = true := by decide +kernel
theorem q7_7 : D2.chkQuery 7 7 = true := by decide +kernel
theorem q7_8 : D2.chkQuery 7 8 = true := by decide +kernel
theorem q7_9 : D2.chkQuery 7 9 = true := by decide +kernel
theorem q7_10 : D2.chkQuery 7 10 = true := by decide +kernel
theorem q7_11 : D2.chkQuery 7 11 = true := by decide +kernel
theorem q7_12 : D2.chkQuery 7 12 = true := by decide +kernel
theorem q7_13 : D2.chkQuery 7 13 = true := by decide +kernel
theorem q7_14 : D2.chkQuery 7 14 = true := by decide +kernel
theorem q7_15 : D2.chkQuery 7 15 = true := by decide +kernel
theorem q7_16 : D2.chkQuery 7 16 = true := by decide +kernel
theorem q7_17 : D2.chkQuery 7 17 = true := by decide +kernel
theorem q7_18 : D2.chkQuery 7 18 = true := by decide +kernel
theorem q7_19 : D2.chkQuery 7 19 = true := by decide +kernel
theorem q7_20 : D2.chkQuery 7 20 = true := by decide +kernel
theorem q7_21 : D2.chkQuery 7 21 = true := by decide +kernel
theorem q7_22 : D2.chkQuery 7 22 = true := by decide +kernel
theorem q7_23 : D2.chkQuery 7 23 = true := by decide +kernel
theorem q7_24 : D2.chkQuery 7 24 = true := by decide +kernel
theorem q7_25 : D2.chkQuery 7 25 = true := by decide +kernel
theorem q7_26 : D2.chkQuery 7 26 = true := by decide +kernel
theorem q7_27 : D2.chkQuery 7 27 = true := by decide +kernel
theorem q7_28 : D2.chkQuery 7 28 = true := by decide +kernel
theorem q7_29 : D2.chkQuery 7 29 = true := by decide +kernel
theorem q7_30 : D2.chkQuery 7 30 = true := by decide +kernel
theorem q7_31 : D2.chkQuery 7 31 = true := by decide +kernel
theorem q7_32 : D2.chkQuery 7 32 = true := by decide +kernel
theorem q7_33 : D2.chkQuery 7 33 = true := by decide +kernel
theorem q7_34 : D2.chkQuery 7 34 = true := by decide +kernel
theorem q7_35 : D2.chkQuery 7 35 = true := by decide +kernel
theorem q7_36 : D2.chkQuery 7 36 = true := by decide +kernel
theorem q7_37 : D2.chkQuery 7 37 = true := by decide +kernel
theorem q7_38 : D2.chkQuery 7 38 = true := by decide +kernel
theorem q7_39 : D2.chkQuery 7 39 = true := by decide +kernel
theorem q7_40 : D2.chkQuery 7 40 = true := by decide +kernel
theorem q7_41 : D2.chkQuery 7 41 = true := by decide +kernel
theorem q7_42 : D2.chkQuery 7 42 = true := by decide +kernel
theorem q7_43 : D2.chkQuery 7 43 = true := by decide +kernel
theorem q7_44 : D2.chkQuery 7 44 = true := by decide +kernel
theorem q7_45 : D2.chkQuery 7 45 = true := by decide +kernel
theorem q7_46 : D2.chkQuery 7 46 = true := by decide +kernel
theorem q7_47 : D2.chkQuery 7 47 = true := by decide +kernel
theorem q7_48 : D2.chkQuery 7 48 = true := by decide +kernel
theorem q7_49 : D2.chkQuery 7 49 = true := by decide +kernel
theorem q7_50 : D2.chkQuery 7 50 = true := by decide +kernel
theorem q7_51 : D2.chkQuery 7 51 = true := by decide +kernel
theorem q7_52 : D2.chkQuery 7 52 = true := by decide +kernel
theorem q7_53 : D2.chkQuery 7 53 = true := by decide +kernel
theorem q7_54 : D2.chkQuery 7 54 = true := by decide +kernel
theorem q7_55 : D2.chkQuery 7 55 = true := by decide +kernel
theorem q7_56 : D2.chkQuery 7 56 = true := by decide +kernel
theorem q7_57 : D2.chkQuery 7 57 = true := by decide +kernel
theorem q7_58 : D2.chkQuery 7 58 = true := by decide +kernel
theorem q7_59 : D2.chkQuery 7 59 = true := by decide +kernel
theorem q7_60 : D2.chkQuery 7 60 = true := by decide +kernel
theorem q7_61 : D2.chkQuery 7 61 = true := by decide +kernel
theorem q7_62 : D2.chkQuery 7 62 = true := by decide +kernel

theorem qb7 (i : Fin 63) : D2.chkQuery 7 i = true := by
  fin_cases i
  · exact q7_0
  · exact q7_1
  · exact q7_2
  · exact q7_3
  · exact q7_4
  · exact q7_5
  · exact q7_6
  · exact q7_7
  · exact q7_8
  · exact q7_9
  · exact q7_10
  · exact q7_11
  · exact q7_12
  · exact q7_13
  · exact q7_14
  · exact q7_15
  · exact q7_16
  · exact q7_17
  · exact q7_18
  · exact q7_19
  · exact q7_20
  · exact q7_21
  · exact q7_22
  · exact q7_23
  · exact q7_24
  · exact q7_25
  · exact q7_26
  · exact q7_27
  · exact q7_28
  · exact q7_29
  · exact q7_30
  · exact q7_31
  · exact q7_32
  · exact q7_33
  · exact q7_34
  · exact q7_35
  · exact q7_36
  · exact q7_37
  · exact q7_38
  · exact q7_39
  · exact q7_40
  · exact q7_41
  · exact q7_42
  · exact q7_43
  · exact q7_44
  · exact q7_45
  · exact q7_46
  · exact q7_47
  · exact q7_48
  · exact q7_49
  · exact q7_50
  · exact q7_51
  · exact q7_52
  · exact q7_53
  · exact q7_54
  · exact q7_55
  · exact q7_56
  · exact q7_57
  · exact q7_58
  · exact q7_59
  · exact q7_60
  · exact q7_61
  · exact q7_62

end FiveAxioms.A8.S2
