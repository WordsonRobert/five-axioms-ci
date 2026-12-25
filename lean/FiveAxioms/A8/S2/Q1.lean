import FiveAxioms.A8.S2.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S2
set_option maxRecDepth 100000

theorem q1_0 : D2.chkQuery 1 0 = true := by decide +kernel
theorem q1_1 : D2.chkQuery 1 1 = true := by decide +kernel
theorem q1_2 : D2.chkQuery 1 2 = true := by decide +kernel
theorem q1_3 : D2.chkQuery 1 3 = true := by decide +kernel
theorem q1_4 : D2.chkQuery 1 4 = true := by decide +kernel
theorem q1_5 : D2.chkQuery 1 5 = true := by decide +kernel
theorem q1_6 : D2.chkQuery 1 6 = true := by decide +kernel
theorem q1_7 : D2.chkQuery 1 7 = true := by decide +kernel
theorem q1_8 : D2.chkQuery 1 8 = true := by decide +kernel
theorem q1_9 : D2.chkQuery 1 9 = true := by decide +kernel
theorem q1_10 : D2.chkQuery 1 10 = true := by decide +kernel
theorem q1_11 : D2.chkQuery 1 11 = true := by decide +kernel
theorem q1_12 : D2.chkQuery 1 12 = true := by decide +kernel
theorem q1_13 : D2.chkQuery 1 13 = true := by decide +kernel
theorem q1_14 : D2.chkQuery 1 14 = true := by decide +kernel
theorem q1_15 : D2.chkQuery 1 15 = true := by decide +kernel
theorem q1_16 : D2.chkQuery 1 16 = true := by decide +kernel
theorem q1_17 : D2.chkQuery 1 17 = true := by decide +kernel
theorem q1_18 : D2.chkQuery 1 18 = true := by decide +kernel
theorem q1_19 : D2.chkQuery 1 19 = true := by decide +kernel
theorem q1_20 : D2.chkQuery 1 20 = true := by decide +kernel
theorem q1_21 : D2.chkQuery 1 21 = true := by decide +kernel
theorem q1_22 : D2.chkQuery 1 22 = true := by decide +kernel
theorem q1_23 : D2.chkQuery 1 23 = true := by decide +kernel
theorem q1_24 : D2.chkQuery 1 24 = true := by decide +kernel
theorem q1_25 : D2.chkQuery 1 25 = true := by decide +kernel
theorem q1_26 : D2.chkQuery 1 26 = true := by decide +kernel
theorem q1_27 : D2.chkQuery 1 27 = true := by decide +kernel
theorem q1_28 : D2.chkQuery 1 28 = true := by decide +kernel
theorem q1_29 : D2.chkQuery 1 29 = true := by decide +kernel
theorem q1_30 : D2.chkQuery 1 30 = true := by decide +kernel
theorem q1_31 : D2.chkQuery 1 31 = true := by decide +kernel
theorem q1_32 : D2.chkQuery 1 32 = true := by decide +kernel
theorem q1_33 : D2.chkQuery 1 33 = true := by decide +kernel
theorem q1_34 : D2.chkQuery 1 34 = true := by decide +kernel
theorem q1_35 : D2.chkQuery 1 35 = true := by decide +kernel
theorem q1_36 : D2.chkQuery 1 36 = true := by decide +kernel
theorem q1_37 : D2.chkQuery 1 37 = true := by decide +kernel
theorem q1_38 : D2.chkQuery 1 38 = true := by decide +kernel
theorem q1_39 : D2.chkQuery 1 39 = true := by decide +kernel
theorem q1_40 : D2.chkQuery 1 40 = true := by decide +kernel
theorem q1_41 : D2.chkQuery 1 41 = true := by decide +kernel
theorem q1_42 : D2.chkQuery 1 42 = true := by decide +kernel
theorem q1_43 : D2.chkQuery 1 43 = true := by decide +kernel
theorem q1_44 : D2.chkQuery 1 44 = true := by decide +kernel
theorem q1_45 : D2.chkQuery 1 45 = true := by decide +kernel
theorem q1_46 : D2.chkQuery 1 46 = true := by decide +kernel
theorem q1_47 : D2.chkQuery 1 47 = true := by decide +kernel
theorem q1_48 : D2.chkQuery 1 48 = true := by decide +kernel
theorem q1_49 : D2.chkQuery 1 49 = true := by decide +kernel
theorem q1_50 : D2.chkQuery 1 50 = true := by decide +kernel
theorem q1_51 : D2.chkQuery 1 51 = true := by decide +kernel
theorem q1_52 : D2.chkQuery 1 52 = true := by decide +kernel
theorem q1_53 : D2.chkQuery 1 53 = true := by decide +kernel
theorem q1_54 : D2.chkQuery 1 54 = true := by decide +kernel
theorem q1_55 : D2.chkQuery 1 55 = true := by decide +kernel
theorem q1_56 : D2.chkQuery 1 56 = true := by decide +kernel
theorem q1_57 : D2.chkQuery 1 57 = true := by decide +kernel
theorem q1_58 : D2.chkQuery 1 58 = true := by decide +kernel
theorem q1_59 : D2.chkQuery 1 59 = true := by decide +kernel
theorem q1_60 : D2.chkQuery 1 60 = true := by decide +kernel
theorem q1_61 : D2.chkQuery 1 61 = true := by decide +kernel
theorem q1_62 : D2.chkQuery 1 62 = true := by decide +kernel

theorem qb1 (i : Fin 63) : D2.chkQuery 1 i = true := by
  fin_cases i
  · exact q1_0
  · exact q1_1
  · exact q1_2
  · exact q1_3
  · exact q1_4
  · exact q1_5
  · exact q1_6
  · exact q1_7
  · exact q1_8
  · exact q1_9
  · exact q1_10
  · exact q1_11
  · exact q1_12
  · exact q1_13
  · exact q1_14
  · exact q1_15
  · exact q1_16
  · exact q1_17
  · exact q1_18
  · exact q1_19
  · exact q1_20
  · exact q1_21
  · exact q1_22
  · exact q1_23
  · exact q1_24
  · exact q1_25
  · exact q1_26
  · exact q1_27
  · exact q1_28
  · exact q1_29
  · exact q1_30
  · exact q1_31
  · exact q1_32
  · exact q1_33
  · exact q1_34
  · exact q1_35
  · exact q1_36
  · exact q1_37
  · exact q1_38
  · exact q1_39
  · exact q1_40
  · exact q1_41
  · exact q1_42
  · exact q1_43
  · exact q1_44
  · exact q1_45
  · exact q1_46
  · exact q1_47
  · exact q1_48
  · exact q1_49
  · exact q1_50
  · exact q1_51
  · exact q1_52
  · exact q1_53
  · exact q1_54
  · exact q1_55
  · exact q1_56
  · exact q1_57
  · exact q1_58
  · exact q1_59
  · exact q1_60
  · exact q1_61
  · exact q1_62

end FiveAxioms.A8.S2
