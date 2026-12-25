import FiveAxioms.A8.S4.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S4
set_option maxRecDepth 100000

theorem q2_0 : D4.chkQuery 2 0 = true := by decide +kernel
theorem q2_1 : D4.chkQuery 2 1 = true := by decide +kernel
theorem q2_2 : D4.chkQuery 2 2 = true := by decide +kernel
theorem q2_3 : D4.chkQuery 2 3 = true := by decide +kernel
theorem q2_4 : D4.chkQuery 2 4 = true := by decide +kernel
theorem q2_5 : D4.chkQuery 2 5 = true := by decide +kernel
theorem q2_6 : D4.chkQuery 2 6 = true := by decide +kernel
theorem q2_7 : D4.chkQuery 2 7 = true := by decide +kernel
theorem q2_8 : D4.chkQuery 2 8 = true := by decide +kernel
theorem q2_9 : D4.chkQuery 2 9 = true := by decide +kernel
theorem q2_10 : D4.chkQuery 2 10 = true := by decide +kernel
theorem q2_11 : D4.chkQuery 2 11 = true := by decide +kernel
theorem q2_12 : D4.chkQuery 2 12 = true := by decide +kernel
theorem q2_13 : D4.chkQuery 2 13 = true := by decide +kernel
theorem q2_14 : D4.chkQuery 2 14 = true := by decide +kernel
theorem q2_15 : D4.chkQuery 2 15 = true := by decide +kernel
theorem q2_16 : D4.chkQuery 2 16 = true := by decide +kernel
theorem q2_17 : D4.chkQuery 2 17 = true := by decide +kernel
theorem q2_18 : D4.chkQuery 2 18 = true := by decide +kernel
theorem q2_19 : D4.chkQuery 2 19 = true := by decide +kernel
theorem q2_20 : D4.chkQuery 2 20 = true := by decide +kernel
theorem q2_21 : D4.chkQuery 2 21 = true := by decide +kernel
theorem q2_22 : D4.chkQuery 2 22 = true := by decide +kernel
theorem q2_23 : D4.chkQuery 2 23 = true := by decide +kernel
theorem q2_24 : D4.chkQuery 2 24 = true := by decide +kernel
theorem q2_25 : D4.chkQuery 2 25 = true := by decide +kernel
theorem q2_26 : D4.chkQuery 2 26 = true := by decide +kernel
theorem q2_27 : D4.chkQuery 2 27 = true := by decide +kernel
theorem q2_28 : D4.chkQuery 2 28 = true := by decide +kernel
theorem q2_29 : D4.chkQuery 2 29 = true := by decide +kernel
theorem q2_30 : D4.chkQuery 2 30 = true := by decide +kernel
theorem q2_31 : D4.chkQuery 2 31 = true := by decide +kernel
theorem q2_32 : D4.chkQuery 2 32 = true := by decide +kernel
theorem q2_33 : D4.chkQuery 2 33 = true := by decide +kernel
theorem q2_34 : D4.chkQuery 2 34 = true := by decide +kernel
theorem q2_35 : D4.chkQuery 2 35 = true := by decide +kernel
theorem q2_36 : D4.chkQuery 2 36 = true := by decide +kernel
theorem q2_37 : D4.chkQuery 2 37 = true := by decide +kernel
theorem q2_38 : D4.chkQuery 2 38 = true := by decide +kernel
theorem q2_39 : D4.chkQuery 2 39 = true := by decide +kernel
theorem q2_40 : D4.chkQuery 2 40 = true := by decide +kernel
theorem q2_41 : D4.chkQuery 2 41 = true := by decide +kernel
theorem q2_42 : D4.chkQuery 2 42 = true := by decide +kernel
theorem q2_43 : D4.chkQuery 2 43 = true := by decide +kernel
theorem q2_44 : D4.chkQuery 2 44 = true := by decide +kernel
theorem q2_45 : D4.chkQuery 2 45 = true := by decide +kernel
theorem q2_46 : D4.chkQuery 2 46 = true := by decide +kernel
theorem q2_47 : D4.chkQuery 2 47 = true := by decide +kernel
theorem q2_48 : D4.chkQuery 2 48 = true := by decide +kernel
theorem q2_49 : D4.chkQuery 2 49 = true := by decide +kernel
theorem q2_50 : D4.chkQuery 2 50 = true := by decide +kernel
theorem q2_51 : D4.chkQuery 2 51 = true := by decide +kernel
theorem q2_52 : D4.chkQuery 2 52 = true := by decide +kernel
theorem q2_53 : D4.chkQuery 2 53 = true := by decide +kernel
theorem q2_54 : D4.chkQuery 2 54 = true := by decide +kernel
theorem q2_55 : D4.chkQuery 2 55 = true := by decide +kernel
theorem q2_56 : D4.chkQuery 2 56 = true := by decide +kernel
theorem q2_57 : D4.chkQuery 2 57 = true := by decide +kernel
theorem q2_58 : D4.chkQuery 2 58 = true := by decide +kernel
theorem q2_59 : D4.chkQuery 2 59 = true := by decide +kernel
theorem q2_60 : D4.chkQuery 2 60 = true := by decide +kernel
theorem q2_61 : D4.chkQuery 2 61 = true := by decide +kernel
theorem q2_62 : D4.chkQuery 2 62 = true := by decide +kernel

theorem qb2 (i : Fin 63) : D4.chkQuery 2 i = true := by
  fin_cases i
  · exact q2_0
  · exact q2_1
  · exact q2_2
  · exact q2_3
  · exact q2_4
  · exact q2_5
  · exact q2_6
  · exact q2_7
  · exact q2_8
  · exact q2_9
  · exact q2_10
  · exact q2_11
  · exact q2_12
  · exact q2_13
  · exact q2_14
  · exact q2_15
  · exact q2_16
  · exact q2_17
  · exact q2_18
  · exact q2_19
  · exact q2_20
  · exact q2_21
  · exact q2_22
  · exact q2_23
  · exact q2_24
  · exact q2_25
  · exact q2_26
  · exact q2_27
  · exact q2_28
  · exact q2_29
  · exact q2_30
  · exact q2_31
  · exact q2_32
  · exact q2_33
  · exact q2_34
  · exact q2_35
  · exact q2_36
  · exact q2_37
  · exact q2_38
  · exact q2_39
  · exact q2_40
  · exact q2_41
  · exact q2_42
  · exact q2_43
  · exact q2_44
  · exact q2_45
  · exact q2_46
  · exact q2_47
  · exact q2_48
  · exact q2_49
  · exact q2_50
  · exact q2_51
  · exact q2_52
  · exact q2_53
  · exact q2_54
  · exact q2_55
  · exact q2_56
  · exact q2_57
  · exact q2_58
  · exact q2_59
  · exact q2_60
  · exact q2_61
  · exact q2_62

end FiveAxioms.A8.S4
