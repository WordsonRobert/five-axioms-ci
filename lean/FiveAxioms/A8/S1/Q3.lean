import FiveAxioms.A8.S1.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S1
set_option maxRecDepth 100000

theorem q3_0 : D1.chkQuery 3 0 = true := by decide +kernel
theorem q3_1 : D1.chkQuery 3 1 = true := by decide +kernel
theorem q3_2 : D1.chkQuery 3 2 = true := by decide +kernel
theorem q3_3 : D1.chkQuery 3 3 = true := by decide +kernel
theorem q3_4 : D1.chkQuery 3 4 = true := by decide +kernel
theorem q3_5 : D1.chkQuery 3 5 = true := by decide +kernel
theorem q3_6 : D1.chkQuery 3 6 = true := by decide +kernel
theorem q3_7 : D1.chkQuery 3 7 = true := by decide +kernel
theorem q3_8 : D1.chkQuery 3 8 = true := by decide +kernel
theorem q3_9 : D1.chkQuery 3 9 = true := by decide +kernel
theorem q3_10 : D1.chkQuery 3 10 = true := by decide +kernel
theorem q3_11 : D1.chkQuery 3 11 = true := by decide +kernel
theorem q3_12 : D1.chkQuery 3 12 = true := by decide +kernel
theorem q3_13 : D1.chkQuery 3 13 = true := by decide +kernel
theorem q3_14 : D1.chkQuery 3 14 = true := by decide +kernel
theorem q3_15 : D1.chkQuery 3 15 = true := by decide +kernel
theorem q3_16 : D1.chkQuery 3 16 = true := by decide +kernel
theorem q3_17 : D1.chkQuery 3 17 = true := by decide +kernel
theorem q3_18 : D1.chkQuery 3 18 = true := by decide +kernel
theorem q3_19 : D1.chkQuery 3 19 = true := by decide +kernel
theorem q3_20 : D1.chkQuery 3 20 = true := by decide +kernel
theorem q3_21 : D1.chkQuery 3 21 = true := by decide +kernel
theorem q3_22 : D1.chkQuery 3 22 = true := by decide +kernel
theorem q3_23 : D1.chkQuery 3 23 = true := by decide +kernel
theorem q3_24 : D1.chkQuery 3 24 = true := by decide +kernel
theorem q3_25 : D1.chkQuery 3 25 = true := by decide +kernel
theorem q3_26 : D1.chkQuery 3 26 = true := by decide +kernel
theorem q3_27 : D1.chkQuery 3 27 = true := by decide +kernel
theorem q3_28 : D1.chkQuery 3 28 = true := by decide +kernel
theorem q3_29 : D1.chkQuery 3 29 = true := by decide +kernel
theorem q3_30 : D1.chkQuery 3 30 = true := by decide +kernel
theorem q3_31 : D1.chkQuery 3 31 = true := by decide +kernel
theorem q3_32 : D1.chkQuery 3 32 = true := by decide +kernel
theorem q3_33 : D1.chkQuery 3 33 = true := by decide +kernel
theorem q3_34 : D1.chkQuery 3 34 = true := by decide +kernel
theorem q3_35 : D1.chkQuery 3 35 = true := by decide +kernel
theorem q3_36 : D1.chkQuery 3 36 = true := by decide +kernel
theorem q3_37 : D1.chkQuery 3 37 = true := by decide +kernel
theorem q3_38 : D1.chkQuery 3 38 = true := by decide +kernel
theorem q3_39 : D1.chkQuery 3 39 = true := by decide +kernel
theorem q3_40 : D1.chkQuery 3 40 = true := by decide +kernel
theorem q3_41 : D1.chkQuery 3 41 = true := by decide +kernel
theorem q3_42 : D1.chkQuery 3 42 = true := by decide +kernel
theorem q3_43 : D1.chkQuery 3 43 = true := by decide +kernel
theorem q3_44 : D1.chkQuery 3 44 = true := by decide +kernel
theorem q3_45 : D1.chkQuery 3 45 = true := by decide +kernel
theorem q3_46 : D1.chkQuery 3 46 = true := by decide +kernel
theorem q3_47 : D1.chkQuery 3 47 = true := by decide +kernel
theorem q3_48 : D1.chkQuery 3 48 = true := by decide +kernel
theorem q3_49 : D1.chkQuery 3 49 = true := by decide +kernel
theorem q3_50 : D1.chkQuery 3 50 = true := by decide +kernel
theorem q3_51 : D1.chkQuery 3 51 = true := by decide +kernel
theorem q3_52 : D1.chkQuery 3 52 = true := by decide +kernel
theorem q3_53 : D1.chkQuery 3 53 = true := by decide +kernel
theorem q3_54 : D1.chkQuery 3 54 = true := by decide +kernel
theorem q3_55 : D1.chkQuery 3 55 = true := by decide +kernel
theorem q3_56 : D1.chkQuery 3 56 = true := by decide +kernel
theorem q3_57 : D1.chkQuery 3 57 = true := by decide +kernel
theorem q3_58 : D1.chkQuery 3 58 = true := by decide +kernel
theorem q3_59 : D1.chkQuery 3 59 = true := by decide +kernel
theorem q3_60 : D1.chkQuery 3 60 = true := by decide +kernel
theorem q3_61 : D1.chkQuery 3 61 = true := by decide +kernel
theorem q3_62 : D1.chkQuery 3 62 = true := by decide +kernel

theorem qb3 (i : Fin 63) : D1.chkQuery 3 i = true := by
  fin_cases i
  · exact q3_0
  · exact q3_1
  · exact q3_2
  · exact q3_3
  · exact q3_4
  · exact q3_5
  · exact q3_6
  · exact q3_7
  · exact q3_8
  · exact q3_9
  · exact q3_10
  · exact q3_11
  · exact q3_12
  · exact q3_13
  · exact q3_14
  · exact q3_15
  · exact q3_16
  · exact q3_17
  · exact q3_18
  · exact q3_19
  · exact q3_20
  · exact q3_21
  · exact q3_22
  · exact q3_23
  · exact q3_24
  · exact q3_25
  · exact q3_26
  · exact q3_27
  · exact q3_28
  · exact q3_29
  · exact q3_30
  · exact q3_31
  · exact q3_32
  · exact q3_33
  · exact q3_34
  · exact q3_35
  · exact q3_36
  · exact q3_37
  · exact q3_38
  · exact q3_39
  · exact q3_40
  · exact q3_41
  · exact q3_42
  · exact q3_43
  · exact q3_44
  · exact q3_45
  · exact q3_46
  · exact q3_47
  · exact q3_48
  · exact q3_49
  · exact q3_50
  · exact q3_51
  · exact q3_52
  · exact q3_53
  · exact q3_54
  · exact q3_55
  · exact q3_56
  · exact q3_57
  · exact q3_58
  · exact q3_59
  · exact q3_60
  · exact q3_61
  · exact q3_62

end FiveAxioms.A8.S1
