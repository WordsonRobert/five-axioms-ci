import FiveAxioms.A8.S1.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S1
set_option maxRecDepth 100000

theorem q5_0 : D1.chkQuery 5 0 = true := by decide +kernel
theorem q5_1 : D1.chkQuery 5 1 = true := by decide +kernel
theorem q5_2 : D1.chkQuery 5 2 = true := by decide +kernel
theorem q5_3 : D1.chkQuery 5 3 = true := by decide +kernel
theorem q5_4 : D1.chkQuery 5 4 = true := by decide +kernel
theorem q5_5 : D1.chkQuery 5 5 = true := by decide +kernel
theorem q5_6 : D1.chkQuery 5 6 = true := by decide +kernel
theorem q5_7 : D1.chkQuery 5 7 = true := by decide +kernel
theorem q5_8 : D1.chkQuery 5 8 = true := by decide +kernel
theorem q5_9 : D1.chkQuery 5 9 = true := by decide +kernel
theorem q5_10 : D1.chkQuery 5 10 = true := by decide +kernel
theorem q5_11 : D1.chkQuery 5 11 = true := by decide +kernel
theorem q5_12 : D1.chkQuery 5 12 = true := by decide +kernel
theorem q5_13 : D1.chkQuery 5 13 = true := by decide +kernel
theorem q5_14 : D1.chkQuery 5 14 = true := by decide +kernel
theorem q5_15 : D1.chkQuery 5 15 = true := by decide +kernel
theorem q5_16 : D1.chkQuery 5 16 = true := by decide +kernel
theorem q5_17 : D1.chkQuery 5 17 = true := by decide +kernel
theorem q5_18 : D1.chkQuery 5 18 = true := by decide +kernel
theorem q5_19 : D1.chkQuery 5 19 = true := by decide +kernel
theorem q5_20 : D1.chkQuery 5 20 = true := by decide +kernel
theorem q5_21 : D1.chkQuery 5 21 = true := by decide +kernel
theorem q5_22 : D1.chkQuery 5 22 = true := by decide +kernel
theorem q5_23 : D1.chkQuery 5 23 = true := by decide +kernel
theorem q5_24 : D1.chkQuery 5 24 = true := by decide +kernel
theorem q5_25 : D1.chkQuery 5 25 = true := by decide +kernel
theorem q5_26 : D1.chkQuery 5 26 = true := by decide +kernel
theorem q5_27 : D1.chkQuery 5 27 = true := by decide +kernel
theorem q5_28 : D1.chkQuery 5 28 = true := by decide +kernel
theorem q5_29 : D1.chkQuery 5 29 = true := by decide +kernel
theorem q5_30 : D1.chkQuery 5 30 = true := by decide +kernel
theorem q5_31 : D1.chkQuery 5 31 = true := by decide +kernel
theorem q5_32 : D1.chkQuery 5 32 = true := by decide +kernel
theorem q5_33 : D1.chkQuery 5 33 = true := by decide +kernel
theorem q5_34 : D1.chkQuery 5 34 = true := by decide +kernel
theorem q5_35 : D1.chkQuery 5 35 = true := by decide +kernel
theorem q5_36 : D1.chkQuery 5 36 = true := by decide +kernel
theorem q5_37 : D1.chkQuery 5 37 = true := by decide +kernel
theorem q5_38 : D1.chkQuery 5 38 = true := by decide +kernel
theorem q5_39 : D1.chkQuery 5 39 = true := by decide +kernel
theorem q5_40 : D1.chkQuery 5 40 = true := by decide +kernel
theorem q5_41 : D1.chkQuery 5 41 = true := by decide +kernel
theorem q5_42 : D1.chkQuery 5 42 = true := by decide +kernel
theorem q5_43 : D1.chkQuery 5 43 = true := by decide +kernel
theorem q5_44 : D1.chkQuery 5 44 = true := by decide +kernel
theorem q5_45 : D1.chkQuery 5 45 = true := by decide +kernel
theorem q5_46 : D1.chkQuery 5 46 = true := by decide +kernel
theorem q5_47 : D1.chkQuery 5 47 = true := by decide +kernel
theorem q5_48 : D1.chkQuery 5 48 = true := by decide +kernel
theorem q5_49 : D1.chkQuery 5 49 = true := by decide +kernel
theorem q5_50 : D1.chkQuery 5 50 = true := by decide +kernel
theorem q5_51 : D1.chkQuery 5 51 = true := by decide +kernel
theorem q5_52 : D1.chkQuery 5 52 = true := by decide +kernel
theorem q5_53 : D1.chkQuery 5 53 = true := by decide +kernel
theorem q5_54 : D1.chkQuery 5 54 = true := by decide +kernel
theorem q5_55 : D1.chkQuery 5 55 = true := by decide +kernel
theorem q5_56 : D1.chkQuery 5 56 = true := by decide +kernel
theorem q5_57 : D1.chkQuery 5 57 = true := by decide +kernel
theorem q5_58 : D1.chkQuery 5 58 = true := by decide +kernel
theorem q5_59 : D1.chkQuery 5 59 = true := by decide +kernel
theorem q5_60 : D1.chkQuery 5 60 = true := by decide +kernel
theorem q5_61 : D1.chkQuery 5 61 = true := by decide +kernel
theorem q5_62 : D1.chkQuery 5 62 = true := by decide +kernel

theorem qb5 (i : Fin 63) : D1.chkQuery 5 i = true := by
  fin_cases i
  · exact q5_0
  · exact q5_1
  · exact q5_2
  · exact q5_3
  · exact q5_4
  · exact q5_5
  · exact q5_6
  · exact q5_7
  · exact q5_8
  · exact q5_9
  · exact q5_10
  · exact q5_11
  · exact q5_12
  · exact q5_13
  · exact q5_14
  · exact q5_15
  · exact q5_16
  · exact q5_17
  · exact q5_18
  · exact q5_19
  · exact q5_20
  · exact q5_21
  · exact q5_22
  · exact q5_23
  · exact q5_24
  · exact q5_25
  · exact q5_26
  · exact q5_27
  · exact q5_28
  · exact q5_29
  · exact q5_30
  · exact q5_31
  · exact q5_32
  · exact q5_33
  · exact q5_34
  · exact q5_35
  · exact q5_36
  · exact q5_37
  · exact q5_38
  · exact q5_39
  · exact q5_40
  · exact q5_41
  · exact q5_42
  · exact q5_43
  · exact q5_44
  · exact q5_45
  · exact q5_46
  · exact q5_47
  · exact q5_48
  · exact q5_49
  · exact q5_50
  · exact q5_51
  · exact q5_52
  · exact q5_53
  · exact q5_54
  · exact q5_55
  · exact q5_56
  · exact q5_57
  · exact q5_58
  · exact q5_59
  · exact q5_60
  · exact q5_61
  · exact q5_62

end FiveAxioms.A8.S1
