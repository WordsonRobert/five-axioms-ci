import FiveAxioms.A8.S2.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S2
set_option maxRecDepth 100000

theorem q0_0 : D2.chkQuery 0 0 = true := by decide +kernel
theorem q0_1 : D2.chkQuery 0 1 = true := by decide +kernel
theorem q0_2 : D2.chkQuery 0 2 = true := by decide +kernel
theorem q0_3 : D2.chkQuery 0 3 = true := by decide +kernel
theorem q0_4 : D2.chkQuery 0 4 = true := by decide +kernel
theorem q0_5 : D2.chkQuery 0 5 = true := by decide +kernel
theorem q0_6 : D2.chkQuery 0 6 = true := by decide +kernel
theorem q0_7 : D2.chkQuery 0 7 = true := by decide +kernel
theorem q0_8 : D2.chkQuery 0 8 = true := by decide +kernel
theorem q0_9 : D2.chkQuery 0 9 = true := by decide +kernel
theorem q0_10 : D2.chkQuery 0 10 = true := by decide +kernel
theorem q0_11 : D2.chkQuery 0 11 = true := by decide +kernel
theorem q0_12 : D2.chkQuery 0 12 = true := by decide +kernel
theorem q0_13 : D2.chkQuery 0 13 = true := by decide +kernel
theorem q0_14 : D2.chkQuery 0 14 = true := by decide +kernel
theorem q0_15 : D2.chkQuery 0 15 = true := by decide +kernel
theorem q0_16 : D2.chkQuery 0 16 = true := by decide +kernel
theorem q0_17 : D2.chkQuery 0 17 = true := by decide +kernel
theorem q0_18 : D2.chkQuery 0 18 = true := by decide +kernel
theorem q0_19 : D2.chkQuery 0 19 = true := by decide +kernel
theorem q0_20 : D2.chkQuery 0 20 = true := by decide +kernel
theorem q0_21 : D2.chkQuery 0 21 = true := by decide +kernel
theorem q0_22 : D2.chkQuery 0 22 = true := by decide +kernel
theorem q0_23 : D2.chkQuery 0 23 = true := by decide +kernel
theorem q0_24 : D2.chkQuery 0 24 = true := by decide +kernel
theorem q0_25 : D2.chkQuery 0 25 = true := by decide +kernel
theorem q0_26 : D2.chkQuery 0 26 = true := by decide +kernel
theorem q0_27 : D2.chkQuery 0 27 = true := by decide +kernel
theorem q0_28 : D2.chkQuery 0 28 = true := by decide +kernel
theorem q0_29 : D2.chkQuery 0 29 = true := by decide +kernel
theorem q0_30 : D2.chkQuery 0 30 = true := by decide +kernel
theorem q0_31 : D2.chkQuery 0 31 = true := by decide +kernel
theorem q0_32 : D2.chkQuery 0 32 = true := by decide +kernel
theorem q0_33 : D2.chkQuery 0 33 = true := by decide +kernel
theorem q0_34 : D2.chkQuery 0 34 = true := by decide +kernel
theorem q0_35 : D2.chkQuery 0 35 = true := by decide +kernel
theorem q0_36 : D2.chkQuery 0 36 = true := by decide +kernel
theorem q0_37 : D2.chkQuery 0 37 = true := by decide +kernel
theorem q0_38 : D2.chkQuery 0 38 = true := by decide +kernel
theorem q0_39 : D2.chkQuery 0 39 = true := by decide +kernel
theorem q0_40 : D2.chkQuery 0 40 = true := by decide +kernel
theorem q0_41 : D2.chkQuery 0 41 = true := by decide +kernel
theorem q0_42 : D2.chkQuery 0 42 = true := by decide +kernel
theorem q0_43 : D2.chkQuery 0 43 = true := by decide +kernel
theorem q0_44 : D2.chkQuery 0 44 = true := by decide +kernel
theorem q0_45 : D2.chkQuery 0 45 = true := by decide +kernel
theorem q0_46 : D2.chkQuery 0 46 = true := by decide +kernel
theorem q0_47 : D2.chkQuery 0 47 = true := by decide +kernel
theorem q0_48 : D2.chkQuery 0 48 = true := by decide +kernel
theorem q0_49 : D2.chkQuery 0 49 = true := by decide +kernel
theorem q0_50 : D2.chkQuery 0 50 = true := by decide +kernel
theorem q0_51 : D2.chkQuery 0 51 = true := by decide +kernel
theorem q0_52 : D2.chkQuery 0 52 = true := by decide +kernel
theorem q0_53 : D2.chkQuery 0 53 = true := by decide +kernel
theorem q0_54 : D2.chkQuery 0 54 = true := by decide +kernel
theorem q0_55 : D2.chkQuery 0 55 = true := by decide +kernel
theorem q0_56 : D2.chkQuery 0 56 = true := by decide +kernel
theorem q0_57 : D2.chkQuery 0 57 = true := by decide +kernel
theorem q0_58 : D2.chkQuery 0 58 = true := by decide +kernel
theorem q0_59 : D2.chkQuery 0 59 = true := by decide +kernel
theorem q0_60 : D2.chkQuery 0 60 = true := by decide +kernel
theorem q0_61 : D2.chkQuery 0 61 = true := by decide +kernel
theorem q0_62 : D2.chkQuery 0 62 = true := by decide +kernel

theorem qb0 (i : Fin 63) : D2.chkQuery 0 i = true := by
  fin_cases i
  · exact q0_0
  · exact q0_1
  · exact q0_2
  · exact q0_3
  · exact q0_4
  · exact q0_5
  · exact q0_6
  · exact q0_7
  · exact q0_8
  · exact q0_9
  · exact q0_10
  · exact q0_11
  · exact q0_12
  · exact q0_13
  · exact q0_14
  · exact q0_15
  · exact q0_16
  · exact q0_17
  · exact q0_18
  · exact q0_19
  · exact q0_20
  · exact q0_21
  · exact q0_22
  · exact q0_23
  · exact q0_24
  · exact q0_25
  · exact q0_26
  · exact q0_27
  · exact q0_28
  · exact q0_29
  · exact q0_30
  · exact q0_31
  · exact q0_32
  · exact q0_33
  · exact q0_34
  · exact q0_35
  · exact q0_36
  · exact q0_37
  · exact q0_38
  · exact q0_39
  · exact q0_40
  · exact q0_41
  · exact q0_42
  · exact q0_43
  · exact q0_44
  · exact q0_45
  · exact q0_46
  · exact q0_47
  · exact q0_48
  · exact q0_49
  · exact q0_50
  · exact q0_51
  · exact q0_52
  · exact q0_53
  · exact q0_54
  · exact q0_55
  · exact q0_56
  · exact q0_57
  · exact q0_58
  · exact q0_59
  · exact q0_60
  · exact q0_61
  · exact q0_62

end FiveAxioms.A8.S2
