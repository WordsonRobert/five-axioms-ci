import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.GChk
import FiveAxioms.FC.HSem
import FiveAxioms.FC.MatL
import FiveAxioms.FC.PChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T2.Frames
import FiveAxioms.FC.T2.GFrames
import FiveAxioms.FC.T2.NX_D
import FiveAxioms.FC.T2.PFrames
import FiveAxioms.FC.T2.RFrames
import FiveAxioms.FC.T2.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W2
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

/-! FC6 row identities of Y1A, rows 0..31, seed 2 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2
open FiveAxioms.FC.Tab

theorem Y1A_row_0 : Y1A.getD 0 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 0 [] := by decide +kernel
theorem Y1A_row_1 : Y1A.getD 1 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 1 [] := by decide +kernel
theorem Y1A_row_2 : Y1A.getD 2 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 2 [] := by decide +kernel
theorem Y1A_row_3 : Y1A.getD 3 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 3 [] := by decide +kernel
theorem Y1A_row_4 : Y1A.getD 4 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 4 [] := by decide +kernel
theorem Y1A_row_5 : Y1A.getD 5 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 5 [] := by decide +kernel
theorem Y1A_row_6 : Y1A.getD 6 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 6 [] := by decide +kernel
theorem Y1A_row_7 : Y1A.getD 7 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 7 [] := by decide +kernel
theorem Y1A_row_8 : Y1A.getD 8 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 8 [] := by decide +kernel
theorem Y1A_row_9 : Y1A.getD 9 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 9 [] := by decide +kernel
theorem Y1A_row_10 : Y1A.getD 10 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 10 [] := by decide +kernel
theorem Y1A_row_11 : Y1A.getD 11 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 11 [] := by decide +kernel
theorem Y1A_row_12 : Y1A.getD 12 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 12 [] := by decide +kernel
theorem Y1A_row_13 : Y1A.getD 13 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 13 [] := by decide +kernel
theorem Y1A_row_14 : Y1A.getD 14 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 14 [] := by decide +kernel
theorem Y1A_row_15 : Y1A.getD 15 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 15 [] := by decide +kernel
theorem Y1A_row_16 : Y1A.getD 16 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 16 [] := by decide +kernel
theorem Y1A_row_17 : Y1A.getD 17 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 17 [] := by decide +kernel
theorem Y1A_row_18 : Y1A.getD 18 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 18 [] := by decide +kernel
theorem Y1A_row_19 : Y1A.getD 19 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 19 [] := by decide +kernel
theorem Y1A_row_20 : Y1A.getD 20 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 20 [] := by decide +kernel
theorem Y1A_row_21 : Y1A.getD 21 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 21 [] := by decide +kernel
theorem Y1A_row_22 : Y1A.getD 22 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 22 [] := by decide +kernel
theorem Y1A_row_23 : Y1A.getD 23 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 23 [] := by decide +kernel
theorem Y1A_row_24 : Y1A.getD 24 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 24 [] := by decide +kernel
theorem Y1A_row_25 : Y1A.getD 25 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 25 [] := by decide +kernel
theorem Y1A_row_26 : Y1A.getD 26 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 26 [] := by decide +kernel
theorem Y1A_row_27 : Y1A.getD 27 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 27 [] := by decide +kernel
theorem Y1A_row_28 : Y1A.getD 28 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 28 [] := by decide +kernel
theorem Y1A_row_29 : Y1A.getD 29 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 29 [] := by decide +kernel
theorem Y1A_row_30 : Y1A.getD 30 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 30 [] := by decide +kernel
theorem Y1A_row_31 : Y1A.getD 31 [] = (mmT W.S2_Wq2 W.S2_Wk2).getD 31 [] := by decide +kernel
end FiveAxioms.FC.T2
