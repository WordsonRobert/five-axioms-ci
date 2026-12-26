import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.GChk
import FiveAxioms.FC.HSem
import FiveAxioms.FC.MatL
import FiveAxioms.FC.PChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T3.Frames
import FiveAxioms.FC.T3.GFrames
import FiveAxioms.FC.T3.NX_D
import FiveAxioms.FC.T3.PFrames
import FiveAxioms.FC.T3.RFrames
import FiveAxioms.FC.T3.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W3
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

/-! FC6 row identities of Y1V, rows 0..31, seed 3 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3
open FiveAxioms.FC.Tab

theorem Y1V_row_0 : Y1V.getD 0 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 0 [] := by decide +kernel
theorem Y1V_row_1 : Y1V.getD 1 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 1 [] := by decide +kernel
theorem Y1V_row_2 : Y1V.getD 2 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 2 [] := by decide +kernel
theorem Y1V_row_3 : Y1V.getD 3 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 3 [] := by decide +kernel
theorem Y1V_row_4 : Y1V.getD 4 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 4 [] := by decide +kernel
theorem Y1V_row_5 : Y1V.getD 5 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 5 [] := by decide +kernel
theorem Y1V_row_6 : Y1V.getD 6 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 6 [] := by decide +kernel
theorem Y1V_row_7 : Y1V.getD 7 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 7 [] := by decide +kernel
theorem Y1V_row_8 : Y1V.getD 8 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 8 [] := by decide +kernel
theorem Y1V_row_9 : Y1V.getD 9 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 9 [] := by decide +kernel
theorem Y1V_row_10 : Y1V.getD 10 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 10 [] := by decide +kernel
theorem Y1V_row_11 : Y1V.getD 11 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 11 [] := by decide +kernel
theorem Y1V_row_12 : Y1V.getD 12 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 12 [] := by decide +kernel
theorem Y1V_row_13 : Y1V.getD 13 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 13 [] := by decide +kernel
theorem Y1V_row_14 : Y1V.getD 14 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 14 [] := by decide +kernel
theorem Y1V_row_15 : Y1V.getD 15 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 15 [] := by decide +kernel
theorem Y1V_row_16 : Y1V.getD 16 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 16 [] := by decide +kernel
theorem Y1V_row_17 : Y1V.getD 17 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 17 [] := by decide +kernel
theorem Y1V_row_18 : Y1V.getD 18 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 18 [] := by decide +kernel
theorem Y1V_row_19 : Y1V.getD 19 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 19 [] := by decide +kernel
theorem Y1V_row_20 : Y1V.getD 20 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 20 [] := by decide +kernel
theorem Y1V_row_21 : Y1V.getD 21 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 21 [] := by decide +kernel
theorem Y1V_row_22 : Y1V.getD 22 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 22 [] := by decide +kernel
theorem Y1V_row_23 : Y1V.getD 23 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 23 [] := by decide +kernel
theorem Y1V_row_24 : Y1V.getD 24 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 24 [] := by decide +kernel
theorem Y1V_row_25 : Y1V.getD 25 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 25 [] := by decide +kernel
theorem Y1V_row_26 : Y1V.getD 26 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 26 [] := by decide +kernel
theorem Y1V_row_27 : Y1V.getD 27 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 27 [] := by decide +kernel
theorem Y1V_row_28 : Y1V.getD 28 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 28 [] := by decide +kernel
theorem Y1V_row_29 : Y1V.getD 29 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 29 [] := by decide +kernel
theorem Y1V_row_30 : Y1V.getD 30 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 30 [] := by decide +kernel
theorem Y1V_row_31 : Y1V.getD 31 [] = (mmT W.S3_Wv2 (trL 64 W.S3_Wo2)).getD 31 [] := by decide +kernel
end FiveAxioms.FC.T3
