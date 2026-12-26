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

/-! FC6 row identities of Y11, rows 0..31, seed 3 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3
open FiveAxioms.FC.Tab

theorem Y11_row_0 : Y11.getD 0 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 0 [] := by decide +kernel
theorem Y11_row_1 : Y11.getD 1 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 1 [] := by decide +kernel
theorem Y11_row_2 : Y11.getD 2 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 2 [] := by decide +kernel
theorem Y11_row_3 : Y11.getD 3 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 3 [] := by decide +kernel
theorem Y11_row_4 : Y11.getD 4 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 4 [] := by decide +kernel
theorem Y11_row_5 : Y11.getD 5 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 5 [] := by decide +kernel
theorem Y11_row_6 : Y11.getD 6 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 6 [] := by decide +kernel
theorem Y11_row_7 : Y11.getD 7 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 7 [] := by decide +kernel
theorem Y11_row_8 : Y11.getD 8 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 8 [] := by decide +kernel
theorem Y11_row_9 : Y11.getD 9 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 9 [] := by decide +kernel
theorem Y11_row_10 : Y11.getD 10 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 10 [] := by decide +kernel
theorem Y11_row_11 : Y11.getD 11 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 11 [] := by decide +kernel
theorem Y11_row_12 : Y11.getD 12 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 12 [] := by decide +kernel
theorem Y11_row_13 : Y11.getD 13 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 13 [] := by decide +kernel
theorem Y11_row_14 : Y11.getD 14 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 14 [] := by decide +kernel
theorem Y11_row_15 : Y11.getD 15 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 15 [] := by decide +kernel
theorem Y11_row_16 : Y11.getD 16 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 16 [] := by decide +kernel
theorem Y11_row_17 : Y11.getD 17 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 17 [] := by decide +kernel
theorem Y11_row_18 : Y11.getD 18 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 18 [] := by decide +kernel
theorem Y11_row_19 : Y11.getD 19 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 19 [] := by decide +kernel
theorem Y11_row_20 : Y11.getD 20 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 20 [] := by decide +kernel
theorem Y11_row_21 : Y11.getD 21 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 21 [] := by decide +kernel
theorem Y11_row_22 : Y11.getD 22 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 22 [] := by decide +kernel
theorem Y11_row_23 : Y11.getD 23 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 23 [] := by decide +kernel
theorem Y11_row_24 : Y11.getD 24 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 24 [] := by decide +kernel
theorem Y11_row_25 : Y11.getD 25 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 25 [] := by decide +kernel
theorem Y11_row_26 : Y11.getD 26 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 26 [] := by decide +kernel
theorem Y11_row_27 : Y11.getD 27 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 27 [] := by decide +kernel
theorem Y11_row_28 : Y11.getD 28 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 28 [] := by decide +kernel
theorem Y11_row_29 : Y11.getD 29 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 29 [] := by decide +kernel
theorem Y11_row_30 : Y11.getD 30 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 30 [] := by decide +kernel
theorem Y11_row_31 : Y11.getD 31 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 31 [] := by decide +kernel
end FiveAxioms.FC.T3
