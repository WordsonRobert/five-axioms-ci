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

/-! FC6 row identities of ZA, rows 0..31, seed 2 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2
open FiveAxioms.FC.Tab

theorem ZA_row_0 : ZA.getD 0 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 0 [] := by decide +kernel
theorem ZA_row_1 : ZA.getD 1 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 1 [] := by decide +kernel
theorem ZA_row_2 : ZA.getD 2 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 2 [] := by decide +kernel
theorem ZA_row_3 : ZA.getD 3 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 3 [] := by decide +kernel
theorem ZA_row_4 : ZA.getD 4 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 4 [] := by decide +kernel
theorem ZA_row_5 : ZA.getD 5 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 5 [] := by decide +kernel
theorem ZA_row_6 : ZA.getD 6 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 6 [] := by decide +kernel
theorem ZA_row_7 : ZA.getD 7 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 7 [] := by decide +kernel
theorem ZA_row_8 : ZA.getD 8 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 8 [] := by decide +kernel
theorem ZA_row_9 : ZA.getD 9 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 9 [] := by decide +kernel
theorem ZA_row_10 : ZA.getD 10 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 10 [] := by decide +kernel
theorem ZA_row_11 : ZA.getD 11 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 11 [] := by decide +kernel
theorem ZA_row_12 : ZA.getD 12 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 12 [] := by decide +kernel
theorem ZA_row_13 : ZA.getD 13 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 13 [] := by decide +kernel
theorem ZA_row_14 : ZA.getD 14 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 14 [] := by decide +kernel
theorem ZA_row_15 : ZA.getD 15 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 15 [] := by decide +kernel
theorem ZA_row_16 : ZA.getD 16 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 16 [] := by decide +kernel
theorem ZA_row_17 : ZA.getD 17 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 17 [] := by decide +kernel
theorem ZA_row_18 : ZA.getD 18 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 18 [] := by decide +kernel
theorem ZA_row_19 : ZA.getD 19 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 19 [] := by decide +kernel
theorem ZA_row_20 : ZA.getD 20 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 20 [] := by decide +kernel
theorem ZA_row_21 : ZA.getD 21 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 21 [] := by decide +kernel
theorem ZA_row_22 : ZA.getD 22 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 22 [] := by decide +kernel
theorem ZA_row_23 : ZA.getD 23 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 23 [] := by decide +kernel
theorem ZA_row_24 : ZA.getD 24 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 24 [] := by decide +kernel
theorem ZA_row_25 : ZA.getD 25 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 25 [] := by decide +kernel
theorem ZA_row_26 : ZA.getD 26 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 26 [] := by decide +kernel
theorem ZA_row_27 : ZA.getD 27 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 27 [] := by decide +kernel
theorem ZA_row_28 : ZA.getD 28 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 28 [] := by decide +kernel
theorem ZA_row_29 : ZA.getD 29 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 29 [] := by decide +kernel
theorem ZA_row_30 : ZA.getD 30 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 30 [] := by decide +kernel
theorem ZA_row_31 : ZA.getD 31 [] = (mmT P64 (colSc (rowSc W.S2_g2 Y1A) W.S2_g2)).getD 31 [] := by decide +kernel
end FiveAxioms.FC.T2
