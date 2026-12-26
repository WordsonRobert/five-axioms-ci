import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.GChk
import FiveAxioms.FC.HSem
import FiveAxioms.FC.MatL
import FiveAxioms.FC.PChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T4.Frames
import FiveAxioms.FC.T4.GFrames
import FiveAxioms.FC.T4.NX_D
import FiveAxioms.FC.T4.PFrames
import FiveAxioms.FC.T4.RFrames
import FiveAxioms.FC.T4.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W4
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

/-! FC6 row identities of Y1V, rows 32..63, seed 4 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4
open FiveAxioms.FC.Tab

theorem Y1V_row_32 : Y1V.getD 32 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 32 [] := by decide +kernel
theorem Y1V_row_33 : Y1V.getD 33 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 33 [] := by decide +kernel
theorem Y1V_row_34 : Y1V.getD 34 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 34 [] := by decide +kernel
theorem Y1V_row_35 : Y1V.getD 35 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 35 [] := by decide +kernel
theorem Y1V_row_36 : Y1V.getD 36 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 36 [] := by decide +kernel
theorem Y1V_row_37 : Y1V.getD 37 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 37 [] := by decide +kernel
theorem Y1V_row_38 : Y1V.getD 38 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 38 [] := by decide +kernel
theorem Y1V_row_39 : Y1V.getD 39 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 39 [] := by decide +kernel
theorem Y1V_row_40 : Y1V.getD 40 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 40 [] := by decide +kernel
theorem Y1V_row_41 : Y1V.getD 41 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 41 [] := by decide +kernel
theorem Y1V_row_42 : Y1V.getD 42 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 42 [] := by decide +kernel
theorem Y1V_row_43 : Y1V.getD 43 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 43 [] := by decide +kernel
theorem Y1V_row_44 : Y1V.getD 44 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 44 [] := by decide +kernel
theorem Y1V_row_45 : Y1V.getD 45 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 45 [] := by decide +kernel
theorem Y1V_row_46 : Y1V.getD 46 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 46 [] := by decide +kernel
theorem Y1V_row_47 : Y1V.getD 47 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 47 [] := by decide +kernel
theorem Y1V_row_48 : Y1V.getD 48 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 48 [] := by decide +kernel
theorem Y1V_row_49 : Y1V.getD 49 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 49 [] := by decide +kernel
theorem Y1V_row_50 : Y1V.getD 50 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 50 [] := by decide +kernel
theorem Y1V_row_51 : Y1V.getD 51 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 51 [] := by decide +kernel
theorem Y1V_row_52 : Y1V.getD 52 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 52 [] := by decide +kernel
theorem Y1V_row_53 : Y1V.getD 53 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 53 [] := by decide +kernel
theorem Y1V_row_54 : Y1V.getD 54 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 54 [] := by decide +kernel
theorem Y1V_row_55 : Y1V.getD 55 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 55 [] := by decide +kernel
theorem Y1V_row_56 : Y1V.getD 56 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 56 [] := by decide +kernel
theorem Y1V_row_57 : Y1V.getD 57 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 57 [] := by decide +kernel
theorem Y1V_row_58 : Y1V.getD 58 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 58 [] := by decide +kernel
theorem Y1V_row_59 : Y1V.getD 59 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 59 [] := by decide +kernel
theorem Y1V_row_60 : Y1V.getD 60 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 60 [] := by decide +kernel
theorem Y1V_row_61 : Y1V.getD 61 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 61 [] := by decide +kernel
theorem Y1V_row_62 : Y1V.getD 62 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 62 [] := by decide +kernel
theorem Y1V_row_63 : Y1V.getD 63 [] = (mmT W.S4_Wv2 (trL 64 W.S4_Wo2)).getD 63 [] := by decide +kernel
end FiveAxioms.FC.T4
