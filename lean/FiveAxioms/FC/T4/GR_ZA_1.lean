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

/-! FC6 row identities of ZA, rows 32..63, seed 4 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4
open FiveAxioms.FC.Tab

theorem ZA_row_32 : ZA.getD 32 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 32 [] := by decide +kernel
theorem ZA_row_33 : ZA.getD 33 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 33 [] := by decide +kernel
theorem ZA_row_34 : ZA.getD 34 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 34 [] := by decide +kernel
theorem ZA_row_35 : ZA.getD 35 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 35 [] := by decide +kernel
theorem ZA_row_36 : ZA.getD 36 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 36 [] := by decide +kernel
theorem ZA_row_37 : ZA.getD 37 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 37 [] := by decide +kernel
theorem ZA_row_38 : ZA.getD 38 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 38 [] := by decide +kernel
theorem ZA_row_39 : ZA.getD 39 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 39 [] := by decide +kernel
theorem ZA_row_40 : ZA.getD 40 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 40 [] := by decide +kernel
theorem ZA_row_41 : ZA.getD 41 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 41 [] := by decide +kernel
theorem ZA_row_42 : ZA.getD 42 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 42 [] := by decide +kernel
theorem ZA_row_43 : ZA.getD 43 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 43 [] := by decide +kernel
theorem ZA_row_44 : ZA.getD 44 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 44 [] := by decide +kernel
theorem ZA_row_45 : ZA.getD 45 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 45 [] := by decide +kernel
theorem ZA_row_46 : ZA.getD 46 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 46 [] := by decide +kernel
theorem ZA_row_47 : ZA.getD 47 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 47 [] := by decide +kernel
theorem ZA_row_48 : ZA.getD 48 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 48 [] := by decide +kernel
theorem ZA_row_49 : ZA.getD 49 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 49 [] := by decide +kernel
theorem ZA_row_50 : ZA.getD 50 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 50 [] := by decide +kernel
theorem ZA_row_51 : ZA.getD 51 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 51 [] := by decide +kernel
theorem ZA_row_52 : ZA.getD 52 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 52 [] := by decide +kernel
theorem ZA_row_53 : ZA.getD 53 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 53 [] := by decide +kernel
theorem ZA_row_54 : ZA.getD 54 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 54 [] := by decide +kernel
theorem ZA_row_55 : ZA.getD 55 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 55 [] := by decide +kernel
theorem ZA_row_56 : ZA.getD 56 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 56 [] := by decide +kernel
theorem ZA_row_57 : ZA.getD 57 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 57 [] := by decide +kernel
theorem ZA_row_58 : ZA.getD 58 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 58 [] := by decide +kernel
theorem ZA_row_59 : ZA.getD 59 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 59 [] := by decide +kernel
theorem ZA_row_60 : ZA.getD 60 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 60 [] := by decide +kernel
theorem ZA_row_61 : ZA.getD 61 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 61 [] := by decide +kernel
theorem ZA_row_62 : ZA.getD 62 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 62 [] := by decide +kernel
theorem ZA_row_63 : ZA.getD 63 [] = (mmT P64 (colSc (rowSc W.S4_g2 Y1A) W.S4_g2)).getD 63 [] := by decide +kernel
end FiveAxioms.FC.T4
