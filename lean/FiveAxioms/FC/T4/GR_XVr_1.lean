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

/-! FC6 row identities of XVr, rows 32..63, seed 4 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4
open FiveAxioms.FC.Tab

theorem XVr_row_32 : XVr.getD 32 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 32 [] := by decide +kernel
theorem XVr_row_33 : XVr.getD 33 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 33 [] := by decide +kernel
theorem XVr_row_34 : XVr.getD 34 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 34 [] := by decide +kernel
theorem XVr_row_35 : XVr.getD 35 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 35 [] := by decide +kernel
theorem XVr_row_36 : XVr.getD 36 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 36 [] := by decide +kernel
theorem XVr_row_37 : XVr.getD 37 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 37 [] := by decide +kernel
theorem XVr_row_38 : XVr.getD 38 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 38 [] := by decide +kernel
theorem XVr_row_39 : XVr.getD 39 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 39 [] := by decide +kernel
theorem XVr_row_40 : XVr.getD 40 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 40 [] := by decide +kernel
theorem XVr_row_41 : XVr.getD 41 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 41 [] := by decide +kernel
theorem XVr_row_42 : XVr.getD 42 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 42 [] := by decide +kernel
theorem XVr_row_43 : XVr.getD 43 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 43 [] := by decide +kernel
theorem XVr_row_44 : XVr.getD 44 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 44 [] := by decide +kernel
theorem XVr_row_45 : XVr.getD 45 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 45 [] := by decide +kernel
theorem XVr_row_46 : XVr.getD 46 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 46 [] := by decide +kernel
theorem XVr_row_47 : XVr.getD 47 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 47 [] := by decide +kernel
theorem XVr_row_48 : XVr.getD 48 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 48 [] := by decide +kernel
theorem XVr_row_49 : XVr.getD 49 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 49 [] := by decide +kernel
theorem XVr_row_50 : XVr.getD 50 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 50 [] := by decide +kernel
theorem XVr_row_51 : XVr.getD 51 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 51 [] := by decide +kernel
theorem XVr_row_52 : XVr.getD 52 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 52 [] := by decide +kernel
theorem XVr_row_53 : XVr.getD 53 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 53 [] := by decide +kernel
theorem XVr_row_54 : XVr.getD 54 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 54 [] := by decide +kernel
theorem XVr_row_55 : XVr.getD 55 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 55 [] := by decide +kernel
theorem XVr_row_56 : XVr.getD 56 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 56 [] := by decide +kernel
theorem XVr_row_57 : XVr.getD 57 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 57 [] := by decide +kernel
theorem XVr_row_58 : XVr.getD 58 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 58 [] := by decide +kernel
theorem XVr_row_59 : XVr.getD 59 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 59 [] := by decide +kernel
theorem XVr_row_60 : XVr.getD 60 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 60 [] := by decide +kernel
theorem XVr_row_61 : XVr.getD 61 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 61 [] := by decide +kernel
theorem XVr_row_62 : XVr.getD 62 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 62 [] := by decide +kernel
theorem XVr_row_63 : XVr.getD 63 [] = (subSh (mmT (rowSc W.S4_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 77 0).getD 63 [] := by decide +kernel
end FiveAxioms.FC.T4
