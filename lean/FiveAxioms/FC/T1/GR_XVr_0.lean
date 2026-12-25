import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.GChk
import FiveAxioms.FC.HSem
import FiveAxioms.FC.MatL
import FiveAxioms.FC.PChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.Frames
import FiveAxioms.FC.T1.GFrames
import FiveAxioms.FC.T1.NX_D
import FiveAxioms.FC.T1.PFrames
import FiveAxioms.FC.T1.RFrames
import FiveAxioms.FC.T1.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W1
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

/-! FC6 row identities of XVr, rows 0..31, seed 1 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1
open FiveAxioms.FC.Tab

theorem XVr_row_0 : XVr.getD 0 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 0 [] := by decide +kernel
theorem XVr_row_1 : XVr.getD 1 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 1 [] := by decide +kernel
theorem XVr_row_2 : XVr.getD 2 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 2 [] := by decide +kernel
theorem XVr_row_3 : XVr.getD 3 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 3 [] := by decide +kernel
theorem XVr_row_4 : XVr.getD 4 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 4 [] := by decide +kernel
theorem XVr_row_5 : XVr.getD 5 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 5 [] := by decide +kernel
theorem XVr_row_6 : XVr.getD 6 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 6 [] := by decide +kernel
theorem XVr_row_7 : XVr.getD 7 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 7 [] := by decide +kernel
theorem XVr_row_8 : XVr.getD 8 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 8 [] := by decide +kernel
theorem XVr_row_9 : XVr.getD 9 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 9 [] := by decide +kernel
theorem XVr_row_10 : XVr.getD 10 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 10 [] := by decide +kernel
theorem XVr_row_11 : XVr.getD 11 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 11 [] := by decide +kernel
theorem XVr_row_12 : XVr.getD 12 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 12 [] := by decide +kernel
theorem XVr_row_13 : XVr.getD 13 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 13 [] := by decide +kernel
theorem XVr_row_14 : XVr.getD 14 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 14 [] := by decide +kernel
theorem XVr_row_15 : XVr.getD 15 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 15 [] := by decide +kernel
theorem XVr_row_16 : XVr.getD 16 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 16 [] := by decide +kernel
theorem XVr_row_17 : XVr.getD 17 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 17 [] := by decide +kernel
theorem XVr_row_18 : XVr.getD 18 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 18 [] := by decide +kernel
theorem XVr_row_19 : XVr.getD 19 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 19 [] := by decide +kernel
theorem XVr_row_20 : XVr.getD 20 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 20 [] := by decide +kernel
theorem XVr_row_21 : XVr.getD 21 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 21 [] := by decide +kernel
theorem XVr_row_22 : XVr.getD 22 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 22 [] := by decide +kernel
theorem XVr_row_23 : XVr.getD 23 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 23 [] := by decide +kernel
theorem XVr_row_24 : XVr.getD 24 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 24 [] := by decide +kernel
theorem XVr_row_25 : XVr.getD 25 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 25 [] := by decide +kernel
theorem XVr_row_26 : XVr.getD 26 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 26 [] := by decide +kernel
theorem XVr_row_27 : XVr.getD 27 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 27 [] := by decide +kernel
theorem XVr_row_28 : XVr.getD 28 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 28 [] := by decide +kernel
theorem XVr_row_29 : XVr.getD 29 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 29 [] := by decide +kernel
theorem XVr_row_30 : XVr.getD 30 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 30 [] := by decide +kernel
theorem XVr_row_31 : XVr.getD 31 [] = (subSh (mmT (rowSc W.S1_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) 80 0).getD 31 [] := by decide +kernel
end FiveAxioms.FC.T1
