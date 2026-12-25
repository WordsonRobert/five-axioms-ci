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

/-! FC6 row identities of X1r, rows 0..31, seed 1 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1
open FiveAxioms.FC.Tab

theorem X1r_row_0 : X1r.getD 0 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 0 [] := by decide +kernel
theorem X1r_row_1 : X1r.getD 1 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 1 [] := by decide +kernel
theorem X1r_row_2 : X1r.getD 2 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 2 [] := by decide +kernel
theorem X1r_row_3 : X1r.getD 3 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 3 [] := by decide +kernel
theorem X1r_row_4 : X1r.getD 4 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 4 [] := by decide +kernel
theorem X1r_row_5 : X1r.getD 5 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 5 [] := by decide +kernel
theorem X1r_row_6 : X1r.getD 6 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 6 [] := by decide +kernel
theorem X1r_row_7 : X1r.getD 7 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 7 [] := by decide +kernel
theorem X1r_row_8 : X1r.getD 8 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 8 [] := by decide +kernel
theorem X1r_row_9 : X1r.getD 9 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 9 [] := by decide +kernel
theorem X1r_row_10 : X1r.getD 10 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 10 [] := by decide +kernel
theorem X1r_row_11 : X1r.getD 11 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 11 [] := by decide +kernel
theorem X1r_row_12 : X1r.getD 12 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 12 [] := by decide +kernel
theorem X1r_row_13 : X1r.getD 13 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 13 [] := by decide +kernel
theorem X1r_row_14 : X1r.getD 14 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 14 [] := by decide +kernel
theorem X1r_row_15 : X1r.getD 15 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 15 [] := by decide +kernel
theorem X1r_row_16 : X1r.getD 16 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 16 [] := by decide +kernel
theorem X1r_row_17 : X1r.getD 17 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 17 [] := by decide +kernel
theorem X1r_row_18 : X1r.getD 18 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 18 [] := by decide +kernel
theorem X1r_row_19 : X1r.getD 19 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 19 [] := by decide +kernel
theorem X1r_row_20 : X1r.getD 20 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 20 [] := by decide +kernel
theorem X1r_row_21 : X1r.getD 21 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 21 [] := by decide +kernel
theorem X1r_row_22 : X1r.getD 22 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 22 [] := by decide +kernel
theorem X1r_row_23 : X1r.getD 23 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 23 [] := by decide +kernel
theorem X1r_row_24 : X1r.getD 24 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 24 [] := by decide +kernel
theorem X1r_row_25 : X1r.getD 25 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 25 [] := by decide +kernel
theorem X1r_row_26 : X1r.getD 26 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 26 [] := by decide +kernel
theorem X1r_row_27 : X1r.getD 27 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 27 [] := by decide +kernel
theorem X1r_row_28 : X1r.getD 28 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 28 [] := by decide +kernel
theorem X1r_row_29 : X1r.getD 29 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 29 [] := by decide +kernel
theorem X1r_row_30 : X1r.getD 30 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 30 [] := by decide +kernel
theorem X1r_row_31 : X1r.getD 31 [] = (subSh (mmT (rowSc FiveAxioms.A8.D1_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 84 0).getD 31 [] := by decide +kernel
end FiveAxioms.FC.T1
