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

/-! FC6 row identities of X1r, rows 32..63, seed 2 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2
open FiveAxioms.FC.Tab

theorem X1r_row_32 : X1r.getD 32 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 32 [] := by decide +kernel
theorem X1r_row_33 : X1r.getD 33 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 33 [] := by decide +kernel
theorem X1r_row_34 : X1r.getD 34 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 34 [] := by decide +kernel
theorem X1r_row_35 : X1r.getD 35 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 35 [] := by decide +kernel
theorem X1r_row_36 : X1r.getD 36 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 36 [] := by decide +kernel
theorem X1r_row_37 : X1r.getD 37 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 37 [] := by decide +kernel
theorem X1r_row_38 : X1r.getD 38 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 38 [] := by decide +kernel
theorem X1r_row_39 : X1r.getD 39 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 39 [] := by decide +kernel
theorem X1r_row_40 : X1r.getD 40 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 40 [] := by decide +kernel
theorem X1r_row_41 : X1r.getD 41 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 41 [] := by decide +kernel
theorem X1r_row_42 : X1r.getD 42 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 42 [] := by decide +kernel
theorem X1r_row_43 : X1r.getD 43 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 43 [] := by decide +kernel
theorem X1r_row_44 : X1r.getD 44 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 44 [] := by decide +kernel
theorem X1r_row_45 : X1r.getD 45 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 45 [] := by decide +kernel
theorem X1r_row_46 : X1r.getD 46 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 46 [] := by decide +kernel
theorem X1r_row_47 : X1r.getD 47 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 47 [] := by decide +kernel
theorem X1r_row_48 : X1r.getD 48 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 48 [] := by decide +kernel
theorem X1r_row_49 : X1r.getD 49 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 49 [] := by decide +kernel
theorem X1r_row_50 : X1r.getD 50 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 50 [] := by decide +kernel
theorem X1r_row_51 : X1r.getD 51 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 51 [] := by decide +kernel
theorem X1r_row_52 : X1r.getD 52 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 52 [] := by decide +kernel
theorem X1r_row_53 : X1r.getD 53 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 53 [] := by decide +kernel
theorem X1r_row_54 : X1r.getD 54 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 54 [] := by decide +kernel
theorem X1r_row_55 : X1r.getD 55 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 55 [] := by decide +kernel
theorem X1r_row_56 : X1r.getD 56 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 56 [] := by decide +kernel
theorem X1r_row_57 : X1r.getD 57 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 57 [] := by decide +kernel
theorem X1r_row_58 : X1r.getD 58 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 58 [] := by decide +kernel
theorem X1r_row_59 : X1r.getD 59 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 59 [] := by decide +kernel
theorem X1r_row_60 : X1r.getD 60 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 60 [] := by decide +kernel
theorem X1r_row_61 : X1r.getD 61 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 61 [] := by decide +kernel
theorem X1r_row_62 : X1r.getD 62 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 62 [] := by decide +kernel
theorem X1r_row_63 : X1r.getD 63 [] = (subSh (mmT (rowSc FiveAxioms.A8.D2_gI Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) 83 0).getD 63 [] := by decide +kernel
end FiveAxioms.FC.T2
