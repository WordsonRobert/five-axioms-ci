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

/-! FC6 row identities of XAr, rows 0..31, seed 2 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2
open FiveAxioms.FC.Tab

theorem XAr_row_0 : XAr.getD 0 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 0 [] := by decide +kernel
theorem XAr_row_1 : XAr.getD 1 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 1 [] := by decide +kernel
theorem XAr_row_2 : XAr.getD 2 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 2 [] := by decide +kernel
theorem XAr_row_3 : XAr.getD 3 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 3 [] := by decide +kernel
theorem XAr_row_4 : XAr.getD 4 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 4 [] := by decide +kernel
theorem XAr_row_5 : XAr.getD 5 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 5 [] := by decide +kernel
theorem XAr_row_6 : XAr.getD 6 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 6 [] := by decide +kernel
theorem XAr_row_7 : XAr.getD 7 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 7 [] := by decide +kernel
theorem XAr_row_8 : XAr.getD 8 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 8 [] := by decide +kernel
theorem XAr_row_9 : XAr.getD 9 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 9 [] := by decide +kernel
theorem XAr_row_10 : XAr.getD 10 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 10 [] := by decide +kernel
theorem XAr_row_11 : XAr.getD 11 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 11 [] := by decide +kernel
theorem XAr_row_12 : XAr.getD 12 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 12 [] := by decide +kernel
theorem XAr_row_13 : XAr.getD 13 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 13 [] := by decide +kernel
theorem XAr_row_14 : XAr.getD 14 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 14 [] := by decide +kernel
theorem XAr_row_15 : XAr.getD 15 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 15 [] := by decide +kernel
theorem XAr_row_16 : XAr.getD 16 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 16 [] := by decide +kernel
theorem XAr_row_17 : XAr.getD 17 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 17 [] := by decide +kernel
theorem XAr_row_18 : XAr.getD 18 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 18 [] := by decide +kernel
theorem XAr_row_19 : XAr.getD 19 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 19 [] := by decide +kernel
theorem XAr_row_20 : XAr.getD 20 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 20 [] := by decide +kernel
theorem XAr_row_21 : XAr.getD 21 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 21 [] := by decide +kernel
theorem XAr_row_22 : XAr.getD 22 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 22 [] := by decide +kernel
theorem XAr_row_23 : XAr.getD 23 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 23 [] := by decide +kernel
theorem XAr_row_24 : XAr.getD 24 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 24 [] := by decide +kernel
theorem XAr_row_25 : XAr.getD 25 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 25 [] := by decide +kernel
theorem XAr_row_26 : XAr.getD 26 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 26 [] := by decide +kernel
theorem XAr_row_27 : XAr.getD 27 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 27 [] := by decide +kernel
theorem XAr_row_28 : XAr.getD 28 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 28 [] := by decide +kernel
theorem XAr_row_29 : XAr.getD 29 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 29 [] := by decide +kernel
theorem XAr_row_30 : XAr.getD 30 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 30 [] := by decide +kernel
theorem XAr_row_31 : XAr.getD 31 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 51 0).getD 31 [] := by decide +kernel
end FiveAxioms.FC.T2
