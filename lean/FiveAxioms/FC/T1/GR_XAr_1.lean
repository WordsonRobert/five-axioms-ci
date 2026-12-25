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

/-! FC6 row identities of XAr, rows 32..63, seed 1 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1
open FiveAxioms.FC.Tab

theorem XAr_row_32 : XAr.getD 32 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 32 [] := by decide +kernel
theorem XAr_row_33 : XAr.getD 33 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 33 [] := by decide +kernel
theorem XAr_row_34 : XAr.getD 34 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 34 [] := by decide +kernel
theorem XAr_row_35 : XAr.getD 35 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 35 [] := by decide +kernel
theorem XAr_row_36 : XAr.getD 36 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 36 [] := by decide +kernel
theorem XAr_row_37 : XAr.getD 37 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 37 [] := by decide +kernel
theorem XAr_row_38 : XAr.getD 38 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 38 [] := by decide +kernel
theorem XAr_row_39 : XAr.getD 39 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 39 [] := by decide +kernel
theorem XAr_row_40 : XAr.getD 40 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 40 [] := by decide +kernel
theorem XAr_row_41 : XAr.getD 41 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 41 [] := by decide +kernel
theorem XAr_row_42 : XAr.getD 42 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 42 [] := by decide +kernel
theorem XAr_row_43 : XAr.getD 43 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 43 [] := by decide +kernel
theorem XAr_row_44 : XAr.getD 44 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 44 [] := by decide +kernel
theorem XAr_row_45 : XAr.getD 45 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 45 [] := by decide +kernel
theorem XAr_row_46 : XAr.getD 46 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 46 [] := by decide +kernel
theorem XAr_row_47 : XAr.getD 47 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 47 [] := by decide +kernel
theorem XAr_row_48 : XAr.getD 48 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 48 [] := by decide +kernel
theorem XAr_row_49 : XAr.getD 49 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 49 [] := by decide +kernel
theorem XAr_row_50 : XAr.getD 50 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 50 [] := by decide +kernel
theorem XAr_row_51 : XAr.getD 51 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 51 [] := by decide +kernel
theorem XAr_row_52 : XAr.getD 52 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 52 [] := by decide +kernel
theorem XAr_row_53 : XAr.getD 53 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 53 [] := by decide +kernel
theorem XAr_row_54 : XAr.getD 54 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 54 [] := by decide +kernel
theorem XAr_row_55 : XAr.getD 55 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 55 [] := by decide +kernel
theorem XAr_row_56 : XAr.getD 56 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 56 [] := by decide +kernel
theorem XAr_row_57 : XAr.getD 57 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 57 [] := by decide +kernel
theorem XAr_row_58 : XAr.getD 58 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 58 [] := by decide +kernel
theorem XAr_row_59 : XAr.getD 59 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 59 [] := by decide +kernel
theorem XAr_row_60 : XAr.getD 60 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 60 [] := by decide +kernel
theorem XAr_row_61 : XAr.getD 61 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 61 [] := by decide +kernel
theorem XAr_row_62 : XAr.getD 62 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 62 [] := by decide +kernel
theorem XAr_row_63 : XAr.getD 63 [] = (subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) 46 0).getD 63 [] := by decide +kernel
end FiveAxioms.FC.T1
