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

/-! FC6 row identities of Y11, rows 32..63, seed 3 (generated). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3
open FiveAxioms.FC.Tab

theorem Y11_row_32 : Y11.getD 32 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 32 [] := by decide +kernel
theorem Y11_row_33 : Y11.getD 33 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 33 [] := by decide +kernel
theorem Y11_row_34 : Y11.getD 34 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 34 [] := by decide +kernel
theorem Y11_row_35 : Y11.getD 35 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 35 [] := by decide +kernel
theorem Y11_row_36 : Y11.getD 36 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 36 [] := by decide +kernel
theorem Y11_row_37 : Y11.getD 37 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 37 [] := by decide +kernel
theorem Y11_row_38 : Y11.getD 38 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 38 [] := by decide +kernel
theorem Y11_row_39 : Y11.getD 39 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 39 [] := by decide +kernel
theorem Y11_row_40 : Y11.getD 40 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 40 [] := by decide +kernel
theorem Y11_row_41 : Y11.getD 41 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 41 [] := by decide +kernel
theorem Y11_row_42 : Y11.getD 42 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 42 [] := by decide +kernel
theorem Y11_row_43 : Y11.getD 43 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 43 [] := by decide +kernel
theorem Y11_row_44 : Y11.getD 44 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 44 [] := by decide +kernel
theorem Y11_row_45 : Y11.getD 45 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 45 [] := by decide +kernel
theorem Y11_row_46 : Y11.getD 46 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 46 [] := by decide +kernel
theorem Y11_row_47 : Y11.getD 47 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 47 [] := by decide +kernel
theorem Y11_row_48 : Y11.getD 48 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 48 [] := by decide +kernel
theorem Y11_row_49 : Y11.getD 49 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 49 [] := by decide +kernel
theorem Y11_row_50 : Y11.getD 50 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 50 [] := by decide +kernel
theorem Y11_row_51 : Y11.getD 51 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 51 [] := by decide +kernel
theorem Y11_row_52 : Y11.getD 52 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 52 [] := by decide +kernel
theorem Y11_row_53 : Y11.getD 53 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 53 [] := by decide +kernel
theorem Y11_row_54 : Y11.getD 54 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 54 [] := by decide +kernel
theorem Y11_row_55 : Y11.getD 55 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 55 [] := by decide +kernel
theorem Y11_row_56 : Y11.getD 56 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 56 [] := by decide +kernel
theorem Y11_row_57 : Y11.getD 57 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 57 [] := by decide +kernel
theorem Y11_row_58 : Y11.getD 58 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 58 [] := by decide +kernel
theorem Y11_row_59 : Y11.getD 59 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 59 [] := by decide +kernel
theorem Y11_row_60 : Y11.getD 60 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 60 [] := by decide +kernel
theorem Y11_row_61 : Y11.getD 61 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 61 [] := by decide +kernel
theorem Y11_row_62 : Y11.getD 62 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 62 [] := by decide +kernel
theorem Y11_row_63 : Y11.getD 63 [] = (mmT W.S3_Wv (trL 64 W.S3_Wo)).getD 63 [] := by decide +kernel
end FiveAxioms.FC.T3
