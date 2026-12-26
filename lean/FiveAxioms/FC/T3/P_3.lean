import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.PChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T3.Frames
import FiveAxioms.FC.T3.NX_D
import FiveAxioms.FC.T3.PFrames
import FiveAxioms.FC.T3.P_D
import FiveAxioms.FC.T3.RFrames
import FiveAxioms.FC.T3.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W3
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3.P_3
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ok12 : chkPAtoms 128 35 124 82 148 113 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 384).take 32) ((PP.drop 384).take 32) = true := by
  decide +kernel
theorem ok13 : chkPAtoms 128 35 124 82 148 113 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 416).take 32) ((PP.drop 416).take 32) = true := by
  decide +kernel
theorem ok14 : chkPAtoms 128 35 124 82 148 113 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 448).take 32) ((PP.drop 448).take 32) = true := by
  decide +kernel
theorem ok15 : chkPAtoms 128 35 124 82 148 113 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 480).take 32) ((PP.drop 480).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T3.P_3
