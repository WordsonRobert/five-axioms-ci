import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.PChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T2.Frames
import FiveAxioms.FC.T2.NX_D
import FiveAxioms.FC.T2.PFrames
import FiveAxioms.FC.T2.P_D
import FiveAxioms.FC.T2.RFrames
import FiveAxioms.FC.T2.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W2
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2.P_3
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok12 : chkPAtoms 128 35 125 78 150 114 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 384).take 32) ((PP.drop 384).take 32) = true := by
  decide +kernel
theorem ok13 : chkPAtoms 128 35 125 78 150 114 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 416).take 32) ((PP.drop 416).take 32) = true := by
  decide +kernel
theorem ok14 : chkPAtoms 128 35 125 78 150 114 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 448).take 32) ((PP.drop 448).take 32) = true := by
  decide +kernel
theorem ok15 : chkPAtoms 128 35 125 78 150 114 63 0 41 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 480).take 32) ((PP.drop 480).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T2.P_3
