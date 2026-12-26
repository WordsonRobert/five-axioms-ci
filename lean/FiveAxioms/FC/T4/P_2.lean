import FiveAxioms.A8.S4.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.PChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T4.Frames
import FiveAxioms.FC.T4.NX_D
import FiveAxioms.FC.T4.PFrames
import FiveAxioms.FC.T4.P_D
import FiveAxioms.FC.T4.RFrames
import FiveAxioms.FC.T4.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W4
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T4.P_2
open FiveAxioms.FC.Tab FiveAxioms.FC.T4

theorem ok8 : chkPAtoms 128 36 122 81 151 111 63 0 39 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 256).take 32) ((PP.drop 256).take 32) = true := by
  decide +kernel
theorem ok9 : chkPAtoms 128 36 122 81 151 111 63 0 39 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 288).take 32) ((PP.drop 288).take 32) = true := by
  decide +kernel
theorem ok10 : chkPAtoms 128 36 122 81 151 111 63 0 39 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 320).take 32) ((PP.drop 320).take 32) = true := by
  decide +kernel
theorem ok11 : chkPAtoms 128 36 122 81 151 111 63 0 39 P_RP P_RV UQ CC C1 e0 SIG NX NX_WB NX_OFF P_WB P_OFF ((AT.drop 352).take 32) ((PP.drop 352).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T4.P_2
