import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.Frames
import FiveAxioms.FC.T1.NX_D
import FiveAxioms.FC.T1.RFrames
import FiveAxioms.FC.T1.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W1
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T1.NX_2
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok8 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 64).take 8) ((NX.drop 64).take 8) = true := by
  decide +kernel
theorem ok9 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 72).take 8) ((NX.drop 72).take 8) = true := by
  decide +kernel
theorem ok10 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 80).take 8) ((NX.drop 80).take 8) = true := by
  decide +kernel
theorem ok11 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 88).take 8) ((NX.drop 88).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T1.NX_2
