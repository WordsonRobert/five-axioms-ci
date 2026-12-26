import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T3.Frames
import FiveAxioms.FC.T3.NX_D
import FiveAxioms.FC.T3.RFrames
import FiveAxioms.FC.T3.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W3
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3.NX_2
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ok8 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 64).take 8) ((NX.drop 64).take 8) = true := by
  decide +kernel
theorem ok9 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 72).take 8) ((NX.drop 72).take 8) = true := by
  decide +kernel
theorem ok10 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 80).take 8) ((NX.drop 80).take 8) = true := by
  decide +kernel
theorem ok11 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 88).take 8) ((NX.drop 88).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T3.NX_2
