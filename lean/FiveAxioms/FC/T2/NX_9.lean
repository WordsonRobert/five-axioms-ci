import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T2.Frames
import FiveAxioms.FC.T2.NX_D
import FiveAxioms.FC.T2.RFrames
import FiveAxioms.FC.T2.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W2
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T2.NX_9
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok36 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 288).take 8) ((NX.drop 288).take 8) = true := by
  decide +kernel
theorem ok37 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 296).take 8) ((NX.drop 296).take 8) = true := by
  decide +kernel
theorem ok38 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 304).take 8) ((NX.drop 304).take 8) = true := by
  decide +kernel
theorem ok39 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 312).take 8) ((NX.drop 312).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T2.NX_9
