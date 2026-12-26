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

namespace FiveAxioms.FC.T2.NX_10
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok40 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 320).take 8) ((NX.drop 320).take 8) = true := by
  decide +kernel
theorem ok41 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 328).take 8) ((NX.drop 328).take 8) = true := by
  decide +kernel
theorem ok42 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 336).take 8) ((NX.drop 336).take 8) = true := by
  decide +kernel
theorem ok43 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 344).take 8) ((NX.drop 344).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T2.NX_10
