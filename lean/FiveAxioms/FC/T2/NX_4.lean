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

namespace FiveAxioms.FC.T2.NX_4
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok16 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 128).take 8) ((NX.drop 128).take 8) = true := by
  decide +kernel
theorem ok17 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 136).take 8) ((NX.drop 136).take 8) = true := by
  decide +kernel
theorem ok18 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 144).take 8) ((NX.drop 144).take 8) = true := by
  decide +kernel
theorem ok19 : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop 152).take 8) ((NX.drop 152).take 8) = true := by
  decide +kernel
end FiveAxioms.FC.T2.NX_4
