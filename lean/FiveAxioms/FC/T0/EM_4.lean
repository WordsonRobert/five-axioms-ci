import FiveAxioms.A8.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T0.EFrames
import FiveAxioms.FC.T0.Frames
import FiveAxioms.FC.T0.NX_D
import FiveAxioms.FC.T0.RFrames
import FiveAxioms.FC.T0.VFrames
import FiveAxioms.FC.TabChk
import FiveAxioms.FC.VChk
import FiveAxioms.FC.W0
import FiveAxioms.FCDefs
import FiveAxioms.L2BDefs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T0.EM_4
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ok32 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 32 = true := by
  decide +kernel
theorem ok33 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 33 = true := by
  decide +kernel
theorem ok34 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 34 = true := by
  decide +kernel
theorem ok35 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 35 = true := by
  decide +kernel
theorem ok36 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 36 = true := by
  decide +kernel
theorem ok37 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 37 = true := by
  decide +kernel
theorem ok38 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 38 = true := by
  decide +kernel
theorem ok39 : chkMTc FiveAxioms.FC.W.S0_g2 FiveAxioms.FC.W.S0_Wq2 FiveAxioms.FC.W.S0_Wk2 FiveAxioms.FC.W.S0_Vp 132 261 80 MT 39 = true := by
  decide +kernel
end FiveAxioms.FC.T0.EM_4
