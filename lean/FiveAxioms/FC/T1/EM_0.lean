import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.EFrames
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

namespace FiveAxioms.FC.T1.EM_0
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok0 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 0 = true := by
  decide +kernel
theorem ok1 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 1 = true := by
  decide +kernel
theorem ok2 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 2 = true := by
  decide +kernel
theorem ok3 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 3 = true := by
  decide +kernel
theorem ok4 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 4 = true := by
  decide +kernel
theorem ok5 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 5 = true := by
  decide +kernel
theorem ok6 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 6 = true := by
  decide +kernel
theorem ok7 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 7 = true := by
  decide +kernel
end FiveAxioms.FC.T1.EM_0
