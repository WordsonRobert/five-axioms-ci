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

namespace FiveAxioms.FC.T1.EM_2
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok16 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 16 = true := by
  decide +kernel
theorem ok17 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 17 = true := by
  decide +kernel
theorem ok18 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 18 = true := by
  decide +kernel
theorem ok19 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 19 = true := by
  decide +kernel
theorem ok20 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 20 = true := by
  decide +kernel
theorem ok21 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 21 = true := by
  decide +kernel
theorem ok22 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 22 = true := by
  decide +kernel
theorem ok23 : chkMTc FiveAxioms.FC.W.S1_g2 FiveAxioms.FC.W.S1_Wq2 FiveAxioms.FC.W.S1_Wk2 FiveAxioms.FC.W.S1_Vp 130 259 80 MT 23 = true := by
  decide +kernel
end FiveAxioms.FC.T1.EM_2
