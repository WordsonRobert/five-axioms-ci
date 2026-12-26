import FiveAxioms.A8.S2.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T2.EFrames
import FiveAxioms.FC.T2.E_D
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

namespace FiveAxioms.FC.T2.ESab_1
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ab0 : chkSab E_WB E_OFF EP Sab 1 0 = true := by
  decide +kernel
theorem ab1 : chkSab E_WB E_OFF EP Sab 1 1 = true := by
  decide +kernel
theorem ab2 : chkSab E_WB E_OFF EP Sab 1 2 = true := by
  decide +kernel
theorem ab3 : chkSab E_WB E_OFF EP Sab 1 3 = true := by
  decide +kernel
theorem ab4 : chkSab E_WB E_OFF EP Sab 1 4 = true := by
  decide +kernel
theorem ab5 : chkSab E_WB E_OFF EP Sab 1 5 = true := by
  decide +kernel
theorem ab6 : chkSab E_WB E_OFF EP Sab 1 6 = true := by
  decide +kernel
theorem ab7 : chkSab E_WB E_OFF EP Sab 1 7 = true := by
  decide +kernel
end FiveAxioms.FC.T2.ESab_1
