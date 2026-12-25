import FiveAxioms.A8.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T0.EFrames
import FiveAxioms.FC.T0.E_D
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

namespace FiveAxioms.FC.T0.ESab_7
open FiveAxioms.FC.Tab FiveAxioms.FC.T0

theorem ab0 : chkSab E_WB E_OFF EP Sab 7 0 = true := by
  decide +kernel
theorem ab1 : chkSab E_WB E_OFF EP Sab 7 1 = true := by
  decide +kernel
theorem ab2 : chkSab E_WB E_OFF EP Sab 7 2 = true := by
  decide +kernel
theorem ab3 : chkSab E_WB E_OFF EP Sab 7 3 = true := by
  decide +kernel
theorem ab4 : chkSab E_WB E_OFF EP Sab 7 4 = true := by
  decide +kernel
theorem ab5 : chkSab E_WB E_OFF EP Sab 7 5 = true := by
  decide +kernel
theorem ab6 : chkSab E_WB E_OFF EP Sab 7 6 = true := by
  decide +kernel
theorem ab7 : chkSab E_WB E_OFF EP Sab 7 7 = true := by
  decide +kernel
end FiveAxioms.FC.T0.ESab_7
