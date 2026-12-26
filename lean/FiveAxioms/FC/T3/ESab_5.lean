import FiveAxioms.A8.S3.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T3.EFrames
import FiveAxioms.FC.T3.E_D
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

namespace FiveAxioms.FC.T3.ESab_5
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ab0 : chkSab E_WB E_OFF EP Sab 5 0 = true := by
  decide +kernel
theorem ab1 : chkSab E_WB E_OFF EP Sab 5 1 = true := by
  decide +kernel
theorem ab2 : chkSab E_WB E_OFF EP Sab 5 2 = true := by
  decide +kernel
theorem ab3 : chkSab E_WB E_OFF EP Sab 5 3 = true := by
  decide +kernel
theorem ab4 : chkSab E_WB E_OFF EP Sab 5 4 = true := by
  decide +kernel
theorem ab5 : chkSab E_WB E_OFF EP Sab 5 5 = true := by
  decide +kernel
theorem ab6 : chkSab E_WB E_OFF EP Sab 5 6 = true := by
  decide +kernel
theorem ab7 : chkSab E_WB E_OFF EP Sab 5 7 = true := by
  decide +kernel
end FiveAxioms.FC.T3.ESab_5
