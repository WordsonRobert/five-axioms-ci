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

namespace FiveAxioms.FC.T3.ES_6
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem i40 : chkSi E_WB E_OFF EP Si 40 = true := by
  decide +kernel
theorem i41 : chkSi E_WB E_OFF EP Si 41 = true := by
  decide +kernel
theorem i42 : chkSi E_WB E_OFF EP Si 42 = true := by
  decide +kernel
theorem i43 : chkSi E_WB E_OFF EP Si 43 = true := by
  decide +kernel
theorem i44 : chkSi E_WB E_OFF EP Si 44 = true := by
  decide +kernel
theorem i45 : chkSi E_WB E_OFF EP Si 45 = true := by
  decide +kernel
theorem i46 : chkSi E_WB E_OFF EP Si 46 = true := by
  decide +kernel
theorem i47 : chkSi E_WB E_OFF EP Si 47 = true := by
  decide +kernel
end FiveAxioms.FC.T3.ES_6
