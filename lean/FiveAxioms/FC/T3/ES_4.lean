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

namespace FiveAxioms.FC.T3.ES_4
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem i24 : chkSi E_WB E_OFF EP Si 24 = true := by
  decide +kernel
theorem i25 : chkSi E_WB E_OFF EP Si 25 = true := by
  decide +kernel
theorem i26 : chkSi E_WB E_OFF EP Si 26 = true := by
  decide +kernel
theorem i27 : chkSi E_WB E_OFF EP Si 27 = true := by
  decide +kernel
theorem i28 : chkSi E_WB E_OFF EP Si 28 = true := by
  decide +kernel
theorem i29 : chkSi E_WB E_OFF EP Si 29 = true := by
  decide +kernel
theorem i30 : chkSi E_WB E_OFF EP Si 30 = true := by
  decide +kernel
theorem i31 : chkSi E_WB E_OFF EP Si 31 = true := by
  decide +kernel
end FiveAxioms.FC.T3.ES_4
