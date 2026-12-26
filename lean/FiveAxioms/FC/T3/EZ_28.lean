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

namespace FiveAxioms.FC.T3.EZ_28
open FiveAxioms.FC.Tab FiveAxioms.FC.T3

theorem ok112 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3584).take 32) ((E2P.drop 3584).take 32) = true := by
  decide +kernel
theorem ok113 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3616).take 32) ((E2P.drop 3616).take 32) = true := by
  decide +kernel
theorem ok114 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3648).take 32) ((E2P.drop 3648).take 32) = true := by
  decide +kernel
theorem ok115 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3680).take 32) ((E2P.drop 3680).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T3.EZ_28
