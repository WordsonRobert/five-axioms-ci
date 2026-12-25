import FiveAxioms.A8.S1.Data
import FiveAxioms.Defs
import FiveAxioms.ExplainDefs
import FiveAxioms.FC.EChk
import FiveAxioms.FC.RChk
import FiveAxioms.FC.T1.EFrames
import FiveAxioms.FC.T1.E_D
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

namespace FiveAxioms.FC.T1.EZ_28
open FiveAxioms.FC.Tab FiveAxioms.FC.T1

theorem ok112 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3584).take 32) ((E2P.drop 3584).take 32) = true := by
  decide +kernel
theorem ok113 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3616).take 32) ((E2P.drop 3616).take 32) = true := by
  decide +kernel
theorem ok114 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3648).take 32) ((E2P.drop 3648).take 32) = true := by
  decide +kernel
theorem ok115 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 3680).take 32) ((E2P.drop 3680).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T1.EZ_28
