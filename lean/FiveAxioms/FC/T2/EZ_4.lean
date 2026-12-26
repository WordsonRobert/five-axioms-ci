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

namespace FiveAxioms.FC.T2.EZ_4
open FiveAxioms.FC.Tab FiveAxioms.FC.T2

theorem ok16 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 512).take 32) ((E2P.drop 512).take 32) = true := by
  decide +kernel
theorem ok17 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 544).take 32) ((E2P.drop 544).take 32) = true := by
  decide +kernel
theorem ok18 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 576).take 32) ((E2P.drop 576).take 32) = true := by
  decide +kernel
theorem ok19 : chkE2Atoms 128 110 78 E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF ((AR.drop 608).take 32) ((E2P.drop 608).take 32) = true := by
  decide +kernel
end FiveAxioms.FC.T2.EZ_4
