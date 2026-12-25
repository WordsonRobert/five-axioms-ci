import FiveAxioms.FC.T0.H_qy_0
import FiveAxioms.FC.T0.H_qy_1
import FiveAxioms.FC.T0.H_qy_2
import FiveAxioms.FC.T0.H_qy_3

/-! FC6 H_qy, seed 0: every row passes (assembled from the chunks). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T0
open FiveAxioms.FC.Tab

theorem H_qy_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hp : n < HP_qy.length, chkRow H_qy_A H_qy_B H_qy_RADN QY (e0 AT[n].1 AT[n].2) (unpk H_qy_WB H_qy_OFF 16 HP_qy[n]) = true :=
  chkAtoms_all _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [H_qy_0.ok0, H_qy_0.ok1, H_qy_0.ok2, H_qy_0.ok3, H_qy_1.ok4, H_qy_1.ok5, H_qy_1.ok6, H_qy_1.ok7, H_qy_2.ok8, H_qy_2.ok9, H_qy_2.ok10, H_qy_2.ok11, H_qy_3.ok12, H_qy_3.ok13, H_qy_3.ok14, H_qy_3.ok15]) n hn
end FiveAxioms.FC.T0
