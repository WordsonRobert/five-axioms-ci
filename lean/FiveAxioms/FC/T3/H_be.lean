import FiveAxioms.FC.T3.H_be_0
import FiveAxioms.FC.T3.H_be_1
import FiveAxioms.FC.T3.H_be_2
import FiveAxioms.FC.T3.H_be_3

/-! FC6 H_be, seed 3: every row passes (assembled from the chunks). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3
open FiveAxioms.FC.Tab

theorem H_be_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hp : n < HP_be.length, chkRow H_be_A H_be_B H_be_RADN BE (e0 AT[n].1 AT[n].2) (unpk H_be_WB H_be_OFF 16 HP_be[n]) = true :=
  chkAtoms_all _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [H_be_0.ok0, H_be_0.ok1, H_be_0.ok2, H_be_0.ok3, H_be_1.ok4, H_be_1.ok5, H_be_1.ok6, H_be_1.ok7, H_be_2.ok8, H_be_2.ok9, H_be_2.ok10, H_be_2.ok11, H_be_3.ok12, H_be_3.ok13, H_be_3.ok14, H_be_3.ok15]) n hn
end FiveAxioms.FC.T3
