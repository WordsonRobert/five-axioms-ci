import FiveAxioms.FC.T3.H_Fq_0
import FiveAxioms.FC.T3.H_Fq_1
import FiveAxioms.FC.T3.H_Fq_2
import FiveAxioms.FC.T3.H_Fq_3

/-! FC6 H_Fq, seed 3: every row passes (assembled from the chunks). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FiveAxioms.FC.T3
open FiveAxioms.FC.Tab

theorem H_Fq_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hp : n < HP_Fq.length, chkRow H_Fq_A H_Fq_B H_Fq_RADN FQ (e0 AT[n].1 AT[n].2) (unpk H_Fq_WB H_Fq_OFF 16 HP_Fq[n]) = true :=
  chkAtoms_all _ _ _ _ _ _ _ _ _ _ 32 16 (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [H_Fq_0.ok0, H_Fq_0.ok1, H_Fq_0.ok2, H_Fq_0.ok3, H_Fq_1.ok4, H_Fq_1.ok5, H_Fq_1.ok6, H_Fq_1.ok7, H_Fq_2.ok8, H_Fq_2.ok9, H_Fq_2.ok10, H_Fq_2.ok11, H_Fq_3.ok12, H_Fq_3.ok13, H_Fq_3.ok14, H_Fq_3.ok15]) n hn
end FiveAxioms.FC.T3
