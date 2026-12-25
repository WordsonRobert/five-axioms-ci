import FiveAxioms.A8.Data
open FiveAxioms
namespace FiveAxioms.A8
set_option maxRecDepth 100000

theorem cols : D0.chkCols = true := by decide +kernel

end FiveAxioms.A8
