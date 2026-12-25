import FiveAxioms.A8.S1.Data
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S1
set_option maxRecDepth 100000

theorem cols : D1.chkCols = true := by decide +kernel

end FiveAxioms.A8.S1
