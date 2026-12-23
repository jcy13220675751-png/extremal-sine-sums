import SinSum.FourWalkEarly
import SinSum.FourNegativeLists

namespace SinSum.FourFinite
open Lean Elab Command
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

elab "quotedMoment4% " n:num : term => pure (toExpr (momentRows n.getNat))

def table3 : Rows := quotedMoment4% 3

theorem table3_spec : table3 = momentRows 3 := by
  change table3 = mergeRows (scaleRows (-25) (walk 6)) (scaleRows (-576) (walk 4))
  rw [← w6_eq, ← w4_eq]
  decide +kernel

theorem neg3_spec : neg3 = negativeRows 3 := by
  unfold negativeRows
  rw [← table3_spec]
  decide +kernel

end SinSum.FourFinite
