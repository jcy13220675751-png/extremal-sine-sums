module

public import SinSum.FourWalkData
public import SinSum.FourNegativeEarly
public import SinSum.FourMomentTwelve

@[expose] public section

namespace SinSum.FourFinite
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

theorem table6_spec : table6 = momentRows 6 := by
  change table6 = mergeRows (scaleRows 25 (walk 12)) (scaleRows 576 (walk 10))
  rw [← w12_eq, ← w10_eq]
  apply eq_of_beq
  decide +kernel

theorem neg6_spec : neg6 = negativeRows 6 := by
  unfold negativeRows
  rw [← table6_spec]
  exact neg6_eq_table

end SinSum.FourFinite
