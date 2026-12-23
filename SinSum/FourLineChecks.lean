module

public import SinSum.FourEarlyLines
public import SinSum.FourNegativeData

@[expose] public section

namespace SinSum.FourFinite
set_option maxRecDepth 200000
set_option maxHeartbeats 128000000
set_option Elab.async false
private theorem line8 : portion (sameLine (-1, -1, -1, 1)) (momentRows 6) = 33523392 := by
  rw [← table6_spec,exceptional_table_line]

/-- Measured line contribution in each of the ten primitive, canonical first directions. -/
theorem positive_line {h : Quad} (hh : h ∈ canonicalFirst) :
    0 < portion (sameLine h) (momentRows (nextOrder h)) := by
  simp only [canonicalFirst,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 0 < portion (sameLine (-4, 0, 1, 1)) (momentRows 3); rw [line0]; decide
  · change 0 < portion (sameLine (-3, -1, 0, 2)) (momentRows 3); rw [line1]; decide
  · change 0 < portion (sameLine (-3, -1, 1, 1)) (momentRows 3); rw [line2]; decide
  · change 0 < portion (sameLine (-3, 0, 0, 1)) (momentRows 3); rw [line3]; decide
  · change 0 < portion (sameLine (-2, -2, 1, 1)) (momentRows 3); rw [line4]; decide
  · change 0 < portion (sameLine (-2, -1, -1, 2)) (momentRows 3); rw [line5]; decide
  · change 0 < portion (sameLine (-2, -1, 0, 1)) (momentRows 3); rw [line6]; decide
  · change 0 < portion (sameLine (-2, 0, 0, 1)) (momentRows 3); rw [line7]; decide
  · change 0 < portion (sameLine (-1, -1, -1, 1)) (momentRows 6); rw [line8]; decide
  · change 0 < portion (sameLine (-1, -1, 0, 1)) (momentRows 3); rw [line9]; decide

end SinSum.FourFinite
