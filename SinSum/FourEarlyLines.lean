module

public import SinSum.FourNegativeEarly

@[expose] public section

namespace SinSum.FourFinite
set_option maxRecDepth 200000
set_option maxHeartbeats 128000000
set_option Elab.async false
theorem line0 : portion (sameLine (-4, 0, 1, 1)) (momentRows 3) = 29732 := by rw [← table3_spec]; decide +kernel
theorem line1 : portion (sameLine (-3, -1, 0, 2)) (momentRows 3) = 28232 := by rw [← table3_spec]; decide +kernel
theorem line2 : portion (sameLine (-3, -1, 1, 1)) (momentRows 3) = 25232 := by rw [← table3_spec]; decide +kernel
theorem line3 : portion (sameLine (-3, 0, 0, 1)) (momentRows 3) = 19340 := by rw [← table3_spec]; decide +kernel
theorem line4 : portion (sameLine (-2, -2, 1, 1)) (momentRows 3) = 22232 := by rw [← table3_spec]; decide +kernel
theorem line5 : portion (sameLine (-2, -1, -1, 2)) (momentRows 3) = 22232 := by rw [← table3_spec]; decide +kernel
theorem line6 : portion (sameLine (-2, -1, 0, 1)) (momentRows 3) = 3056 := by rw [← table3_spec]; decide +kernel
theorem line7 : portion (sameLine (-2, 0, 0, 1)) (momentRows 3) = 30482 := by rw [← table3_spec]; decide +kernel
theorem line9 : portion (sameLine (-1, -1, 0, 1)) (momentRows 3) = 26732 := by rw [← table3_spec]; decide +kernel

end SinSum.FourFinite
