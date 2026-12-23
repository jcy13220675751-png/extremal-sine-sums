import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified240 : verifiedPlane plane240 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane240.rad+1)).all (compactRow plane240)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified241 : verifiedPlane plane241 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane241.rad+1)).all (compactRow plane241)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified242 : verifiedPlane plane242 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane242.rad+1)).all (compactRow plane242)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified243 : verifiedPlane plane243 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane243.rad+1)).all (compactRow plane243)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified244 : verifiedPlane plane244 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane244.rad+1)).all (compactRow plane244)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified245 : verifiedPlane plane245 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane245.rad+1)).all (compactRow plane245)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified246 : verifiedPlane plane246 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane246.rad+1)).all (compactRow plane246)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified247 : verifiedPlane plane247 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane247.rad+1)).all (compactRow plane247)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified248 : verifiedPlane plane248 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane248.rad+1)).all (compactRow plane248)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified249 : verifiedPlane plane249 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane249.rad+1)).all (compactRow plane249)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified250 : verifiedPlane plane250 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane250.rad+1)).all (compactRow plane250)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified251 : verifiedPlane plane251 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane251.rad+1)).all (compactRow plane251)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified252 : verifiedPlane plane252 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane252.rad+1)).all (compactRow plane252)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified253 : verifiedPlane plane253 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane253.rad+1)).all (compactRow plane253)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified254 : verifiedPlane plane254 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane254.rad+1)).all (compactRow plane254)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified255 : verifiedPlane plane255 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane255.rad+1)).all (compactRow plane255)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified256 : verifiedPlane plane256 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane256.rad+1)).all (compactRow plane256)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified257 : verifiedPlane plane257 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane257.rad+1)).all (compactRow plane257)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified258 : verifiedPlane plane258 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane258.rad+1)).all (compactRow plane258)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified259 : verifiedPlane plane259 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane259.rad+1)).all (compactRow plane259)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group12Verified : ∀ P ∈ group12, verifiedPlane P := by
  simp [group12,verified240,verified241,verified242,verified243,verified244,verified245,verified246,verified247,verified248,verified249,verified250,verified251,verified252,verified253,verified254,verified255,verified256,verified257,verified258,verified259]

end SinSum.FourScreen
