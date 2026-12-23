import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified220 : verifiedPlane plane220 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane220.rad+1)).all (compactRow plane220)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified221 : verifiedPlane plane221 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane221.rad+1)).all (compactRow plane221)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified222 : verifiedPlane plane222 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane222.rad+1)).all (compactRow plane222)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified223 : verifiedPlane plane223 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane223.rad+1)).all (compactRow plane223)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified224 : verifiedPlane plane224 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane224.rad+1)).all (compactRow plane224)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified225 : verifiedPlane plane225 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane225.rad+1)).all (compactRow plane225)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified226 : verifiedPlane plane226 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane226.rad+1)).all (compactRow plane226)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified227 : verifiedPlane plane227 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane227.rad+1)).all (compactRow plane227)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified228 : verifiedPlane plane228 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane228.rad+1)).all (compactRow plane228)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified229 : verifiedPlane plane229 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane229.rad+1)).all (compactRow plane229)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified230 : verifiedPlane plane230 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane230.rad+1)).all (compactRow plane230)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified231 : verifiedPlane plane231 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane231.rad+1)).all (compactRow plane231)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified232 : verifiedPlane plane232 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane232.rad+1)).all (compactRow plane232)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified233 : verifiedPlane plane233 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane233.rad+1)).all (compactRow plane233)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified234 : verifiedPlane plane234 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane234.rad+1)).all (compactRow plane234)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified235 : verifiedPlane plane235 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane235.rad+1)).all (compactRow plane235)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified236 : verifiedPlane plane236 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane236.rad+1)).all (compactRow plane236)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified237 : verifiedPlane plane237 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane237.rad+1)).all (compactRow plane237)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified238 : verifiedPlane plane238 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane238.rad+1)).all (compactRow plane238)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified239 : verifiedPlane plane239 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane239.rad+1)).all (compactRow plane239)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group11Verified : ∀ P ∈ group11, verifiedPlane P := by
  simp [group11,verified220,verified221,verified222,verified223,verified224,verified225,verified226,verified227,verified228,verified229,verified230,verified231,verified232,verified233,verified234,verified235,verified236,verified237,verified238,verified239]

end SinSum.FourScreen
