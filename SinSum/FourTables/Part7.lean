import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified140 : verifiedPlane plane140 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane140.rad+1)).all (compactRow plane140)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified141 : verifiedPlane plane141 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane141.rad+1)).all (compactRow plane141)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified142 : verifiedPlane plane142 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane142.rad+1)).all (compactRow plane142)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified143 : verifiedPlane plane143 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane143.rad+1)).all (compactRow plane143)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified144 : verifiedPlane plane144 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane144.rad+1)).all (compactRow plane144)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified145 : verifiedPlane plane145 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane145.rad+1)).all (compactRow plane145)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified146 : verifiedPlane plane146 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane146.rad+1)).all (compactRow plane146)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified147 : verifiedPlane plane147 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane147.rad+1)).all (compactRow plane147)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified148 : verifiedPlane plane148 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane148.rad+1)).all (compactRow plane148)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified149 : verifiedPlane plane149 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane149.rad+1)).all (compactRow plane149)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified150 : verifiedPlane plane150 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane150.rad+1)).all (compactRow plane150)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified151 : verifiedPlane plane151 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane151.rad+1)).all (compactRow plane151)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified152 : verifiedPlane plane152 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane152.rad+1)).all (compactRow plane152)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified153 : verifiedPlane plane153 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane153.rad+1)).all (compactRow plane153)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified154 : verifiedPlane plane154 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane154.rad+1)).all (compactRow plane154)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified155 : verifiedPlane plane155 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane155.rad+1)).all (compactRow plane155)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified156 : verifiedPlane plane156 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane156.rad+1)).all (compactRow plane156)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified157 : verifiedPlane plane157 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane157.rad+1)).all (compactRow plane157)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified158 : verifiedPlane plane158 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane158.rad+1)).all (compactRow plane158)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified159 : verifiedPlane plane159 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane159.rad+1)).all (compactRow plane159)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group7Verified : ∀ P ∈ group7, verifiedPlane P := by
  simp [group7,verified140,verified141,verified142,verified143,verified144,verified145,verified146,verified147,verified148,verified149,verified150,verified151,verified152,verified153,verified154,verified155,verified156,verified157,verified158,verified159]

end SinSum.FourScreen
