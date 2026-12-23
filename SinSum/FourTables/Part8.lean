import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified160 : verifiedPlane plane160 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane160.rad+1)).all (compactRow plane160)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified161 : verifiedPlane plane161 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane161.rad+1)).all (compactRow plane161)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified162 : verifiedPlane plane162 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane162.rad+1)).all (compactRow plane162)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified163 : verifiedPlane plane163 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane163.rad+1)).all (compactRow plane163)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified164 : verifiedPlane plane164 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane164.rad+1)).all (compactRow plane164)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified165 : verifiedPlane plane165 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane165.rad+1)).all (compactRow plane165)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified166 : verifiedPlane plane166 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane166.rad+1)).all (compactRow plane166)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified167 : verifiedPlane plane167 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane167.rad+1)).all (compactRow plane167)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified168 : verifiedPlane plane168 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane168.rad+1)).all (compactRow plane168)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified169 : verifiedPlane plane169 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane169.rad+1)).all (compactRow plane169)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified170 : verifiedPlane plane170 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane170.rad+1)).all (compactRow plane170)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified171 : verifiedPlane plane171 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane171.rad+1)).all (compactRow plane171)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified172 : verifiedPlane plane172 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane172.rad+1)).all (compactRow plane172)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified173 : verifiedPlane plane173 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane173.rad+1)).all (compactRow plane173)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified174 : verifiedPlane plane174 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane174.rad+1)).all (compactRow plane174)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified175 : verifiedPlane plane175 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane175.rad+1)).all (compactRow plane175)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified176 : verifiedPlane plane176 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane176.rad+1)).all (compactRow plane176)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified177 : verifiedPlane plane177 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane177.rad+1)).all (compactRow plane177)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified178 : verifiedPlane plane178 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane178.rad+1)).all (compactRow plane178)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified179 : verifiedPlane plane179 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane179.rad+1)).all (compactRow plane179)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group8Verified : ∀ P ∈ group8, verifiedPlane P := by
  simp [group8,verified160,verified161,verified162,verified163,verified164,verified165,verified166,verified167,verified168,verified169,verified170,verified171,verified172,verified173,verified174,verified175,verified176,verified177,verified178,verified179]

end SinSum.FourScreen
