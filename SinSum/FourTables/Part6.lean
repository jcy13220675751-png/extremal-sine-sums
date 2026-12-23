import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified120 : verifiedPlane plane120 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane120.rad+1)).all (compactRow plane120)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified121 : verifiedPlane plane121 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane121.rad+1)).all (compactRow plane121)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified122 : verifiedPlane plane122 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane122.rad+1)).all (compactRow plane122)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified123 : verifiedPlane plane123 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane123.rad+1)).all (compactRow plane123)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified124 : verifiedPlane plane124 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane124.rad+1)).all (compactRow plane124)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified125 : verifiedPlane plane125 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane125.rad+1)).all (compactRow plane125)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified126 : verifiedPlane plane126 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane126.rad+1)).all (compactRow plane126)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified127 : verifiedPlane plane127 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane127.rad+1)).all (compactRow plane127)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified128 : verifiedPlane plane128 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane128.rad+1)).all (compactRow plane128)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified129 : verifiedPlane plane129 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane129.rad+1)).all (compactRow plane129)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified130 : verifiedPlane plane130 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane130.rad+1)).all (compactRow plane130)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified131 : verifiedPlane plane131 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane131.rad+1)).all (compactRow plane131)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified132 : verifiedPlane plane132 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane132.rad+1)).all (compactRow plane132)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified133 : verifiedPlane plane133 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane133.rad+1)).all (compactRow plane133)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified134 : verifiedPlane plane134 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane134.rad+1)).all (compactRow plane134)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified135 : verifiedPlane plane135 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane135.rad+1)).all (compactRow plane135)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified136 : verifiedPlane plane136 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane136.rad+1)).all (compactRow plane136)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified137 : verifiedPlane plane137 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane137.rad+1)).all (compactRow plane137)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified138 : verifiedPlane plane138 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane138.rad+1)).all (compactRow plane138)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified139 : verifiedPlane plane139 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane139.rad+1)).all (compactRow plane139)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group6Verified : ∀ P ∈ group6, verifiedPlane P := by
  simp [group6,verified120,verified121,verified122,verified123,verified124,verified125,verified126,verified127,verified128,verified129,verified130,verified131,verified132,verified133,verified134,verified135,verified136,verified137,verified138,verified139]

end SinSum.FourScreen
