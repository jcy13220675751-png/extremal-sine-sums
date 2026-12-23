import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified80 : verifiedPlane plane80 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane80.rad+1)).all (compactRow plane80)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified81 : verifiedPlane plane81 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane81.rad+1)).all (compactRow plane81)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified82 : verifiedPlane plane82 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane82.rad+1)).all (compactRow plane82)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified83 : verifiedPlane plane83 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane83.rad+1)).all (compactRow plane83)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified84 : verifiedPlane plane84 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane84.rad+1)).all (compactRow plane84)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified85 : verifiedPlane plane85 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane85.rad+1)).all (compactRow plane85)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified86 : verifiedPlane plane86 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane86.rad+1)).all (compactRow plane86)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified87 : verifiedPlane plane87 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane87.rad+1)).all (compactRow plane87)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified88 : verifiedPlane plane88 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane88.rad+1)).all (compactRow plane88)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified89 : verifiedPlane plane89 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane89.rad+1)).all (compactRow plane89)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified90 : verifiedPlane plane90 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane90.rad+1)).all (compactRow plane90)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified91 : verifiedPlane plane91 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane91.rad+1)).all (compactRow plane91)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified92 : verifiedPlane plane92 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane92.rad+1)).all (compactRow plane92)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified93 : verifiedPlane plane93 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane93.rad+1)).all (compactRow plane93)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified94 : verifiedPlane plane94 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane94.rad+1)).all (compactRow plane94)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified95 : verifiedPlane plane95 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane95.rad+1)).all (compactRow plane95)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified96 : verifiedPlane plane96 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane96.rad+1)).all (compactRow plane96)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified97 : verifiedPlane plane97 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane97.rad+1)).all (compactRow plane97)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified98 : verifiedPlane plane98 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane98.rad+1)).all (compactRow plane98)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified99 : verifiedPlane plane99 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane99.rad+1)).all (compactRow plane99)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group4Verified : ∀ P ∈ group4, verifiedPlane P := by
  simp [group4,verified80,verified81,verified82,verified83,verified84,verified85,verified86,verified87,verified88,verified89,verified90,verified91,verified92,verified93,verified94,verified95,verified96,verified97,verified98,verified99]

end SinSum.FourScreen
