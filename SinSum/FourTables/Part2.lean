import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified40 : verifiedPlane plane40 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane40.rad+1)).all (compactRow plane40)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified41 : verifiedPlane plane41 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane41.rad+1)).all (compactRow plane41)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified42 : verifiedPlane plane42 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane42.rad+1)).all (compactRow plane42)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified43 : verifiedPlane plane43 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane43.rad+1)).all (compactRow plane43)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified44 : verifiedPlane plane44 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane44.rad+1)).all (compactRow plane44)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified45 : verifiedPlane plane45 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane45.rad+1)).all (compactRow plane45)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified46 : verifiedPlane plane46 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane46.rad+1)).all (compactRow plane46)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified47 : verifiedPlane plane47 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane47.rad+1)).all (compactRow plane47)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified48 : verifiedPlane plane48 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane48.rad+1)).all (compactRow plane48)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified49 : verifiedPlane plane49 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane49.rad+1)).all (compactRow plane49)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified50 : verifiedPlane plane50 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane50.rad+1)).all (compactRow plane50)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified51 : verifiedPlane plane51 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane51.rad+1)).all (compactRow plane51)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified52 : verifiedPlane plane52 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane52.rad+1)).all (compactRow plane52)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified53 : verifiedPlane plane53 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane53.rad+1)).all (compactRow plane53)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified54 : verifiedPlane plane54 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane54.rad+1)).all (compactRow plane54)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified55 : verifiedPlane plane55 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane55.rad+1)).all (compactRow plane55)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified56 : verifiedPlane plane56 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane56.rad+1)).all (compactRow plane56)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified57 : verifiedPlane plane57 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane57.rad+1)).all (compactRow plane57)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified58 : verifiedPlane plane58 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane58.rad+1)).all (compactRow plane58)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified59 : verifiedPlane plane59 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane59.rad+1)).all (compactRow plane59)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group2Verified : ∀ P ∈ group2, verifiedPlane P := by
  simp [group2,verified40,verified41,verified42,verified43,verified44,verified45,verified46,verified47,verified48,verified49,verified50,verified51,verified52,verified53,verified54,verified55,verified56,verified57,verified58,verified59]

end SinSum.FourScreen
