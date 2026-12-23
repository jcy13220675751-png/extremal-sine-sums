import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified280 : verifiedPlane plane280 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane280.rad+1)).all (compactRow plane280)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified281 : verifiedPlane plane281 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane281.rad+1)).all (compactRow plane281)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified282 : verifiedPlane plane282 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane282.rad+1)).all (compactRow plane282)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified283 : verifiedPlane plane283 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane283.rad+1)).all (compactRow plane283)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified284 : verifiedPlane plane284 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane284.rad+1)).all (compactRow plane284)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified285 : verifiedPlane plane285 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane285.rad+1)).all (compactRow plane285)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified286 : verifiedPlane plane286 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane286.rad+1)).all (compactRow plane286)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified287 : verifiedPlane plane287 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane287.rad+1)).all (compactRow plane287)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified288 : verifiedPlane plane288 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane288.rad+1)).all (compactRow plane288)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified289 : verifiedPlane plane289 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane289.rad+1)).all (compactRow plane289)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified290 : verifiedPlane plane290 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane290.rad+1)).all (compactRow plane290)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified291 : verifiedPlane plane291 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane291.rad+1)).all (compactRow plane291)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified292 : verifiedPlane plane292 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane292.rad+1)).all (compactRow plane292)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified293 : verifiedPlane plane293 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane293.rad+1)).all (compactRow plane293)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified294 : verifiedPlane plane294 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane294.rad+1)).all (compactRow plane294)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified295 : verifiedPlane plane295 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane295.rad+1)).all (compactRow plane295)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified296 : verifiedPlane plane296 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane296.rad+1)).all (compactRow plane296)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified297 : verifiedPlane plane297 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane297.rad+1)).all (compactRow plane297)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified298 : verifiedPlane plane298 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane298.rad+1)).all (compactRow plane298)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified299 : verifiedPlane plane299 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane299.rad+1)).all (compactRow plane299)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group14Verified : ∀ P ∈ group14, verifiedPlane P := by
  simp [group14,verified280,verified281,verified282,verified283,verified284,verified285,verified286,verified287,verified288,verified289,verified290,verified291,verified292,verified293,verified294,verified295,verified296,verified297,verified298,verified299]

end SinSum.FourScreen
