import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified260 : verifiedPlane plane260 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane260.rad+1)).all (compactRow plane260)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified261 : verifiedPlane plane261 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane261.rad+1)).all (compactRow plane261)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified262 : verifiedPlane plane262 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane262.rad+1)).all (compactRow plane262)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified263 : verifiedPlane plane263 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane263.rad+1)).all (compactRow plane263)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified264 : verifiedPlane plane264 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane264.rad+1)).all (compactRow plane264)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified265 : verifiedPlane plane265 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane265.rad+1)).all (compactRow plane265)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified266 : verifiedPlane plane266 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane266.rad+1)).all (compactRow plane266)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified267 : verifiedPlane plane267 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane267.rad+1)).all (compactRow plane267)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified268 : verifiedPlane plane268 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane268.rad+1)).all (compactRow plane268)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified269 : verifiedPlane plane269 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane269.rad+1)).all (compactRow plane269)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified270 : verifiedPlane plane270 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane270.rad+1)).all (compactRow plane270)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified271 : verifiedPlane plane271 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane271.rad+1)).all (compactRow plane271)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified272 : verifiedPlane plane272 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane272.rad+1)).all (compactRow plane272)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified273 : verifiedPlane plane273 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane273.rad+1)).all (compactRow plane273)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified274 : verifiedPlane plane274 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane274.rad+1)).all (compactRow plane274)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified275 : verifiedPlane plane275 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane275.rad+1)).all (compactRow plane275)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified276 : verifiedPlane plane276 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane276.rad+1)).all (compactRow plane276)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified277 : verifiedPlane plane277 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane277.rad+1)).all (compactRow plane277)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified278 : verifiedPlane plane278 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane278.rad+1)).all (compactRow plane278)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified279 : verifiedPlane plane279 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane279.rad+1)).all (compactRow plane279)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group13Verified : ∀ P ∈ group13, verifiedPlane P := by
  simp [group13,verified260,verified261,verified262,verified263,verified264,verified265,verified266,verified267,verified268,verified269,verified270,verified271,verified272,verified273,verified274,verified275,verified276,verified277,verified278,verified279]

end SinSum.FourScreen
