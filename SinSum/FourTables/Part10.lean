import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified200 : verifiedPlane plane200 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane200.rad+1)).all (compactRow plane200)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified201 : verifiedPlane plane201 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane201.rad+1)).all (compactRow plane201)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified202 : verifiedPlane plane202 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane202.rad+1)).all (compactRow plane202)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified203 : verifiedPlane plane203 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane203.rad+1)).all (compactRow plane203)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified204 : verifiedPlane plane204 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane204.rad+1)).all (compactRow plane204)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified205 : verifiedPlane plane205 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane205.rad+1)).all (compactRow plane205)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified206 : verifiedPlane plane206 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane206.rad+1)).all (compactRow plane206)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified207 : verifiedPlane plane207 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane207.rad+1)).all (compactRow plane207)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified208 : verifiedPlane plane208 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane208.rad+1)).all (compactRow plane208)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified209 : verifiedPlane plane209 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane209.rad+1)).all (compactRow plane209)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified210 : verifiedPlane plane210 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane210.rad+1)).all (compactRow plane210)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified211 : verifiedPlane plane211 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane211.rad+1)).all (compactRow plane211)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified212 : verifiedPlane plane212 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane212.rad+1)).all (compactRow plane212)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified213 : verifiedPlane plane213 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane213.rad+1)).all (compactRow plane213)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified214 : verifiedPlane plane214 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane214.rad+1)).all (compactRow plane214)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified215 : verifiedPlane plane215 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane215.rad+1)).all (compactRow plane215)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified216 : verifiedPlane plane216 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane216.rad+1)).all (compactRow plane216)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified217 : verifiedPlane plane217 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane217.rad+1)).all (compactRow plane217)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified218 : verifiedPlane plane218 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane218.rad+1)).all (compactRow plane218)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified219 : verifiedPlane plane219 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane219.rad+1)).all (compactRow plane219)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group10Verified : ∀ P ∈ group10, verifiedPlane P := by
  simp [group10,verified200,verified201,verified202,verified203,verified204,verified205,verified206,verified207,verified208,verified209,verified210,verified211,verified212,verified213,verified214,verified215,verified216,verified217,verified218,verified219]

end SinSum.FourScreen
