import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified60 : verifiedPlane plane60 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane60.rad+1)).all (compactRow plane60)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified61 : verifiedPlane plane61 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane61.rad+1)).all (compactRow plane61)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified62 : verifiedPlane plane62 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane62.rad+1)).all (compactRow plane62)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified63 : verifiedPlane plane63 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane63.rad+1)).all (compactRow plane63)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified64 : verifiedPlane plane64 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane64.rad+1)).all (compactRow plane64)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified65 : verifiedPlane plane65 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane65.rad+1)).all (compactRow plane65)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified66 : verifiedPlane plane66 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane66.rad+1)).all (compactRow plane66)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified67 : verifiedPlane plane67 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane67.rad+1)).all (compactRow plane67)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified68 : verifiedPlane plane68 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane68.rad+1)).all (compactRow plane68)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified69 : verifiedPlane plane69 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane69.rad+1)).all (compactRow plane69)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified70 : verifiedPlane plane70 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane70.rad+1)).all (compactRow plane70)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified71 : verifiedPlane plane71 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane71.rad+1)).all (compactRow plane71)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified72 : verifiedPlane plane72 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane72.rad+1)).all (compactRow plane72)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified73 : verifiedPlane plane73 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane73.rad+1)).all (compactRow plane73)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified74 : verifiedPlane plane74 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane74.rad+1)).all (compactRow plane74)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified75 : verifiedPlane plane75 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane75.rad+1)).all (compactRow plane75)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified76 : verifiedPlane plane76 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane76.rad+1)).all (compactRow plane76)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified77 : verifiedPlane plane77 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane77.rad+1)).all (compactRow plane77)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified78 : verifiedPlane plane78 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane78.rad+1)).all (compactRow plane78)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified79 : verifiedPlane plane79 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane79.rad+1)).all (compactRow plane79)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group3Verified : ∀ P ∈ group3, verifiedPlane P := by
  simp [group3,verified60,verified61,verified62,verified63,verified64,verified65,verified66,verified67,verified68,verified69,verified70,verified71,verified72,verified73,verified74,verified75,verified76,verified77,verified78,verified79]

end SinSum.FourScreen
