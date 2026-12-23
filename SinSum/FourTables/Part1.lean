import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified20 : verifiedPlane plane20 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane20.rad+1)).all (compactRow plane20)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified21 : verifiedPlane plane21 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane21.rad+1)).all (compactRow plane21)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified22 : verifiedPlane plane22 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane22.rad+1)).all (compactRow plane22)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified23 : verifiedPlane plane23 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane23.rad+1)).all (compactRow plane23)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified24 : verifiedPlane plane24 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane24.rad+1)).all (compactRow plane24)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified25 : verifiedPlane plane25 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane25.rad+1)).all (compactRow plane25)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified26 : verifiedPlane plane26 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane26.rad+1)).all (compactRow plane26)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified27 : verifiedPlane plane27 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane27.rad+1)).all (compactRow plane27)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified28 : verifiedPlane plane28 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane28.rad+1)).all (compactRow plane28)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified29 : verifiedPlane plane29 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane29.rad+1)).all (compactRow plane29)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified30 : verifiedPlane plane30 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane30.rad+1)).all (compactRow plane30)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified31 : verifiedPlane plane31 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane31.rad+1)).all (compactRow plane31)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified32 : verifiedPlane plane32 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane32.rad+1)).all (compactRow plane32)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified33 : verifiedPlane plane33 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane33.rad+1)).all (compactRow plane33)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified34 : verifiedPlane plane34 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane34.rad+1)).all (compactRow plane34)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified35 : verifiedPlane plane35 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane35.rad+1)).all (compactRow plane35)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified36 : verifiedPlane plane36 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane36.rad+1)).all (compactRow plane36)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified37 : verifiedPlane plane37 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane37.rad+1)).all (compactRow plane37)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified38 : verifiedPlane plane38 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane38.rad+1)).all (compactRow plane38)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified39 : verifiedPlane plane39 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane39.rad+1)).all (compactRow plane39)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group1Verified : ∀ P ∈ group1, verifiedPlane P := by
  simp [group1,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29,verified30,verified31,verified32,verified33,verified34,verified35,verified36,verified37,verified38,verified39]

end SinSum.FourScreen
