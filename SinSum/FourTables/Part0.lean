import SinSum.FourScreenData

namespace SinSum.FourScreen

set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified0 : verifiedPlane plane0 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane0.rad+1)).all (rowOK plane0)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified1 : verifiedPlane plane1 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane1.rad+1)).all (rowOK plane1)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified2 : verifiedPlane plane2 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane2.rad+1)).all (rowOK plane2)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified3 : verifiedPlane plane3 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane3.rad+1)).all (rowOK plane3)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified4 : verifiedPlane plane4 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane4.rad+1)).all (rowOK plane4)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified5 : verifiedPlane plane5 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane5.rad+1)).all (rowOK plane5)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified6 : verifiedPlane plane6 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane6.rad+1)).all (rowOK plane6)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified7 : verifiedPlane plane7 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane7.rad+1)).all (rowOK plane7)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified8 : verifiedPlane plane8 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane8.rad+1)).all (rowOK plane8)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified9 : verifiedPlane plane9 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane9.rad+1)).all (rowOK plane9)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified10 : verifiedPlane plane10 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane10.rad+1)).all (rowOK plane10)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified11 : verifiedPlane plane11 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane11.rad+1)).all (rowOK plane11)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified12 : verifiedPlane plane12 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane12.rad+1)).all (rowOK plane12)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified13 : verifiedPlane plane13 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane13.rad+1)).all (rowOK plane13)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified14 : verifiedPlane plane14 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane14.rad+1)).all (rowOK plane14)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified15 : verifiedPlane plane15 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane15.rad+1)).all (rowOK plane15)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified16 : verifiedPlane plane16 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane16.rad+1)).all (rowOK plane16)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified17 : verifiedPlane plane17 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane17.rad+1)).all (rowOK plane17)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified18 : verifiedPlane plane18 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane18.rad+1)).all (rowOK plane18)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem verified19 : verifiedPlane plane19 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane19.rad+1)).all (rowOK plane19)) = true := by decide +kernel
    exact fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem group0Verified : ∀ P ∈ group0, verifiedPlane P := by
  simp [group0,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19]

end SinSum.FourScreen
