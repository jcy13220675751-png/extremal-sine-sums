import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified100 : verifiedPlane plane100 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane100.rad+1)).all (compactRow plane100)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified101 : verifiedPlane plane101 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane101.rad+1)).all (compactRow plane101)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified102 : verifiedPlane plane102 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane102.rad+1)).all (compactRow plane102)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified103 : verifiedPlane plane103 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane103.rad+1)).all (compactRow plane103)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified104 : verifiedPlane plane104 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane104.rad+1)).all (compactRow plane104)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified105 : verifiedPlane plane105 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane105.rad+1)).all (compactRow plane105)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified106 : verifiedPlane plane106 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane106.rad+1)).all (compactRow plane106)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified107 : verifiedPlane plane107 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane107.rad+1)).all (compactRow plane107)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified108 : verifiedPlane plane108 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane108.rad+1)).all (compactRow plane108)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified109 : verifiedPlane plane109 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane109.rad+1)).all (compactRow plane109)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified110 : verifiedPlane plane110 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane110.rad+1)).all (compactRow plane110)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified111 : verifiedPlane plane111 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane111.rad+1)).all (compactRow plane111)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified112 : verifiedPlane plane112 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane112.rad+1)).all (compactRow plane112)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified113 : verifiedPlane plane113 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane113.rad+1)).all (compactRow plane113)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified114 : verifiedPlane plane114 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane114.rad+1)).all (compactRow plane114)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified115 : verifiedPlane plane115 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane115.rad+1)).all (compactRow plane115)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified116 : verifiedPlane plane116 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane116.rad+1)).all (compactRow plane116)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified117 : verifiedPlane plane117 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane117.rad+1)).all (compactRow plane117)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified118 : verifiedPlane plane118 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane118.rad+1)).all (compactRow plane118)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified119 : verifiedPlane plane119 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane119.rad+1)).all (compactRow plane119)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group5Verified : ∀ P ∈ group5, verifiedPlane P := by
  simp [group5,verified100,verified101,verified102,verified103,verified104,verified105,verified106,verified107,verified108,verified109,verified110,verified111,verified112,verified113,verified114,verified115,verified116,verified117,verified118,verified119]

end SinSum.FourScreen
