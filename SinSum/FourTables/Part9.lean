import SinSum.FourScreenData
import SinSum.FourCompact

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified180 : verifiedPlane plane180 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane180.rad+1)).all (compactRow plane180)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified181 : verifiedPlane plane181 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane181.rad+1)).all (compactRow plane181)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified182 : verifiedPlane plane182 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane182.rad+1)).all (compactRow plane182)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified183 : verifiedPlane plane183 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane183.rad+1)).all (compactRow plane183)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified184 : verifiedPlane plane184 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane184.rad+1)).all (compactRow plane184)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified185 : verifiedPlane plane185 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane185.rad+1)).all (compactRow plane185)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified186 : verifiedPlane plane186 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane186.rad+1)).all (compactRow plane186)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified187 : verifiedPlane plane187 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane187.rad+1)).all (compactRow plane187)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified188 : verifiedPlane plane188 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane188.rad+1)).all (compactRow plane188)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified189 : verifiedPlane plane189 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane189.rad+1)).all (compactRow plane189)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified190 : verifiedPlane plane190 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane190.rad+1)).all (compactRow plane190)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified191 : verifiedPlane plane191 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane191.rad+1)).all (compactRow plane191)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified192 : verifiedPlane plane192 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane192.rad+1)).all (compactRow plane192)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified193 : verifiedPlane plane193 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane193.rad+1)).all (compactRow plane193)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified194 : verifiedPlane plane194 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane194.rad+1)).all (compactRow plane194)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified195 : verifiedPlane plane195 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane195.rad+1)).all (compactRow plane195)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified196 : verifiedPlane plane196 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane196.rad+1)).all (compactRow plane196)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified197 : verifiedPlane plane197 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane197.rad+1)).all (compactRow plane197)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified198 : verifiedPlane plane198 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane198.rad+1)).all (compactRow plane198)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified199 : verifiedPlane plane199 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane199.rad+1)).all (compactRow plane199)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group9Verified : ∀ P ∈ group9, verifiedPlane P := by
  simp [group9,verified180,verified181,verified182,verified183,verified184,verified185,verified186,verified187,verified188,verified189,verified190,verified191,verified192,verified193,verified194,verified195,verified196,verified197,verified198,verified199]

end SinSum.FourScreen
