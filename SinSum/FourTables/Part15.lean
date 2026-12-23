module

public import SinSum.FourScreenData
public import SinSum.FourCompact

@[expose] public section

namespace SinSum.FourScreen

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 800000000

theorem verified300 : verifiedPlane plane300 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane300.rad+1)).all (compactRow plane300)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem verified301 : verifiedPlane plane301 := by
  constructor
  · decide +kernel
  · have h : ((List.range (2*plane301.rad+1)).all (compactRow plane301)) = true := by decide +kernel
    exact fun i hi => compactRow_valid (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem group15Verified : ∀ P ∈ group15, verifiedPlane P := by
  simp [group15,verified300,verified301]

end SinSum.FourScreen
