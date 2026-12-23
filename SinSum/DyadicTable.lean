module

public import SinSum.DyadicCode

@[expose] public section

namespace SinSum.Dyadic
open Set
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem verified0 : ((List.range 64).all fun k => tableOK (0+k)) = true := by decide +kernel
theorem verified1 : ((List.range 64).all fun k => tableOK (64+k)) = true := by decide +kernel
theorem verified2 : ((List.range 64).all fun k => tableOK (128+k)) = true := by decide +kernel
theorem verified3 : ((List.range 64).all fun k => tableOK (192+k)) = true := by decide +kernel
theorem verified4 : ((List.range 64).all fun k => tableOK (256+k)) = true := by decide +kernel
theorem verified5 : ((List.range 64).all fun k => tableOK (320+k)) = true := by decide +kernel
theorem verified6 : ((List.range 64).all fun k => tableOK (384+k)) = true := by decide +kernel
theorem verified7 : ((List.range 64).all fun k => tableOK (448+k)) = true := by decide +kernel
theorem verified8 : ((List.range 64).all fun k => tableOK (512+k)) = true := by decide +kernel
theorem verified9 : ((List.range 64).all fun k => tableOK (576+k)) = true := by decide +kernel
theorem verified10 : ((List.range 64).all fun k => tableOK (640+k)) = true := by decide +kernel
theorem verified11 : ((List.range 64).all fun k => tableOK (704+k)) = true := by decide +kernel
theorem verified12 : ((List.range 64).all fun k => tableOK (768+k)) = true := by decide +kernel
theorem verified13 : ((List.range 64).all fun k => tableOK (832+k)) = true := by decide +kernel
theorem verified14 : ((List.range 64).all fun k => tableOK (896+k)) = true := by decide +kernel
theorem verified15 : ((List.range 64).all fun k => tableOK (960+k)) = true := by decide +kernel

end SinSum.Dyadic
