module

public import SinSum.FourWalkEarly

@[expose] public section

/-! Explicit Laurent walk layers and their kernel-checked recurrences. -/

namespace SinSum.FourFinite
open Lean Elab Command
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

def w7 : Rows := quotedWalk% 7
theorem w7_eq : w7 = walk 7 := by
  rw [show (7 : ℕ) = 6+1 from rfl, walk_succ, ← w6_eq]
  decide +kernel

def w8 : Rows := quotedWalk% 8
theorem w8_eq : w8 = walk 8 := by
  rw [show (8 : ℕ) = 7+1 from rfl, walk_succ, ← w7_eq]
  decide +kernel

def w9 : Rows := quotedWalk% 9
theorem w9_eq : w9 = walk 9 := by
  rw [show (9 : ℕ) = 8+1 from rfl, walk_succ, ← w8_eq]
  decide +kernel

end SinSum.FourFinite
