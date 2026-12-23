module

public import SinSum.FourFinite
public meta import SinSum.FourFinite
public meta import Lean

@[expose] public section

/-! Explicit Laurent walk layers and their kernel-checked recurrences. -/

namespace SinSum.FourFinite
open Lean Elab Command
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

/-- Quotation supplies only a proposed list of coefficients. -/
elab "quotedWalk% " n:num : term => pure (toExpr (walk n.getNat))

def w0 : Rows := quotedWalk% 0
theorem w0_eq : w0 = walk 0 := by
  rfl

def w1 : Rows := quotedWalk% 1
theorem w1_eq : w1 = walk 1 := by
  rw [show (1 : ℕ) = 0+1 from rfl, walk_succ, ← w0_eq]
  decide +kernel

def w2 : Rows := quotedWalk% 2
theorem w2_eq : w2 = walk 2 := by
  rw [show (2 : ℕ) = 1+1 from rfl, walk_succ, ← w1_eq]
  decide +kernel

def w3 : Rows := quotedWalk% 3
theorem w3_eq : w3 = walk 3 := by
  rw [show (3 : ℕ) = 2+1 from rfl, walk_succ, ← w2_eq]
  decide +kernel

def w4 : Rows := quotedWalk% 4
theorem w4_eq : w4 = walk 4 := by
  rw [show (4 : ℕ) = 3+1 from rfl, walk_succ, ← w3_eq]
  decide +kernel

def w5 : Rows := quotedWalk% 5
theorem w5_eq : w5 = walk 5 := by
  rw [show (5 : ℕ) = 4+1 from rfl, walk_succ, ← w4_eq]
  decide +kernel

def w6 : Rows := quotedWalk% 6
theorem w6_eq : w6 = walk 6 := by
  rw [show (6 : ℕ) = 5+1 from rfl, walk_succ, ← w5_eq]
  decide +kernel

end SinSum.FourFinite
