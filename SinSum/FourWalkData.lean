module

public import SinSum.FourWalkEleven
public import SinSum.FourProposals

@[expose] public section

/-! Verifying one Laurent layer in small merges bounds the kernel's working memory. -/
namespace SinSum.FourFinite
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

def a12_0 : Rows := proposedPart4% 12 1
private theorem a12_0_eq : a12_0 = stepAxis e1 w11 := by
  apply eq_of_beq
  decide +kernel

def a12_1 : Rows := proposedPart4% 12 2
private theorem a12_1_eq : a12_1 = stepAxis e2 w11 := by
  apply eq_of_beq
  decide +kernel

def a12_2 : Rows := proposedPart4% 12 4
private theorem a12_2_eq : a12_2 = stepAxis e3 w11 := by
  apply eq_of_beq
  decide +kernel

def a12_3 : Rows := proposedPart4% 12 8
private theorem a12_3_eq : a12_3 = stepAxis e4 w11 := by
  apply eq_of_beq
  decide +kernel

def b12_0 : Rows := proposedPart4% 12 3
private theorem b12_0_eq : b12_0 = mergeRows a12_0 a12_1 := by
  apply eq_of_beq
  decide +kernel

def b12_1 : Rows := proposedPart4% 12 12
private theorem b12_1_eq : b12_1 = mergeRows a12_2 a12_3 := by
  apply eq_of_beq
  decide +kernel

def w12 : Rows := proposedWalk4% 12
theorem w12_eq : w12 = walk 12 := by
  rw [show (12 : ℕ) = 11+1 from rfl, walk_succ, ← w11_eq, ← a12_0_eq, ← a12_1_eq, ← a12_2_eq, ← a12_3_eq, ← b12_0_eq, ← b12_1_eq]
  apply eq_of_beq
  decide +kernel

end SinSum.FourFinite
