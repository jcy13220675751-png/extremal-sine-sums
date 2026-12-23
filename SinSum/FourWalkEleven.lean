module

public import SinSum.FourWalkTen
public import SinSum.FourProposals

@[expose] public section

/-! Verifying one Laurent layer in small merges bounds the kernel's working memory. -/
namespace SinSum.FourFinite
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

def a11_0 : Rows := proposedPart4% 11 1
private theorem a11_0_eq : a11_0 = stepAxis e1 w10 := by
  apply eq_of_beq
  decide +kernel

def a11_1 : Rows := proposedPart4% 11 2
private theorem a11_1_eq : a11_1 = stepAxis e2 w10 := by
  apply eq_of_beq
  decide +kernel

def a11_2 : Rows := proposedPart4% 11 4
private theorem a11_2_eq : a11_2 = stepAxis e3 w10 := by
  apply eq_of_beq
  decide +kernel

def a11_3 : Rows := proposedPart4% 11 8
private theorem a11_3_eq : a11_3 = stepAxis e4 w10 := by
  apply eq_of_beq
  decide +kernel

def b11_0 : Rows := proposedPart4% 11 3
private theorem b11_0_eq : b11_0 = mergeRows a11_0 a11_1 := by
  apply eq_of_beq
  decide +kernel

def b11_1 : Rows := proposedPart4% 11 12
private theorem b11_1_eq : b11_1 = mergeRows a11_2 a11_3 := by
  apply eq_of_beq
  decide +kernel

def w11 : Rows := proposedWalk4% 11
theorem w11_eq : w11 = walk 11 := by
  rw [show (11 : ℕ) = 10+1 from rfl, walk_succ, ← w10_eq, ← a11_0_eq, ← a11_1_eq, ← a11_2_eq, ← a11_3_eq, ← b11_0_eq, ← b11_1_eq]
  apply eq_of_beq
  decide +kernel

end SinSum.FourFinite
