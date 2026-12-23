module

public import SinSum.FourWalkMiddle
public import SinSum.FourProposals

@[expose] public section

/-! Verifying one Laurent layer in small merges bounds the kernel's working memory. -/
namespace SinSum.FourFinite
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

def w10 : Rows := proposedWalk4% 10
theorem w10_eq : w10 = walk 10 := by
  rw [show (10 : ℕ) = 9+1 from rfl, walk_succ, ← w9_eq]
  apply eq_of_beq
  decide +kernel

end SinSum.FourFinite
