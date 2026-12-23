module

public import SinSum.FourProposals

@[expose] public section

/-! Mixed negative Fourier atoms proposed for the two even moments. -/
namespace SinSum.FourFinite
open Lean Elab Command
set_option maxRecDepth 400000

def neg3 : List Quad := proposedNeg4% 3
def neg6 : List Quad := proposedNeg4% 6

end SinSum.FourFinite
