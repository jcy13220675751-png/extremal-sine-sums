module

public import SinSum.FourFinite

@[expose] public section

open Lean Elab Command
namespace SinSum.FourFinite
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- Sixth-order baseline for a tuple without any nonzero relation. -/
theorem origin6 : portion (· == 0) (momentRows 3) = 31232 := by decide +kernel

end SinSum.FourFinite
