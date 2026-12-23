import SinSum.FourNegativeLists
import SinSum.FourCoverCheck0
import SinSum.FourCoverCheck1
import SinSum.FourCoverCheck2
import SinSum.FourCoverCheck3
import SinSum.FourCoverCheck4
import SinSum.FourCoverCheck5
import SinSum.FourCoverCheck6
import SinSum.FourCoverCheck7
import SinSum.FourCoverCheck8
import SinSum.FourCoverCheck9

namespace SinSum.FourCover
open FourFinite
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

private theorem sameRows3 : rows3 = neg3 := by decide +kernel
private theorem sameRows6 : rows6 = neg6 := by decide +kernel

/-- All 6,208 candidate second relations have an explicit certificate. -/
theorem all_canonical_pairs {h g : Quad} (hh : h ∈ canonicalFirst)
    (hg : g ∈ (if nextOrder h = 6 then neg6 else neg3)) :
    ∃ k, coverOK h g k = true := by
  simp only [canonicalFirst,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered0 g (sameRows3.symm ▸ hg)
  · exact covered1 g (sameRows3.symm ▸ hg)
  · exact covered2 g (sameRows3.symm ▸ hg)
  · exact covered3 g (sameRows3.symm ▸ hg)
  · exact covered4 g (sameRows3.symm ▸ hg)
  · exact covered5 g (sameRows3.symm ▸ hg)
  · exact covered6 g (sameRows3.symm ▸ hg)
  · exact covered7 g (sameRows3.symm ▸ hg)
  · exact covered8 g (sameRows6.symm ▸ hg)
  · exact covered9 g (sameRows3.symm ▸ hg)

end SinSum.FourCover
