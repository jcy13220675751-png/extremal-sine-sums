module

public import SinSum.FourNegativeLists
public import SinSum.FourCoverCheck0
public import SinSum.FourCoverCheck1
public import SinSum.FourCoverCheck2
public import SinSum.FourCoverCheck3
public import SinSum.FourCoverCheck4
public import SinSum.FourCoverCheck5
public import SinSum.FourCoverCheck6
public import SinSum.FourCoverCheck7
public import SinSum.FourCoverCheck8
public import SinSum.FourCoverCheck9

@[expose] public section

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
