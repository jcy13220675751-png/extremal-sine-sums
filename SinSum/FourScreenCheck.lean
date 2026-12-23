import SinSum.FourTables.Part0
import SinSum.FourTables.Part1
import SinSum.FourTables.Part2
import SinSum.FourTables.Part3
import SinSum.FourTables.Part4
import SinSum.FourTables.Part5
import SinSum.FourTables.Part6
import SinSum.FourTables.Part7
import SinSum.FourTables.Part8
import SinSum.FourTables.Part9
import SinSum.FourTables.Part10
import SinSum.FourTables.Part11
import SinSum.FourTables.Part12
import SinSum.FourTables.Part13
import SinSum.FourTables.Part14
import SinSum.FourTables.Part15

namespace SinSum.FourScreen

theorem all_verified : ∀ P ∈ planes, verifiedPlane P := by
  simp only [planes,List.forall_mem_append,and_assoc]
  exact ⟨group0Verified,group1Verified,group2Verified,group3Verified,group4Verified,group5Verified,group6Verified,group7Verified,group8Verified,group9Verified,group10Verified,group11Verified,group12Verified,group13Verified,group14Verified,group15Verified⟩

end SinSum.FourScreen
