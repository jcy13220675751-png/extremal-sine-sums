module

public import SinSum.FourTables.Part0
public import SinSum.FourTables.Part1
public import SinSum.FourTables.Part2
public import SinSum.FourTables.Part3
public import SinSum.FourTables.Part4
public import SinSum.FourTables.Part5
public import SinSum.FourTables.Part6
public import SinSum.FourTables.Part7
public import SinSum.FourTables.Part8
public import SinSum.FourTables.Part9
public import SinSum.FourTables.Part10
public import SinSum.FourTables.Part11
public import SinSum.FourTables.Part12
public import SinSum.FourTables.Part13
public import SinSum.FourTables.Part14
public import SinSum.FourTables.Part15

@[expose] public section

namespace SinSum.FourScreen

theorem all_verified : ∀ P ∈ planes, verifiedPlane P := by
  simp only [planes,List.forall_mem_append,and_assoc]
  exact ⟨group0Verified,group1Verified,group2Verified,group3Verified,group4Verified,group5Verified,group6Verified,group7Verified,group8Verified,group9Verified,group10Verified,group11Verified,group12Verified,group13Verified,group14Verified,group15Verified⟩

end SinSum.FourScreen
