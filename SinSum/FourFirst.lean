module

public import SinSum.FourNegativeEarly
public import SinSum.FourScreenBase
meta import SinSum.FourNegativeEarly
meta import SinSum.FourScreenBase
meta import Lean

@[expose] public section

/-! Coordinate permutations and common integer factors for the first relation. -/
namespace SinSum.FourFinite
open Lean Elab Command FourScreen
set_option maxRecDepth 400000
set_option maxHeartbeats 128000000
set_option Elab.async false

private abbrev Witness := Quad × Quad × ℕ × ℤ

private def witness (h : Quad) : Witness := Id.run do
  for t in canonicalFirst do
    for k in [:24] do
      for d in ([1,-1,2,-2,3,-3,4,-4,5,-5,6,-6] : List ℤ) do
        if ∀ i, asVec h (permAt k i) = d * asVec t i then
          return (h,t,k,d)
  return (h,0,0,0)

private def witnesses : List Witness := eval% (neg3.map witness)

private def valid (w : Witness) : Bool :=
  decide (w.2.1 ∈ canonicalFirst ∧ w.2.2.2 ≠ 0 ∧
    ∀ i, asVec w.1 (permAt w.2.2.1 i) = w.2.2.2 * asVec w.2.1 i)

private theorem identifiers : witnesses.map Prod.fst = neg3 := by decide +kernel
private theorem all_valid : witnesses.all valid = true := by decide +kernel

/-- Every mixed negative sixth-order atom is a nonzero multiple of a
permutation of one of the ten displayed primitive relations. -/
theorem canonicalizeFirst {h : Quad} (hh : h ∈ negativeRows 3) :
    ∃ h' ∈ canonicalFirst, ∃ e : Equiv.Perm (Fin 4), ∃ d : ℤ, d ≠ 0 ∧
      ∀ i, asVec h (e i) = d * asVec h' i := by
  rw [← neg3_spec, ← identifiers] at hh
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hh
  obtain ⟨hc,hn,hv⟩ := of_decide_eq_true (List.all_eq_true.mp all_valid w hw)
  exact ⟨w.2.1,hc,Equiv.ofBijective _ (permAt_bij w.2.2.1),w.2.2.2,hn,he ▸ hv⟩

end SinSum.FourFinite
