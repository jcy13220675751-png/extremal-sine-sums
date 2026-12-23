module

public import SinSum.MannPresentation
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

/-! Minimal vanishing subsums and the finite systems of equations they determine. -/
noncomputable section
open scoped BigOperators
namespace SinSum.Mann

variable {ι : Type*} [DecidableEq ι]

/-- Every finite vanishing sum splits into irredundant vanishing subsums. -/
theorem blocks_of_zero (t : ι → ℂ) (s : Finset ι) (hz : ∑ i ∈ s, t i = 0) :
    ∃ P : Finpartition s, ∀ b ∈ P.parts,
      (∑ i ∈ b, t i = 0) ∧ Irredundant (fun i : b => t i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let ss := s.powerset.filter (fun u => u.Nonempty ∧ ∑ i ∈ u, t i = 0)
      have hs' : s ∈ ss := by simp [ss,hs,hz]
      obtain ⟨b,hb,hmin⟩ := ss.exists_min_image Finset.card ⟨s,hs'⟩
      obtain ⟨hb₁,hb₂,hb₃⟩ : b ⊆ s ∧ b.Nonempty ∧ ∑ i ∈ b, t i = 0 := by
        simpa [ss] using hb
      have hirr : Irredundant (fun i : b => t i) := by
        intro u hu hne hzero
        let emb : b ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
        have sub : u.map emb ⊆ b := by
          intro i hi
          obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
          exact j.property
        have hu' : u.map emb ∈ ss := by
          simp only [ss,Finset.mem_filter,Finset.mem_powerset]
          exact ⟨sub.trans hb₁,hu.map,by simpa [emb] using hzero⟩
        have hc := hmin (u.map emb) hu'
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
        simp only [Finset.card_map] at hc
        simp only [Finset.card_univ,Fintype.card_coe] at hlt
        omega
      have hd : s \ b ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
        obtain ⟨i,hi⟩ := hb₂
        intro he
        have : i ∈ s \ b := by rw [he]; exact hb₁ hi
        exact (Finset.mem_sdiff.mp this).2 hi
      have hsum := Finset.sum_sdiff (f := t) hb₁
      rw [hb₃,hz,add_zero] at hsum
      obtain ⟨Q,hQ⟩ := ih (s \ b) hd hsum
      let P : Finpartition s := Q.extend hb₂.ne_empty disjoint_sdiff_self_left
        (Finset.sdiff_union_of_subset hb₁)
      refine ⟨P,fun u hu => ?_⟩
      rcases Finset.mem_insert.mp (show u ∈ insert b Q.parts from hu) with rfl | h
      · exact ⟨hb₃,hirr⟩
      · exact hQ _ h
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      exact ⟨Finpartition.empty (Finset ι),by simp⟩

end SinSum.Mann
