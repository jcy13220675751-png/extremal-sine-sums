module

public import SinSum.FourMoments
public import SinSum.FourFirst
public import SinSum.FourLineChecks
public import SinSum.FourCoverCertificates

@[expose] public section

namespace SinSum.FourCover
open FourFinite FourPlane FourCutoff FourScreen
open scoped BigOperators

/-- Every four-frequency tuple below the threshold lies on one of the 302
    screened integer planes, after a coordinate permutation. -/
theorem plane_of_small_peak {a : Fin 4 → ℝ} (ha : Positive a) (hm : peak a ≤ 12/5) :
    ∃ P ∈ planes, ∃ (e : Equiv.Perm (Fin 4)) (r s : ℝ),
      a ∘ e = linearInput P.A P.B r s := by
  obtain ⟨original, hmem, hzero⟩ := FourMoments.first_relation ha hm
  obtain ⟨h, hh, e, d, hd, eq⟩ := canonicalizeFirst hmem
  let b := a ∘ e
  have hpb : Positive b := fun i => ha (e i)
  have hmb : peak b ≤ 12/5 := (peak_perm a e).trans_le hm
  have hfactor : rdot (asVec original ∘ e) b = (d:ℝ)*rdot (asVec h) b := by
    unfold rdot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Function.comp_def,eq i,mul_assoc]
  have hh0 : dotR b h = 0 := by
    rw [← rdot_quad]
    apply (mul_eq_zero.mp (show (d:ℝ)*rdot (asVec h) b = 0 from ?_)).resolve_left
      (by exact_mod_cast hd)
    rw [← hfactor]
    exact (rdot_perm (asVec original) a e).trans ((rdot_quad original a).trans hzero)
  have hne : h ≠ 0 := by
    rintro rfl
    exact (by decide : (0:Quad) ∉ canonicalFirst) hh
  obtain ⟨g,hg,hg0,indep⟩ := FourMoments.second_relation hpb hmb h hne hh0 (positive_line hh)
  have hgs : g ∈ (if nextOrder h = 6 then neg6 else neg3) := by
    by_cases h6 : nextOrder h = 6
    · rwa [if_pos h6,neg6_spec,← h6]
    · have h3 : nextOrder h = 3 := by unfold nextOrder at h6 ⊢; split <;> simp_all
      rwa [if_neg h6,neg3_spec,← h3]
  obtain ⟨k,hk⟩ := all_canonical_pairs hh hgs
  obtain ⟨P,hP,f,r,s,hb⟩ := covered_of_check hpb hh0 hg0 indep hk
  exact ⟨P,hP,f.trans e,r,s,hb⟩

end SinSum.FourCover
