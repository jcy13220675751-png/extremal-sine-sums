import SinSum.SharpBox
import SinSum.MomentLimit

/-! The manuscript's exact finite frequency cutoff at every moment order. -/
noncomputable section
open scoped BigOperators

namespace SinSum.Moments

private def stepForm {n : ℕ} (h : Fin n → ℤ) (i : Fin n) (e : ℤ) (j : Fin n) :=
  h j + if j=i then e else 0

private theorem stepForm_dot {n : ℕ} (a : Fin n → ℕ) (h : Fin n → ℤ) (i : Fin n) (e : ℤ) :
    relationDot (stepForm h i e) a = relationDot h a + e * a i := by
  simp [relationDot,stepForm,add_mul,Finset.sum_add_distrib,ite_mul]

private theorem stepForm_size {n : ℕ} (h : Fin n → ℤ) (i : Fin n) (e : ℤ) :
    ∑ j, |stepForm h i e j| ≤ (∑ j, |h j|) + |e| := by
  calc
    _ ≤ ∑ j, (|h j| + |if j=i then e else 0|) := Finset.sum_le_sum (fun j _ => abs_add_le ..)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [apply_ite]

theorem walk_short_congr {n R : ℕ} {a b : Fin n → ℕ}
    (he : ∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ R → (relationDot h a = 0 ↔ relationDot h b = 0))
    (k : ℕ) (h : Fin n → ℤ) (hk : (∑ i, |h i|) + (k:ℤ) ≤ R) :
    signedWalk a k (relationDot h a) = signedWalk b k (relationDot h b) := by
  induction k generalizing h with
  | zero =>
    simp only [signedWalk,he h (by simpa using hk)]
  | succ k ih =>
    simp only [signedWalk]
    apply Finset.sum_congr rfl
    intro i _
    have h1 := ih (stepForm h i (-1)) (by have := stepForm_size h i (-1); norm_num at this; omega)
    have h2 := ih (stepForm h i 1) (by have := stepForm_size h i 1; norm_num at this; omega)
    simp only [stepForm_dot,neg_one_mul,one_mul,← sub_eq_add_neg] at h1 h2
    rw [h1,h2]

/-- Every integer tuple has exactly the same even moment as some tuple in the
finite box of height n (2 r)^(n−1), for each positive r. -/
theorem sharp_box_with_relations {n r : ℕ} (hr : 0 < r) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ u : MomentBox n r, evenMoment (boxFreq u) r = evenMoment a r ∧
      ∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ ((2*r:ℕ):ℤ) →
        (relationDot h (boxFreq u) = 0 ↔ relationDot h a = 0) := by
  obtain ⟨b,hb,hs⟩ := short_form_compression (R := 2*r) (by omega) a ha
  let u : MomentBox n r := fun i => ⟨b i-1, by dsimp [height]; have := hb i; omega⟩
  have hu : boxFreq u = b := by funext i; simp [u,boxFreq,Nat.sub_add_cancel (hb i).1]
  refine ⟨u,?_,fun h hh => ?_⟩
  · rw [hu,evenMoment_eq_signedWalk,evenMoment_eq_signedWalk]
    have hw := walk_short_congr (fun h hh => (hs h hh).1) (2*r) (fun _ => 0) (by simp)
    simpa [relationDot] using congrArg (fun z : ℤ => (-1/4:ℝ)^r * (z:ℝ)) hw.symm
  · rw [hu]
    exact (hs h hh).1.symm

theorem sharp_box_representative {n r : ℕ} (hr : 0 < r) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ u : MomentBox n r, evenMoment (boxFreq u) r = evenMoment a r := by
  obtain ⟨u,hu,-⟩ := sharp_box_with_relations hr a ha
  exact ⟨u,hu⟩

/-- Two-sided, finite arithmetic enclosure at the exact manuscript height, valid for every r. -/
theorem sharp_enclosure (n r : ℕ) (hr : 0 < r) : L n r ≤ M n ∧ M n ≤ factor n r * L n r := by
  constructor
  · obtain ⟨a,ha,hM⟩ := integer_optimizer_exists n
    obtain ⟨u,hu⟩ := sharp_box_representative hr a ha
    have hm : momentNorm (boxFreq u) r = momentNorm a r := by simp only [momentNorm,hu]
    exact (Finset.inf'_le _ (Finset.mem_univ u)).trans (hm.le.trans ((momentNorm_bounds a hr).1.trans hM.le))
  · rw [mul_comm]
    exact (div_le_iff₀ (factor_pos n r)).mp (M_div_factor_le_L n r hr)

theorem sharp_additive_error (n r : ℕ) (hr : 0 < r) :
    M n - L n r ≤ (factor n r - 1) * n := by
  obtain ⟨hl,hu⟩ := sharp_enclosure n r hr
  have hM : M n ≤ n := (M_le_peak (a := fun _ : Fin n => 1) (fun _ => zero_lt_one)).trans (peak_le_count _)
  have hf : 1 ≤ factor n r := by
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ 2*r+1 by omega)
    · positivity
  calc
    M n - L n r ≤ factor n r * L n r - L n r := sub_le_sub_right hu _
    _ = (factor n r - 1) * L n r := by ring
    _ ≤ (factor n r - 1) * n := mul_le_mul_of_nonneg_left (hl.trans hM) (sub_nonneg.mpr hf)

end SinSum.Moments

