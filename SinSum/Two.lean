module

public import SinSum.Basic
public import SinSum.Small

@[expose] public section

namespace SinSum

private theorem wave_two (a : Fin 2 → ℝ) (x : ℝ) :
    wave a x = Real.sin (a 0 * x) + Real.sin (a 1 * x) := by
  simp [wave, Fin.sum_univ_two]

private theorem peak_two_of_ratio {a : Fin 2 → ℝ} (ha : Positive a)
    (h : a 1 = 3 * a 0 ∨ a 0 = 3 * a 1) : peak a = 8 / (3 * Real.sqrt 3) := by
  rcases h with h | h
  · have hs := twoFrequencyScaled_isGreatest (a 0) (ha 0)
    unfold peak
    have he : wave a = fun x => Real.sin (a 0*x) + Real.sin ((3 * a 0)*x) := by
      funext x; rw [wave_two, h]
    rw [he]
    exact hs.csSup_eq
  · have hs := twoFrequencyScaled_isGreatest (a 1) (ha 1)
    unfold peak
    have he : wave a = fun x => Real.sin (a 1*x) + Real.sin ((3 * a 1)*x) := by
      funext x; rw [wave_two, h, add_comm]
    rw [he]
    exact hs.csSup_eq

private theorem peak_two_strict {a : Fin 2 → ℝ} (ha : Positive a)
    (h : ¬ (a 1 = 3 * a 0 ∨ a 0 = 3 * a 1)) : 8 / (3 * Real.sqrt 3) < peak a := by
  rcases le_total (a 0) (a 1) with hab | hba
  · obtain ⟨x, hx⟩ := twoFrequencyReal_strict _ _ (ha 0) hab (fun e => h (.inl e))
    exact hx.trans_le (by simpa only [wave_two] using wave_le_peak a x)
  · obtain ⟨x, hx⟩ := twoFrequencyReal_strict _ _ (ha 1) hba (fun e => h (.inr e))
    exact hx.trans_le (by simpa only [wave_two, add_comm] using wave_le_peak a x)

theorem M_two : M 2 = 8 / (3 * Real.sqrt 3) := by
  apply le_antisymm
  · let a : Fin 2 → ℝ := ![1, 3]
    have ha : Positive a := by intro i; fin_cases i <;> norm_num [a]
    have hr : a 1 = 3 * a 0 := by norm_num [a]
    exact (M_le_peak ha).trans (peak_two_of_ratio ha (.inl hr)).le
  · apply le_M_iff.mpr
    intro a ha
    by_cases h : a 1 = 3 * a 0 ∨ a 0 = 3 * a 1
    · exact (peak_two_of_ratio ha h).ge
    · exact (peak_two_strict ha h).le

theorem MI_two : MI 2 = 8 / (3 * Real.sqrt 3) := by
  apply le_antisymm
  · let a : Fin 2 → ℕ := ![1, 3]
    have ha : ∀ i, 0 < a i := by intro i; fin_cases i <;> decide
    have hr : Positive (ofNat a) := by
      intro i; change (0 : ℝ) < (a i : ℝ); exact_mod_cast ha i
    have he : ofNat a 1 = 3 * ofNat a 0 := by norm_num [a, ofNat]
    exact (MI_le_peak ha).trans (peak_two_of_ratio hr (.inl he)).le
  · rw [← M_two]
    exact M_le_MI 2

/-- The full two-frequency equality case for arbitrary positive real inputs. -/
theorem peak_eq_M_two_iff {a : Fin 2 → ℝ} (ha : Positive a) :
    peak a = M 2 ↔ a 1 = 3 * a 0 ∨ a 0 = 3 * a 1 := by
  rw [M_two]
  constructor
  · intro h
    by_contra hn
    exact (peak_two_strict ha hn).ne' h
  · exact peak_two_of_ratio ha

end SinSum
