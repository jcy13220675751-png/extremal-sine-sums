import SinSum.Three
import SinSum.FourConclusion

namespace SinSum
open Set Certificates
noncomputable section

private theorem refineRoot {F : ℝ → ℝ} (hF : Continuous F) {y L U l u : ℝ}
    (uniq : ∀ z ∈ Ioo L U, F z=0 → z=y)
    (h0 : L < l) (h1 : l ≤ u) (h2 : u < U) (hs : F l * F u < 0) :
    l ≤ y ∧ y ≤ u := by
  have hex : (0:ℝ) ∈ F '' Icc l u := by
    rcases mul_neg_iff.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact intermediate_value_Icc' h1 hF.continuousOn ⟨h₂.le,h₁.le⟩
    · exact intermediate_value_Icc h1 hF.continuousOn ⟨h₁.le,h₂.le⟩
  obtain ⟨z,⟨hl,hu⟩,hz⟩ := hex
  obtain rfl := uniq z ⟨h0.trans_le hl,hu.trans_lt h2⟩ hz
  exact ⟨hl,hu⟩

private theorem rangeValue {A B : ℝ → ℝ} (hA : MonotoneOn A (Ici 0)) (hB : MonotoneOn B (Ici 0))
    {y l u s t x z : ℝ} (hy : l ≤ y ∧ y ≤ u) (hl : 0 ≤ l) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hsl : s^2 ≤ l) (htu : u ≤ t^2) (hpos : 0 ≤ A l-B u)
    (hx : x < s*(A l-B u)) (hz : t*(A u-B l) < z) :
    x < Real.sqrt y * (A y-B y) ∧ Real.sqrt y*(A y-B y) < z := by
  have hy0 := hl.trans hy.1
  have hu0 := hy0.trans hy.2
  have low := sub_le_sub (hA hl hy0 hy.1) (hB hy0 hu0 hy.2)
  have high := sub_le_sub (hA hy0 hu0 hy.2) (hB hl hy0 hy.1)
  have hsqrt : s ≤ Real.sqrt y := (Real.le_sqrt hs hy0).mpr (hsl.trans hy.1)
  have tsqrt : Real.sqrt y ≤ t := (Real.sqrt_le_iff).mpr ⟨ht,hy.2.trans htu⟩
  exact ⟨hx.trans_le (mul_le_mul hsqrt low hpos (Real.sqrt_nonneg y)),
    (mul_le_mul tsqrt high (hpos.trans low) ht).trans_lt hz⟩

theorem triple_peak_decimal :
    (1947116658104:ℝ)/10^12 < peak triple ∧ peak triple < (1947116658105:ℝ)/10^12 := by
  obtain ⟨y,hy,_,hu,hpeak⟩ := triple_exact
  let l : ℝ := 795426205219479909154810/10^25
  let u : ℝ := 795426205219479909154811/10^25
  have hbr : l ≤ y ∧ y ≤ u := refineRoot (F := criticalThree)
    (by unfold criticalThree; fun_prop) hu (by norm_num [l]) (by norm_num [l,u])
    (by norm_num [u]) (by norm_num [criticalThree,l,u])
  have hpos : 0 ≤ y := (show 0 ≤ l by norm_num [l]).trans hbr.1
  rw [hpeak,valueThree,Real.sq_sqrt hpos]
  apply rangeValue (l := l) (u := u) (s := 2820330131774434503594/10^22) (t := 2820330131774434503595/10^22)
    (A := qThreePos) (B := qThreeNeg)
  case hA => intro x hx z hz h; unfold qThreePos; gcongr <;> exact hx
  case hB => intro x hx z hz h; unfold qThreeNeg; gcongr <;> exact hx
  case hy => exact hbr
  all_goals norm_num [l,u,qThreePos,qThreeNeg]

theorem quadruple_peak_decimal :
    (2392265784414:ℝ)/10^12 < peak quadruple ∧ peak quadruple < (2392265784415:ℝ)/10^12 := by
  obtain ⟨y,hy,_,hu,hpeak⟩ := quadruple_exact
  let l : ℝ := 8567824018469618761252097/10^25
  let u : ℝ := 8567824018469618761252098/10^25
  have hbr : l ≤ y ∧ y ≤ u := refineRoot (F := criticalFour)
    (by unfold criticalFour; fun_prop) hu (by norm_num [l]) (by norm_num [l,u])
    (by norm_num [u]) (by norm_num [criticalFour,l,u])
  have hpos : 0 ≤ y := (show 0 ≤ l by norm_num [l]).trans hbr.1
  rw [hpeak,valueFour,Real.sq_sqrt hpos]
  apply rangeValue (l := l) (u := u) (s := 9256254111934059668375/10^22) (t := 9256254111934059668376/10^22)
    (A := qFourPos) (B := qFourNeg)
  case hA => intro x hx z hz h; unfold qFourPos; gcongr <;> exact hx
  case hB => intro x hx z hz h; unfold qFourNeg; gcongr <;> exact hx
  case hy => exact hbr
  all_goals norm_num [l,u,qFourPos,qFourNeg]

end
end SinSum
