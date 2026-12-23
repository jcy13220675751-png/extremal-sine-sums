module

public import SinSum.FourScreenProof
public import SinSum.FourScreenData
public import SinSum.Certificates

@[expose] public section

namespace SinSum
noncomputable section
open Set

def quadruple : Fin 4 → ℝ := ![1,3,7,17]

theorem quadruple_wave (t : ℝ) : wave quadruple t =
    Real.sin t + Real.sin (3*t) + Real.sin (7*t) + Real.sin (17*t) := by
  simp [wave,quadruple,Fin.sum_univ_succ,add_assoc]

theorem quadruple_exact :
    ∃ y ∈ Ioo ((856782401:ℝ)/1000000000) (856782402/1000000000),
      Certificates.criticalFour y = 0 ∧
      (∀ z ∈ Ioo ((856782401:ℝ)/1000000000) (856782402/1000000000),
        Certificates.criticalFour z = 0 → z = y) ∧
      peak quadruple = Certificates.valueFour (Real.sqrt y) := by
  obtain ⟨y,hy,hr,hu,hm⟩ := Certificates.fourFrequencyCandidate_exact
  exact ⟨y,hy,hr,hu,by simpa only [peak,funext quadruple_wave] using hm.csSup_eq⟩

theorem quadruple_lt : peak quadruple < 12/5 := by
  obtain ⟨y,_,_,_,hm⟩ := Certificates.fourFrequencyCandidate_exact
  have e : peak quadruple = Certificates.valueFour (Real.sqrt y) := by
    simpa only [peak,funext quadruple_wave] using hm.csSup_eq
  obtain ⟨t,ht⟩ := hm.1
  rw [e,← ht]
  exact Certificates.fourFrequencyCandidate_lt_twelve_fifths t

def QuadrupleShape (a : Fin 4 → ℝ) := ∃ (e : Equiv.Perm (Fin 4)) (c : ℝ), 0 < c ∧
    a ∘ e = fun i => c*quadruple i

theorem shape_four_reduction
    (checked : ∀ P ∈ FourScreen.planes, FourScreen.verifiedPlane P)
    (cover : ∀ a : Fin 4 → ℝ, Positive a → peak a ≤ 12/5 →
      ∃ P ∈ FourScreen.planes, ∃ (e : Equiv.Perm (Fin 4)) (r s : ℝ),
        a ∘ e = FourCutoff.linearInput P.A P.B r s)
    {a : Fin 4 → ℝ} (ha : Positive a) : peak a ≤ 12/5 ↔ QuadrupleShape a := by
  have et (i : Fin 4) : (FourScreen.target i : ℝ) = quadruple i := by
    fin_cases i <;> norm_num [FourScreen.target,quadruple]
  constructor
  · intro hm
    obtain ⟨P,hP,e,r,s,he⟩ := cover a ha hm
    have hp : Positive (a ∘ e) := fun i => ha (e i)
    have hpeak := (peak_perm a e).le.trans hm
    rw [he] at hp hpeak
    obtain ⟨f,c,hc,hf⟩ := FourScreen.screen_of_verified (checked P hP) hp hpeak
    refine ⟨f.trans e,c,hc,?_⟩
    funext i
    calc a (e (f i)) = (a ∘ e) (f i) := rfl
         _ = _ := by rw [he]; simpa only [Function.comp_apply,et] using congrFun hf i
  · rintro ⟨e,c,hc,he⟩
    rw [← peak_perm a e,he,peak_scale quadruple hc.ne']
    exact quadruple_lt.le

theorem minimum_four_of_sublevel
    (h : ∀ a : Fin 4 → ℝ, Positive a → (peak a ≤ 12/5 ↔ QuadrupleShape a)) :
    M 4 = peak quadruple := by
  have hp : Positive quadruple := by intro i; fin_cases i <;> norm_num [quadruple]
  refine le_antisymm (M_le_peak hp) (le_M_iff.mpr ?_)
  intro a ha
  by_cases hm : peak a ≤ 12/5
  · obtain ⟨e,c,hc,he⟩ := (h a ha).mp hm
    rw [← peak_perm a e,he,peak_scale quadruple hc.ne']
  · exact quadruple_lt.le.trans (le_of_not_ge hm)

end
end SinSum
