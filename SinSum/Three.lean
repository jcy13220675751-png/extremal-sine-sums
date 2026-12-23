module

public import SinSum.Certificates
public import SinSum.ThreeMoments
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

noncomputable section
open Set

namespace SinSum

def triple : Fin 3 → ℝ := ![1,3,7]

private theorem triple_wave (x : ℝ) :
    wave triple x = Real.sin x + Real.sin (3*x) + Real.sin (7*x) := by
  simp [wave,triple,Fin.sum_univ_succ,add_assoc]

theorem triple_exact :
    ∃ y ∈ Ioo ((79542620:ℝ)/1000000000) (79542621/1000000000),
      Certificates.criticalThree y = 0 ∧
      (∀ z ∈ Ioo ((79542620:ℝ)/1000000000) (79542621/1000000000),
        Certificates.criticalThree z = 0 → z = y) ∧
      peak triple = Certificates.valueThree (Real.sqrt y) := by
  obtain ⟨y,hy,hr,hu,hm⟩ := Certificates.threeFrequencyCandidate_exact
  exact ⟨y,hy,hr,hu,by simpa only [peak,funext triple_wave] using hm.csSup_eq⟩

theorem triple_lt_two : peak triple < 2 := by
  obtain ⟨y,_,_,_,hm⟩ := Certificates.threeFrequencyCandidate_exact
  have e : peak triple = Certificates.valueThree (Real.sqrt y) := by
    simpa only [peak,funext triple_wave] using hm.csSup_eq
  obtain ⟨t, ht⟩ := hm.1
  rw [e,← ht]
  exact Certificates.threeFrequencyCandidate_lt_two t

theorem three_sublevel_iff {a : Fin 3 → ℝ} (ha : Positive a) :
    peak a ≤ 2 ↔ ∃ (e : Equiv.Perm (Fin 3)) (c : ℝ), 0 < c ∧
       a ∘ e = fun i => c * triple i := by
  classical
  constructor
  · intro h
    let e := Tuple.sort a
    let b := a ∘ e
    have hs : Monotone b := Tuple.monotone_sort a
    have hb : Positive b := fun i => ha (e i)
    have hpeak : peak b ≤ 2 := (peak_perm a e).le.trans h
    obtain ⟨h1,h2⟩ := ThreeMoments.three_sorted_ratios hb
      (hs (by decide : (0:Fin 3) ≤ 1)) (hs (by decide : (1:Fin 3) ≤ 2)) hpeak
    refine ⟨e,b 0,hb 0,?_⟩
    change b = _
    funext i
    fin_cases i <;> simp [triple,h1,h2,mul_comm]
  · rintro ⟨e,c,hc,he⟩
    rw [← peak_perm a e,he,peak_scale triple hc.ne']
    exact triple_lt_two.le

theorem M_three : M 3 = peak triple := by
  have hp : Positive triple := by intro i; fin_cases i <;> norm_num [triple]
  refine le_antisymm (M_le_peak hp) (le_M_iff.mpr ?_)
  intro a ha
  by_cases h : peak a ≤ 2
  · obtain ⟨e,c,hc,he⟩ := (three_sublevel_iff ha).mp h
    rw [← peak_perm a e, he, peak_scale triple hc.ne']
  · exact triple_lt_two.le.trans (le_of_not_ge h)

theorem M_three_exact :
    ∃ y ∈ Ioo ((79542620:ℝ)/1000000000) (79542621/1000000000),
      Certificates.criticalThree y = 0 ∧
      (∀ z ∈ Ioo ((79542620:ℝ)/1000000000) (79542621/1000000000),
        Certificates.criticalThree z = 0 → z = y) ∧
      M 3 = Certificates.valueThree (Real.sqrt y) := by
  rw [M_three]
  exact triple_exact

theorem peak_eq_M_three_iff {a : Fin 3 → ℝ} (ha : Positive a) :
    peak a = M 3 ↔ ∃ (e : Equiv.Perm (Fin 3)) (c : ℝ), 0 < c ∧
       a ∘ e = fun i => c * triple i := by
  rw [M_three]
  constructor
  · exact fun h => (three_sublevel_iff ha).mp (h.le.trans triple_lt_two.le)
  · rintro ⟨e,c,hc,he⟩
    rw [← peak_perm a e,he,peak_scale triple hc.ne']

end SinSum
