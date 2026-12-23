module

public import SinSum.Structure
public import SinSum.Approximation
public import SinSum.MomentBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SinSum.Moments

def momentNorm {n : ℕ} (a : Fin n → ℕ) (r : ℕ) : ℝ :=
  evenMoment a r ^ (((2*r : ℕ) : ℝ)⁻¹)
def factor (n r : ℕ) : ℝ := ((2*r+1 : ℕ) : ℝ) ^ ((n:ℝ)/((2*r:ℕ):ℝ))
def height (n r : ℕ) : ℕ := n * (2*r)^(n-1)
abbrev MomentBox (n r : ℕ) := Box n (height n r-1)
def L (n r : ℕ) : ℝ := Finset.univ.inf' Finset.univ_nonempty
  (fun a : MomentBox n r => momentNorm (boxFreq a) r)

theorem factor_pos (n r : ℕ) : 0 < factor n r := by unfold factor; positivity

theorem momentNorm_bounds {n r : ℕ} (a : Fin n → ℕ) (hr : 0 < r) :
    momentNorm a r ≤ peak (ofNat a) ∧ peak (ofNat a) ≤ factor n r * momentNorm a r := by
  have hm : 0 ≤ evenMoment a r := integral_nonneg (fun _ => by positivity)
  have hp := peak_nonneg (ofNat a)
  obtain ⟨h1,h2⟩ := evenMoment_bounds a r
  have hrr : 2*r ≠ 0 := by omega
  have he := Real.pow_rpow_inv_natCast hp hrr
  constructor
  · exact (Real.rpow_le_rpow hm h1 (by positivity)).trans he.le
  · have h := Real.rpow_le_rpow (pow_nonneg hp _) h2
        (show (0:ℝ) ≤ (((2*r:ℕ):ℝ)⁻¹) by positivity)
    rw [he, Real.mul_rpow (by positivity) hm, ← Real.rpow_natCast_mul (by positivity)] at h
    simpa only [factor, momentNorm, div_eq_mul_inv] using h

theorem factor_tendsto (n : ℕ) : Tendsto (factor n) atTop (𝓝 1) := by
  have hh : Tendsto (fun r : ℕ => (((2*r+1:ℕ):ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 (fun a =>
      (eventually_ge_atTop a).mono (fun r hr => by omega)))
  have hf := (tendsto_rpow_div_mul_add (n:ℝ) 1 (-1) one_ne_zero.symm).comp hh
  apply hf.congr'
  filter_upwards with r
  simp [factor]

private theorem optimizer_in_box (n : ℕ) (hn : 0 < n) :
    ∀ᶠ r in atTop, ∃ a : MomentBox n r, peak (ofNat (boxFreq a)) = M n := by
  by_cases hn1 : n=1
  · subst n
    apply Filter.Eventually.of_forall
    intro r
    refine ⟨fun _ => 0, ?_⟩
    rw [M_one]
    apply peak_one
    intro i
    simp [ofNat,boxFreq]
  · obtain ⟨b,hb,hopt⟩ := integer_optimizer_exists n
    filter_upwards [eventually_ge_atTop (∑ i, b i), eventually_ge_atTop 1] with r hr hr1
    have hexp : n-1 ≠ 0 := by omega
    have hpow : 2*r ≤ (2*r)^(n-1) := le_self_pow₀ (by omega) hexp
    have hheight : r ≤ height n r := by
      unfold height
      have h0 : (2*r)^(n-1) ≤ n*(2*r)^(n-1) := by
        simpa using Nat.mul_le_mul_right ((2*r)^(n-1)) hn
      omega
    have hi (i : Fin n) : b i ≤ height n r := (Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hr.trans hheight)
    let a : MomentBox n r := fun i => ⟨b i-1, by have := hi i; have := hb i; omega⟩
    have e : boxFreq a = b := by funext i; simp [a,boxFreq,Nat.sub_add_cancel (hb i)]
    exact ⟨a,e ▸ hopt⟩

theorem L_le_eventually {n : ℕ} (hn : 0 < n) : ∀ᶠ r in atTop, L n r ≤ M n := by
  filter_upwards [optimizer_in_box n hn, eventually_gt_atTop 0] with r hop hr
  obtain ⟨a,ha⟩ := hop
  exact (Finset.inf'_le _ (Finset.mem_univ a)).trans ((momentNorm_bounds _ hr).1.trans ha.le)

theorem M_div_factor_le_L (n r : ℕ) (hr : 0 < r) : M n / factor n r ≤ L n r := by
  apply Finset.le_inf'
  intro a _
  have hp : Positive (ofNat (boxFreq a)) := by intro i; dsimp [ofNat,boxFreq]; positivity
  apply (div_le_iff₀ (factor_pos n r)).mpr
  rw [mul_comm]
  exact (M_le_peak hp).trans (momentNorm_bounds _ hr).2

/-- The all-n moment formula at the heights n(2r)^(n-1) of the manuscript. -/
theorem moment_formula {n : ℕ} (hn : 0 < n) : Tendsto (L n) atTop (𝓝 (M n)) := by
  have hlow : Tendsto (fun r => M n / factor n r) atTop (𝓝 (M n)) := by
    simpa using! (tendsto_const_nhds (x := M n)).div (factor_tendsto n) one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · exact (eventually_gt_atTop 0).mono (fun r hr => M_div_factor_le_L n r hr)
  · exact L_le_eventually hn

/-- For all sufficiently large r, every minimizer of the finite moment problem
is an exact optimizer of the original supremum, including ties. -/
theorem eventual_optimal_construction {n : ℕ} (hn : 0 < n) :
    ∀ᶠ r in atTop, ∀ a : MomentBox n r, momentNorm (boxFreq a) r = L n r →
      peak (ofNat (boxFreq a)) = M n := by
  obtain ⟨s,G,hG,h⟩ := finite_rational_sublevels n (M n)
  have ht : Tendsto (fun r => factor n r * L n r) atTop (𝓝 (M n)) := by
    simpa using (factor_tendsto n).mul (moment_formula hn)
  filter_upwards [ht.eventually_lt_const hG, eventually_gt_atTop 0] with r hlt hr
  intro a ha
  have hpeak := (momentNorm_bounds (boxFreq a) hr).2
  rw [ha] at hpeak
  have hp : Positive (ofNat (boxFreq a)) := by intro i; dsimp [ofNat,boxFreq]; positivity
  exact le_antisymm ((h _).2.mpr ((h _).1.mp (hpeak.trans_lt hlt))) (M_le_peak hp)

end SinSum.Moments
