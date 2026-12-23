module

public import SinSum.Laurent
public import SinSum.Stabilization
public import SinSum.HaarEnclosure
public import SinSum.CriticalValues
public import SinSum.RationalApprox
public import SinSum.Canonical

@[expose] public section

open Set Filter
open scoped Topology

namespace SinSum
noncomputable section

/-- The integer infimum in the question is in fact a minimum of genuine
maxima over the closed interval [0,2π]. -/
theorem original_integer_minmax (n : ℕ) :
    IsLeast {y : ℝ | ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧
      IsGreatest ((wave (ofNat b)) '' Icc 0 (2*Real.pi)) y} (M n) := by
  have greatest (b : Fin n → ℕ) : IsGreatest ((wave (ofNat b)) '' Icc 0 (2*Real.pi))
      (peak (ofNat b)) := by
    obtain ⟨x,hx,he⟩ := integer_peak_attained b
    exact ⟨⟨x,hx,he⟩,fun _ ⟨x,_,h⟩ => h ▸ wave_le_peak _ _⟩
  obtain ⟨b,hb,he⟩ := integer_optimizer_exists n
  refine ⟨⟨b,hb,he ▸ greatest b⟩,?_⟩
  rintro y ⟨v,hv,hy⟩
  have hp : Positive (ofNat v) := by intro i; change (0:ℝ)<(v i:ℝ); exact_mod_cast hv i
  exact (M_le_peak hp).trans (hy.2 (greatest v).1)

/-- Exact arbitrary-n value and a characterization of all positive real equality cases,
using only explicitly enumerable integer data at each order. -/
theorem general_solution {n : ℕ} (hn : 0 < n) :
    Tendsto (fun r : ℕ => (1/2:ℝ) * (Moments.leastConstantTerm n r : ℝ)^(((2*r:ℕ):ℝ)⁻¹))
      atTop (𝓝 (M n)) ∧
    (∀ a : Fin n → ℝ, Positive a → (peak a = M n ↔
      ∀ r : ℕ, 0 < r → Moments.accepted (Moments.spaceCandidates n r) a)) ∧
    (∀ᶠ r in atTop, peak (ofNat (boxFreq (Moments.winner n r))) = M n) :=
  ⟨Moments.laurent_formula hn, fun _ ha => Moments.optimizer_iff_all_orders hn ha,
    Moments.winner_eventually_optimal hn⟩

end
end SinSum
