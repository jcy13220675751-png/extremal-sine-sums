module

public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section

/-! A finite family of integer relations captures every circle missing an open level. -/

noncomputable section
open scoped BigOperators Topology
open Set Filter MeasureTheory UnitAddTorus

namespace SinSum

local instance circleProbabilitySpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

/-- The circle indexed by its integer direction. -/
def integerCircle (v : d → ℤ) : C(UnitAddCircle, UnitAddTorus d) where
  toFun t i := v i • t
  continuous_toFun := continuous_pi fun i => continuous_zsmul (v i)

private theorem mean_fourier_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ t : UnitAddCircle, AddCircle.fourier k t) = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (AddCircle.fourier_add_half_inv_index hk zero_lt_one)

private theorem integral_mFourier_ne_zero {m : d → ℤ} (hm : m ≠ 0) :
    (∫ x : UnitAddTorus d, mFourier m x) = 0 := by
  classical
  change (∫ x : d → UnitAddCircle, ∏ i, AddCircle.fourier (m i) (x i)) = 0
  rw [integral_fintype_prod_volume_eq_prod]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  exact Finset.prod_eq_zero (Finset.mem_univ i) (mean_fourier_eq_zero hi)

private theorem mFourier_integerCircle (m v : d → ℤ) (t : UnitAddCircle) :
    mFourier m (integerCircle v t) = AddCircle.fourier (∑ i, m i * v i) t := by
  classical
  change (∏ i, AddCircle.fourier (m i) (v i • t)) = _
  have h (s : Finset d) :
      (∏ i ∈ s, AddCircle.fourier (m i) (v i • t)) = AddCircle.fourier (∑ i ∈ s, m i * v i) t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, AddCircle.fourier_add, ih]
      simp only [AddCircle.fourier_apply, mul_smul]
  exact h Finset.univ

private theorem compact_integrable {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasureSpace α] [BorelSpace α] [IsFiniteMeasure (volume : Measure α)]
    [NormedAddCommGroup E] (f : C(α,E)) : Integrable f := by
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem finite_mean_relations {g : C(UnitAddTorus d, ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (mFourier (d := d)))) :
    ∃ s : Finset (d → ℤ), (∀ m ∈ s, m ≠ 0) ∧
      ∀ v : d → ℤ, (∀ m ∈ s, ∑ i, m i * v i ≠ 0) →
        (∫ t : UnitAddCircle, g (integerCircle v t)) = ∫ x : UnitAddTorus d, g x := by
  classical
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    by_cases hm : m = 0
    · subst m
      exact ⟨∅, by simp, fun v _ => by simp [mFourier_zero]⟩
    · refine ⟨{m}, by simpa using hm, fun v h => ?_⟩
      simp only [mFourier_integerCircle, mean_fourier_eq_zero (h m (by simp)),
        integral_mFourier_ne_zero hm]
  | zero => exact ⟨∅, by simp, fun v _ => by simp⟩
  | add g h _ _ ig ih =>
    obtain ⟨s, hs, hgs⟩ := ig
    obtain ⟨r, hr, hhr⟩ := ih
    refine ⟨s ∪ r, ?_, fun v hv => ?_⟩
    · exact fun m hm => (Finset.mem_union.mp hm).elim (hs m) (hr m)
    · simp only [ContinuousMap.add_apply]
      have hg' : Integrable (fun t => g (integerCircle v t)) :=
        compact_integrable (g.comp (integerCircle v))
      have hh' : Integrable (fun t => h (integerCircle v t)) :=
        compact_integrable (h.comp (integerCircle v))
      rw [integral_add hg' hh',
        integral_add (compact_integrable g) (compact_integrable h),
        hgs v (fun m hm => hv m (Finset.mem_union_left _ hm)),
        hhr v (fun m hm => hv m (Finset.mem_union_right _ hm))]
  | smul c g _ ih =>
    obtain ⟨s, hs, hgs⟩ := ih
    refine ⟨s, hs, fun v hv => ?_⟩
    simp only [ContinuousMap.smul_apply, integral_smul, hgs v hv]

/-- For any nonempty open superlevel of a continuous torus function, every integer circle
missing the superlevel satisfies one of finitely many nonzero integer relations. -/
theorem exists_finite_open_level (f : C(UnitAddTorus d, ℝ)) (b : ℝ) (h : ∃ x, b < f x) :
    ∃ s : Finset (d → ℤ), (∀ m ∈ s, m ≠ 0) ∧
      ∀ v : d → ℤ, (∀ t : UnitAddCircle, f (fun i => v i • t) ≤ b) →
        ∃ m ∈ s, ∑ i, m i * v i = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := h
  let g : C(UnitAddTorus d, ℝ) := ⟨fun x => max (f x - b) 0, by fun_prop⟩
  let G : C(UnitAddTorus d, ℂ) := ⟨fun x => (g x : ℂ), by fun_prop⟩
  let A : ℝ := ∫ x : UnitAddTorus d, g x
  have hA : 0 < A := integral_pos_of_integrable_nonneg_nonzero g.continuous
    (compact_integrable g) (fun _ => le_max_right _ _) (lt_max_of_lt_left (sub_pos.mpr hx₀)).ne'
  have hd : G ∈ closure (Submodule.span ℂ (range (mFourier (d := d))) :
      Set C(UnitAddTorus d, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    trivial
  obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.mp hd (A/3) (by linarith)
  have hnorm : ‖G - P‖ < A/3 := by simpa [dist_eq_norm] using hdist
  obtain ⟨s, hs, hmean⟩ := finite_mean_relations hP
  refine ⟨s, hs, fun v hv => ?_⟩
  by_contra! hbad
  have hsmall (x : UnitAddTorus d) : ‖G x - P x‖ ≤ A/3 :=
    ((G-P).norm_coe_le_norm x).trans hnorm.le
  have bound₁ : ‖∫ x : UnitAddTorus d, (G x - P x)‖ ≤ A/3 := by
    simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
      (Eventually.of_forall hsmall)
  have bound₂ : ‖∫ t : UnitAddCircle, P (integerCircle v t)‖ ≤ A/3 := by
    apply le_trans (norm_integral_le_of_norm_le_const (C := A/3) ?_) (by simp)
    apply Eventually.of_forall
    intro t
    have hz : G (integerCircle v t) = 0 := by
      simp [G, g, integerCircle, max_eq_right (sub_nonpos.mpr (hv t))]
    simpa [hz] using hsmall (integerCircle v t)
  rw [hmean v hbad] at bound₂
  rw [integral_sub (compact_integrable G) (compact_integrable P)] at bound₁
  have eqG : (∫ x : UnitAddTorus d, G x) = (A : ℂ) :=
    integral_complex_ofReal
  have final := norm_add_le ((∫ x : UnitAddTorus d, G x) - ∫ x : UnitAddTorus d, P x)
    (∫ x : UnitAddTorus d, P x)
  rw [sub_add_cancel, eqG, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at final
  rw [eqG] at bound₁
  linarith

end SinSum
