module

public import SinSum.OpenLevel
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Computable open-level cuts from the constant term of a Laurent power. -/
open scoped BigOperators Topology
open Set Filter MeasureTheory UnitAddTorus
noncomputable section
namespace SinSum.MomentCuts

local instance circleProbabilitySpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Laurent (K : Type*) [Semiring K] (d : ℕ) := AddMonoidAlgebra K (Fin d → ℤ)
variable {K : Type*} [CommRing K] {d : ℕ}

def char (x : UnitAddTorus (Fin d)) : Multiplicative (Fin d → ℤ) →* ℂ where
  toFun u := mFourier u.toAdd x
  map_one' := by change mFourier (0 : Fin d → ℤ) x=1; simp [mFourier_zero]
  map_mul' a b := mFourier_add

def ev (φ : K →+* ℂ) (x : UnitAddTorus (Fin d)) : Laurent K d →+* ℂ :=
  letI := φ.toAlgebra
  (AddMonoidAlgebra.lift K ℂ _ (char x)).toRingHom

theorem ev_eq (φ : K →+* ℂ) (P : Laurent K d) (x : UnitAddTorus (Fin d)) :
    ev φ x P = ∑ m ∈ P.coeff.support, φ (P.coeff m)*mFourier m x := by
  letI := φ.toAlgebra
  change AddMonoidAlgebra.lift K ℂ _ (char x) P = _
  rw [AddMonoidAlgebra.lift_apply']
  rfl

private theorem integrable_c {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasureSpace α] [BorelSpace α] [IsFiniteMeasure (volume : Measure α)] (f : α → ℂ)
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem circle_char_mean {j : ℤ} (hj : j≠0) :
    (∫ t : UnitAddCircle, AddCircle.fourier j t)=0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (AddCircle.fourier_add_half_inv_index hj zero_lt_one)

private theorem torus_char_mean {m : Fin d → ℤ} (hm : m≠0) :
    (∫ x : UnitAddTorus (Fin d), mFourier m x)=0 := by
  change (∫ x : Fin d → UnitAddCircle, ∏ i,AddCircle.fourier (m i) (x i))=0
  rw [integral_fintype_prod_volume_eq_prod]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  exact Finset.prod_eq_zero (Finset.mem_univ i) (circle_char_mean hi)

private theorem along {z m : Fin d → ℤ} (t : UnitAddCircle) :
    mFourier m (integerCircle z t) = AddCircle.fourier (∑ i,m i*z i) t := by
  change (∏ i,AddCircle.fourier (m i) (z i • t)) = _
  generalize (Finset.univ : Finset (Fin d))=s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,AddCircle.fourier_add,ih]
    simp [AddCircle.fourier_apply,mul_smul]

theorem integral_ev (φ : K →+* ℂ) (P : Laurent K d) :
    (∫ x : UnitAddTorus (Fin d), ev φ x P) = φ (P.coeff 0) := by
  simp_rw [ev_eq]
  rw [integral_finsetSum P.coeff.support
    (f := fun m x => φ (P.coeff m) * mFourier m x)
    (fun m _ => integrable_c _ (continuous_const.mul (mFourier m).continuous))]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single 0]
  · simp [mFourier_zero]
  · intro m _ hm; rw [torus_char_mean hm,mul_zero]
  · intro hn; simp [Finsupp.notMem_support_iff.mp hn]

theorem integral_ev_circle (φ : K →+* ℂ) (P : Laurent K d) (z : Fin d → ℤ)
    (h : ∀ m ∈ P.coeff.support, m≠0 → (∑ i,m i*z i)≠0) :
    (∫ t : UnitAddCircle, ev φ (integerCircle z t) P) = φ (P.coeff 0) := by
  simp_rw [ev_eq,along]
  rw [integral_finsetSum P.coeff.support
    (f := fun m (t : UnitAddCircle) => φ (P.coeff m) * AddCircle.fourier (∑ i,m i*z i) t)
    (fun m _ => integrable_c _ (continuous_const.mul (AddCircle.fourier _).continuous))]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single 0]
  · simp [AddCircle.fourier_zero]
  · intro m hm hz; rw [circle_char_mean (h _ hm hz),mul_zero]
  · intro hn; simp [Finsupp.notMem_support_iff.mp hn]

/-- A positive-measure neighborhood of a witness eventually beats the threshold
in the constant coefficient. Thus the algebraic comparison in the search terminates. -/
theorem power_search {R : ℝ} (hR : 0≤R) (f : C(UnitAddTorus (Fin d),ℝ))
    (hf : ∀ x,0≤f x) (above : ∃ x,R<f x) (φ : K →+* ℂ) (P : Laurent K d)
    (rep : ∀ x,ev φ x P=(f x:ℂ)) :
    ∃ k : ℕ, R^k < (φ ((P^k).coeff 0)).re := by
  obtain ⟨x,hx⟩ := above
  let t := (R+f x)/2
  have hRt : R<t := by dsimp [t]; linarith
  have ht : 0<t := hR.trans_lt hRt
  let U := {y | t<f y}
  have ho : IsOpen U := isOpen_lt continuous_const f.continuous
  have hne : U.Nonempty := ⟨x,by dsimp [U,t]; linarith⟩
  have hm : 0 < (volume : Measure (UnitAddTorus (Fin d))).real U := by
    exact ENNReal.toReal_pos (ho.measure_pos volume hne).ne' (measure_ne_top _ _)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR ht.le) ((div_lt_one ht).mpr hRt)
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const hm).exists
  rw [div_pow,div_lt_iff₀ (pow_pos ht _)] at hk
  have hi : Integrable (fun y => f y ^ k) :=
    (f.continuous.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have low : volume.real U * t^k ≤ ∫ y, f y ^ k :=
    (setIntegral_ge_of_const_le ho.measurableSet (measure_ne_top _ _)
      (fun y hy => pow_le_pow_left₀ ht.le (le_of_lt hy) _) hi.integrableOn).trans
      (setIntegral_le_integral hi (Eventually.of_forall (fun y => pow_nonneg (hf y) _)))
  have eq := integral_ev φ (P^k)
  simp only [map_pow,rep,← Complex.ofReal_pow,integral_complex_ofReal] at eq
  refine ⟨k,?_⟩
  have hreal := congrArg Complex.re eq
  rw [← hreal]
  simpa [mul_comm] using hk.trans_le (by simpa [mul_comm] using low)

/-- The explicitly computed support of a successful power contains a
nonzero integer relation for every integer circle missing the open level. -/
theorem power_forces_cut {R : ℝ} (f : C(UnitAddTorus (Fin d),ℝ)) (hf : ∀ x,0≤f x)
    (φ : K →+* ℂ) (P : Laurent K d) (rep : ∀ x,ev φ x P=(f x:ℂ))
    (k : ℕ) (test : R^k < (φ ((P^k).coeff 0)).re) (z : Fin d → ℤ)
    (miss : ∀ t,f (integerCircle z t)≤R) :
    ∃ m∈(P^k).coeff.support, m≠0 ∧ (∑ i,m i*z i)=0 := by
  classical
  by_contra! bad
  have eq := integral_ev_circle φ (P^k) z bad
  simp only [map_pow,rep,← Complex.ofReal_pow,integral_complex_ofReal] at eq
  have he := congrArg Complex.re eq
  rw [← he] at test
  apply test.not_ge
  have hi : Integrable (fun t => (f (integerCircle z t))^k) :=
    ((f.continuous.comp (integerCircle z).continuous).pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi (integrable_const (R^k)) (fun t => pow_le_pow_left₀ (hf _) (miss t) _)
  simpa using h

end SinSum.MomentCuts
