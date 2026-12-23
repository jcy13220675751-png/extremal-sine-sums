module

public import SinSum.Reduction
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Uniform comparison of the peak and even moments, independent of frequency size. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace SinSum
namespace Moments


def circleWave {n : ℕ} (a : Fin n → ℕ) : C(UnitAddCircle, ℂ) :=
  ∑ i, (Complex.I / 2) • (AddCircle.fourier (-(a i : ℤ)) - AddCircle.fourier (a i : ℤ))

theorem circleWave_coe {n : ℕ} (a : Fin n → ℕ) (x : ℝ) :
    circleWave a (x : UnitAddCircle) = (wave (ofNat a) (2 * Real.pi * x) : ℂ) := by
  simp only [circleWave, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, smul_eq_mul, AddCircle.fourier_coe_apply, wave, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_sin, Complex.sin]
  simp only [ofNat, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Int.cast_neg, Int.cast_natCast, Complex.ofReal_one, div_one]
  ring_nf

def supportBox {n : ℕ} (a : Fin n → ℕ) (r : ℕ) : Finset ℤ :=
  (Finset.Icc (fun _ : Fin n => -(r : ℤ)) (fun _ => (r : ℤ))).image
    (fun h => ∑ i, h i * (a i : ℤ))

private theorem boxCard {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    (supportBox a r).card ≤ (2*r+1)^n := by
  refine Finset.card_image_le.trans ?_
  rw [Pi.card_Icc]
  simp only [Int.card_Icc]
  have h : ((r : ℤ) + 1 + r).toNat = 2*r+1 := by omega
  simp [h]

private theorem inBox_shift {n : ℕ} (a : Fin n → ℕ) (r : ℕ) {k : ℤ}
    (hk : k ∈ supportBox a r) (i : Fin n) (e : ℤ) (he : -1 ≤ e ∧ e ≤ 1) :
    k + e * a i ∈ supportBox a (r+1) := by
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hh
  refine Finset.mem_image.mpr ⟨fun j => h j + if j = i then e else 0, ?_, ?_⟩
  · apply Finset.mem_Icc.mpr
    constructor <;> intro j <;> specialize hl j <;> specialize hu j <;>
      dsimp at * <;> split <;> omega
  · simp [add_mul, Finset.sum_add_distrib, ite_mul]

def fourierSpan (s : Finset ℤ) : Submodule ℂ C(UnitAddCircle, ℂ) :=
  Submodule.span ℂ (Set.range fun k : s => (AddCircle.fourier (k : ℤ) : C(UnitAddCircle, ℂ)))

private theorem basis_mem {s : Finset ℤ} {k : ℤ} (hk : k ∈ s) :
    AddCircle.fourier k ∈ fourierSpan s := Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩

private theorem basis_mul (j k : ℤ) :
    (AddCircle.fourier j : C(UnitAddCircle, ℂ)) * AddCircle.fourier k = AddCircle.fourier (j+k) := by
  ext x
  exact AddCircle.fourier_add.symm

theorem circleWave_pow_mem {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    circleWave a ^ r ∈ fourierSpan (supportBox a r) := by
  induction r with
  | zero =>
    have h : (AddCircle.fourier 0 : C(UnitAddCircle, ℂ)) = 1 := by ext x; exact AddCircle.fourier_zero
    rw [pow_zero, ← h]
    apply basis_mem
    exact Finset.mem_image.mpr ⟨fun _ => 0, by simp, by simp⟩
  | succ r ih =>
    rw [pow_succ]
    generalize he : circleWave a ^ r = g at *
    clear he
    induction ih using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      rw [circleWave, Finset.mul_sum]
      apply Submodule.sum_mem
      intro i _
      rw [mul_smul_comm, mul_sub, basis_mul, basis_mul]
      apply Submodule.smul_mem
      apply Submodule.sub_mem <;> apply basis_mem
      · simpa using inBox_shift a r k.property i (-1) (by norm_num)
      · simpa using inBox_shift a r k.property i 1 (by norm_num)
    | zero => simp
    | add f g _ _ hf hg => simpa [add_mul] using Submodule.add_mem _ hf hg
    | smul c f _ hf => simpa [smul_mul_assoc] using Submodule.smul_mem _ c hf

/-- Finite Fourier Parseval, expressed with normalized Haar measure. -/
private theorem parseval (s : Finset ℤ) (c : s → ℂ) :
    (∫ t : UnitAddCircle, ‖(∑ k : s, c k • (AddCircle.fourier (k : ℤ) : C(UnitAddCircle,ℂ))) t‖ ^ 2
      ∂AddCircle.haarAddCircle) = ∑ k : s, ‖c k‖ ^ 2 := by
  let g := ∑ k : s, c k • (AddCircle.fourier (k : ℤ) : C(UnitAddCircle,ℂ))
  have ho := (AddCircle.orthonormal_fourier (T := 1)).comp (fun k : s => (k : ℤ)) Subtype.val_injective
  have hi := ho.inner_sum c c Finset.univ
  have hmap : (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g) =
      ∑ k : s, c k • (@AddCircle.fourierLp 1 _ 2 _ (k : ℤ)) := by simp [g, AddCircle.fourierLp]
  simp only [Function.comp_apply] at hi
  rw [← hmap, ContinuousMap.inner_toLp] at hi
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at hi
  rw [integral_complex_ofReal, ← Complex.ofReal_sum] at hi
  exact_mod_cast hi

/-- Point evaluation of a sparse Fourier polynomial costs at most the support size in squared norm. -/
theorem point_sq_le_card_energy (s : Finset ℤ) (g : C(UnitAddCircle,ℂ)) (hg : g ∈ fourierSpan s)
    (t : UnitAddCircle) :
    ‖g t‖ ^ 2 ≤ (s.card : ℝ) * ∫ x : UnitAddCircle, ‖g x‖^2 ∂AddCircle.haarAddCircle := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
  rw [parseval]
  have ht : ‖(∑ k : s, c k • (AddCircle.fourier (k : ℤ) : C(UnitAddCircle,ℂ))) t‖ ≤ ∑ k : s, ‖c k‖ := by
    rw [ContinuousMap.sum_apply]
    exact (norm_sum_le _ _).trans_eq (by simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (by simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset s)) (f := fun k => ‖c k‖)))

/-- Normalized even moment of the integer-frequency sine sum. -/
def evenMoment {n : ℕ} (a : Fin n → ℕ) (r : ℕ) : ℝ :=
  ∫ t : UnitAddCircle, ‖circleWave a t‖ ^ (2*r) ∂AddCircle.haarAddCircle

theorem evenMoment_bounds {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    evenMoment a r ≤ peak (ofNat a) ^ (2*r) ∧
    peak (ofNat a) ^ (2*r) ≤ ((2*r+1 : ℕ) : ℝ)^n * evenMoment a r := by
  have hnorm (t : UnitAddCircle) : ‖circleWave a t‖ ≤ peak (ofNat a) := by
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico t
    rw [circleWave_coe, Complex.norm_real, Real.norm_eq_abs]
    exact abs_wave_le_peak _ _
  constructor
  · have hb := integral_mono_of_nonneg (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
        (f := fun t => ‖circleWave a t‖^(2*r)) (g := fun _ => peak (ofNat a)^(2*r))
        (Filter.Eventually.of_forall fun _ => by positivity) (integrable_const _)
        (Filter.Eventually.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (hnorm t) _)
    simpa [evenMoment] using hb
  · obtain ⟨x, _, hx⟩ := integer_peak_attained a
    let t : UnitAddCircle := ((x/(2*Real.pi) : ℝ) : UnitAddCircle)
    have ht : ‖circleWave a t‖ = peak (ofNat a) := by
      simp only [t, circleWave_coe, Complex.norm_real, Real.norm_eq_abs]
      rw [show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp, hx, abs_of_nonneg (peak_nonneg _)]
    have hh := point_sq_le_card_energy _ _ (circleWave_pow_mem a r) t
    have hpow (u : UnitAddCircle) : ‖(circleWave a ^ r) u‖ ^ 2 = ‖circleWave a u‖ ^ (2*r) := by
      rw [ContinuousMap.pow_apply, norm_pow, ← pow_mul, Nat.mul_comm]
    simp_rw [hpow] at hh
    rw [ht] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => by positivity))
    exact_mod_cast boxCard a r

end Moments
end SinSum
