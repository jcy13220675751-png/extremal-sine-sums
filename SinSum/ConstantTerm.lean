module

public import Mathlib.MeasureTheory.Group.Integral

public import SinSum.MomentBound

@[expose] public section

/-! An integer recursion computes the constant Laurent coefficient of every even moment. -/
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace SinSum.Moments


/-- Coefficient of z^k in (∑ (z^aᵢ − z^(-aᵢ)))^r, computed by signed convolution. -/
def signedWalk {n : ℕ} (a : Fin n → ℕ) : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | r+1, k => ∑ i, (signedWalk a r (k-a i) - signedWalk a r (k+a i))

def twisted {n : ℕ} (a : Fin n → ℕ) (r : ℕ) (k : ℤ) : C(UnitAddCircle,ℂ) :=
  circleWave a ^ r * AddCircle.fourier k

private theorem twist_step {n : ℕ} (a : Fin n → ℕ) (r : ℕ) (k : ℤ) :
    twisted a (r+1) k =
      ∑ i, (Complex.I/2) • (twisted a r (k-a i) - twisted a r (k+a i)) := by
  ext t
  simp only [twisted, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, pow_succ]
  rw [show circleWave a t = ∑ i, (Complex.I/2) * (AddCircle.fourier (-(a i : ℤ)) t - AddCircle.fourier (a i : ℤ) t)
        from by simp [circleWave]]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_eq_add_neg, AddCircle.fourier_add]
  ring

private theorem continuous_integrable (f : C(UnitAddCircle,ℂ)) :
    Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem twist_mean {n : ℕ} (a : Fin n → ℕ) (r : ℕ) (k : ℤ) :
    (∫ t : UnitAddCircle, twisted a r k t ∂AddCircle.haarAddCircle) =
      (Complex.I/2)^r * (signedWalk a r k : ℂ) := by
  induction r generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simp [twisted, signedWalk]
    · simpa [twisted, signedWalk, hk] using
        integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
          (AddCircle.fourier_add_half_inv_index hk (show (0:ℝ)<1 by norm_num))
  | succ r ih =>
    rw [twist_step]
    simp only [ContinuousMap.sum_apply]
    rw [integral_finsetSum _ (fun i _ => continuous_integrable _)]
    simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      smul_eq_mul]
    simp_rw [integral_const_mul]
    simp_rw [integral_sub (continuous_integrable _) (continuous_integrable _), ih]
    simp only [signedWalk, Int.cast_sum, Int.cast_sub, Finset.mul_sum, pow_succ]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Exact normalized moment. The right-hand side uses only integer arithmetic and a rational scale. -/
theorem evenMoment_eq_signedWalk {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    evenMoment a r = (-1/4 : ℝ)^r * signedWalk a (2*r) 0 := by
  have heval (t : UnitAddCircle) : (‖circleWave a t‖^(2*r) : ℝ) = ((circleWave a t).re)^(2*r) := by
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico t
    simp only [circleWave_coe, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, pow_mul,
      sq_abs]
  have hreal (t : UnitAddCircle) : (((circleWave a t).re : ℝ) : ℂ) = circleWave a t := by
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico t
    simp [circleWave_coe]
  have heq : (evenMoment a r : ℂ) =
      ∫ t : UnitAddCircle, twisted a (2*r) 0 t ∂AddCircle.haarAddCircle := by
    rw [evenMoment, ← integral_complex_ofReal]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    change ((‖circleWave a t‖^(2*r) : ℝ) : ℂ) = _
    rw [heval, Complex.ofReal_pow, hreal]
    simp [twisted]
  rw [twist_mean, pow_mul, div_pow, Complex.I_sq] at heq
  norm_num at heq
  apply Complex.ofReal_injective
  push_cast
  simpa [div_eq_mul_inv] using heq

end SinSum.Moments
