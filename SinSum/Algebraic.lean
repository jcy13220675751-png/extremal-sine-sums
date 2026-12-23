module

public import SinSum.Reduction
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

/-! Algebraicity of the maximum of each individual integer-frequency sine sum. -/

noncomputable section
open scoped BigOperators Polynomial
open Polynomial

namespace SinSum

/-- At phase θ the derivative of the sine sum equals this polynomial at cos θ. -/
def stationaryPolynomial {n : ℕ} (a : Fin n → ℕ) : ℚ[X] :=
  ∑ i, C (a i : ℚ) * Chebyshev.T ℚ (a i)

theorem eval_stationaryPolynomial {n : ℕ} (a : Fin n → ℕ) (θ : ℝ) :
    aeval (Real.cos θ) (stationaryPolynomial a) =
      ∑ i, (a i : ℝ) * Real.cos ((a i : ℝ) * θ) := by
  simp [stationaryPolynomial]

private theorem hasDerivAt_integerWave {n : ℕ} (a : Fin n → ℕ) (θ : ℝ) :
    HasDerivAt (wave (ofNat a))
      (∑ i, (a i : ℝ) * Real.cos ((a i : ℝ) * θ)) θ := by
  unfold wave ofNat
  apply HasDerivAt.fun_sum
  intro i _
  simpa [mul_comm] using
    (((hasDerivAt_id θ).const_mul (a i : ℝ)).sin)

private theorem algebraic_multiple {θ : ℝ}
    (hs : IsAlgebraic ℚ (Real.sin θ)) (hc : IsAlgebraic ℚ (Real.cos θ)) (k : ℕ) :
    IsAlgebraic ℚ (Real.sin ((k : ℝ) * θ)) ∧
      IsAlgebraic ℚ (Real.cos ((k : ℝ) * θ)) := by
  induction k with
  | zero => simpa using
      (show IsAlgebraic ℚ (0 : ℝ) ∧ IsAlgebraic ℚ (1 : ℝ) from
        ⟨isAlgebraic_zero, isAlgebraic_one⟩)
  | succ k ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, Real.sin_add, Real.cos_add]
    exact ⟨(ih.1.mul hc).add (ih.2.mul hs), (ih.2.mul hc).sub (ih.1.mul hs)⟩

/-- A global maximum of the sine sum with natural frequencies is algebraic over the rationals.
Zero frequencies and repeated entries are admitted. -/
theorem integer_peak_isAlgebraic {n : ℕ} (a : Fin n → ℕ) :
    IsAlgebraic ℚ (peak (ofNat a)) := by
  obtain ⟨θ, _, hθ⟩ := integer_peak_attained a
  by_cases h : ∃ i, 0 < a i
  · obtain ⟨i, hi⟩ := h
    have hpoly : stationaryPolynomial a ≠ 0 := by
      intro hzero
      have ev := congrArg (aeval (Real.cos 0) : ℚ[X] → ℝ) hzero
      rw [eval_stationaryPolynomial] at ev
      simp only [mul_zero, Real.cos_zero, mul_one, map_zero] at ev
      have hsum : (0 : ℝ) < ∑ j, (a j : ℝ) := Finset.sum_pos'
        (fun _ _ => Nat.cast_nonneg _) ⟨i, Finset.mem_univ _, by exact_mod_cast hi⟩
      exact hsum.ne' ev
    have hmax : IsLocalMax (wave (ofNat a)) θ :=
      Filter.Eventually.of_forall (fun t => (wave_le_peak (ofNat a) t).trans_eq hθ.symm)
    have hcos : IsAlgebraic ℚ (Real.cos θ) := by
      refine ⟨stationaryPolynomial a, hpoly, ?_⟩
      rw [eval_stationaryPolynomial]
      exact hmax.hasDerivAt_eq_zero (hasDerivAt_integerWave a θ)
    have hsin : IsAlgebraic ℚ (Real.sin θ) := by
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      have eq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [eq]
      exact (isAlgebraic_one (R := ℚ)).sub (hcos.pow 2)
    rw [← hθ]
    apply isAlgebraic_iff_isIntegral.mpr
    exact IsIntegral.sum _ (fun j _ => ((algebraic_multiple hsin hcos (a j)).1).isIntegral)
  · push_neg at h
    have hz : ∀ i, a i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    rw [← hθ]
    simpa [wave, ofNat, hz] using (isAlgebraic_zero (R := ℚ) (A := ℝ))

end SinSum
