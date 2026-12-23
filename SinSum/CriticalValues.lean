module

public import SinSum.RayStopping

@[expose] public section

/-! The exact critical-value formula for each candidate in the finite box. -/
open scoped BigOperators Polynomial
open Polynomial Set
noncomputable section
namespace SinSum

/-- The second-kind Chebyshev index is integral, so a zero frequency contributes U₋₁ = 0. -/
def squaredWavePolynomial {n : ℕ} (a : Fin n → ℕ) : ℚ[X] :=
  (1-X^2)*(∑ i, Chebyshev.U ℚ ((a i:ℤ)-1))^2

theorem eval_squaredWavePolynomial {n : ℕ} (a : Fin n → ℕ) (x : ℝ) :
    aeval (Real.cos x) (squaredWavePolynomial a) = wave (ofNat a) x ^ 2 := by
  have h (i : Fin n) :
      aeval (Real.cos x) (Chebyshev.U ℚ ((a i:ℤ)-1)) * Real.sin x = Real.sin ((a i:ℝ)*x) := by
    rw [Chebyshev.aeval_U,Chebyshev.U_real_cos]
    simp
  rw [squaredWavePolynomial]
  simp only [map_mul,map_sub,map_one,map_pow,map_sum,aeval_X]
  have hsin : 1-(Real.cos x)^2 = Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [hsin,mul_comm,← mul_pow,Finset.sum_mul]
  simp only [h,wave,ofNat]

theorem stationaryPolynomial_ne_zero {n : ℕ} {a : Fin n → ℕ} (ha : ∃ i, 0 < a i) :
    stationaryPolynomial a ≠ 0 := by
  obtain ⟨i,hi⟩ := ha
  intro he
  have ev := eval_stationaryPolynomial a 0
  simp [he] at ev
  have hsum : (0:ℝ) < ∑ j, (a j:ℝ) := Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
    ⟨i,Finset.mem_univ _,by exact_mod_cast hi⟩
  linarith

def criticalValues {n : ℕ} (a : Fin n → ℕ) : Set ℝ :=
  (fun x : ℝ => aeval x (squaredWavePolynomial a)) ''
    ((stationaryPolynomial a).rootSet ℝ ∩ Icc (-1) 1)

theorem criticalValues_finite {n : ℕ} (a : Fin n → ℕ) : (criticalValues a).Finite :=
  (((stationaryPolynomial a).rootSet_finite ℝ).inter_of_left _).image _

/-- The greatest element is evaluated at a root of the stationary polynomial in
the closed unit interval. Every coefficient used to specify this finite set is rational. -/
theorem peak_sq_isGreatest {n : ℕ} {a : Fin n → ℕ} (ha : ∃ i, 0 < a i) :
    IsGreatest (criticalValues a) (peak (ofNat a)^2) := by
  obtain ⟨θ,_,hθ⟩ := integer_peak_attained a
  have hmax : IsLocalMax (wave (ofNat a)) θ :=
    Filter.Eventually.of_forall (fun t => (wave_le_peak _ _).trans_eq hθ.symm)
  have hd : HasDerivAt (wave (ofNat a)) (∑ i, (a i:ℝ)*Real.cos ((a i:ℝ)*θ)) θ := by
    unfold wave ofNat
    apply HasDerivAt.fun_sum
    intro i _
    simpa [mul_comm] using ((hasDerivAt_id θ).const_mul (a i:ℝ)).sin
  have hroot : Real.cos θ ∈ (stationaryPolynomial a).rootSet ℝ := by
    rw [mem_rootSet_of_ne (stationaryPolynomial_ne_zero ha),eval_stationaryPolynomial]
    exact hmax.hasDerivAt_eq_zero hd
  refine ⟨⟨Real.cos θ,⟨hroot,Real.neg_one_le_cos _,Real.cos_le_one _⟩,?_⟩,?_⟩
  · change aeval (Real.cos θ) (squaredWavePolynomial a) = _
    rw [eval_squaredWavePolynomial,hθ]
  · rintro y ⟨x,⟨_,hlo,hhi⟩,rfl⟩
    have hc := Real.cos_arccos hlo hhi
    change aeval x (squaredWavePolynomial a) ≤ _
    rw [← hc,eval_squaredWavePolynomial]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (peak_nonneg _)).mpr
      (abs_wave_le_peak (ofNat a) (Real.arccos x))

/-- Algebraic output of the univariate candidate evaluation, specified as the
nonnegative square root of a maximum over an explicit finite real root set. -/
def rootFormula {n : ℕ} (a : Fin n → ℕ) : ℝ := Real.sqrt (sSup (criticalValues a))

theorem rootFormula_eq_peak {n : ℕ} {a : Fin n → ℕ} (ha : ∃ i, 0 < a i) :
    rootFormula a = peak (ofNat a) := by
  rw [rootFormula,(peak_sq_isGreatest ha).csSup_eq,Real.sqrt_sq (peak_nonneg _)]

theorem Moments.M_rootFormula_of_rayStop {n r : ℕ} (j : Fin n) (hr : 0 < r)
    (hs : Moments.rayStop r j = true) :
    M n = Finset.univ.inf' Finset.univ_nonempty
      (fun u : Moments.MomentBox n r => rootFormula (boxFreq u)) := by
  rw [Moments.M_of_rayStop j hr hs]
  congr 1
  funext u
  exact (rootFormula_eq_peak (a := boxFreq u) ⟨j,by simp [boxFreq]⟩).symm

end SinSum
