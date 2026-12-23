module

public import SinSum.UnitChart

public section

open scoped BigOperators
open SinSum SinSum.Elimination

noncomputable section

/-- A nonzero real level of the sine Laurent sum admits a squarefree
ordinary polynomial equation on the entire complex algebraic torus. -/
theorem SinSum.cleared_level {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    {c : ℝ} (hc : c ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℂ, Squarefree P ∧
      ∀ z : Fin d → ℂ, (∀ i, z i ≠ 0) →
        (MvPolynomial.eval z P = 0 ↔
          (∑ i, ((∏ j, z j ^ (B i j)) - (∏ j, z j ^ (-B i j)))) =
            2 * Complex.I * (c:ℂ)) := by
  let Q := (clearedSine (fun _ : Fin n => 0) (fun i j => B i j) (2 * Complex.I * (c:ℂ))).eval 1
  have he (z : Fin d → ℂ) (hz : ∀ j, z j ≠ 0) :
      MvPolynomial.eval z Q = 0 ↔
        (∑ i, ((∏ j, z j ^ (B i j)) - (∏ j, z j ^ (-B i j)))) = 2 * Complex.I * (c:ℂ) := by
    have hprod : (∏ j, z j ^ (base (fun i k => B i k) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hz j)
    unfold Q
    rw [← Polynomial.eval₂_at_apply, map_one, clearedSine_eval _ (fun i j => B i j) _ _ z one_ne_zero hz,
      one_pow, one_mul, mul_eq_zero, or_iff_right hprod]
    simp [sineLevel, sub_eq_zero]
  have hQ : Q ≠ 0 := by
    intro h
    have h0 := (he (fun _ => 1) (fun _ => one_ne_zero)).mp (by rw [h,map_zero])
    simp [hc, Complex.I_ne_zero] at h0
  obtain ⟨P,k,hP,hPQ,hQP⟩ := exists_squarefree_dvd_pow_of_ne_zero hQ
  refine ⟨P,hP,fun z hz => Iff.trans ?_ (he z hz)⟩
  constructor
  · intro h
    have hd := map_dvd (MvPolynomial.eval z) hPQ
    rwa [h,zero_dvd_iff] at hd
  · intro h
    have hd := map_dvd (MvPolynomial.eval z) hQP
    rw [h,zero_dvd_iff,map_pow] at hd
    exact by_contra (fun h' => pow_ne_zero k h' hd)

/-- The complex character sum on the unit torus is twice the imaginary
unit times the original real torus wave. -/
theorem SinSum.torus_character_level {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (θ : UnitAddTorus (Fin d)) :
    let z := fun i => SinSum.Elimination.complexPhase (θ i)
    (∑ i, ((∏ j, z j ^ (B i j)) - (∏ j, z j ^ (-B i j)))) =
      2 * Complex.I * (SinSum.torusWave B θ : ℂ) := by
  let p : Fin n → ℕ := fun _ => 0
  let t : Fin (d+1) → UnitAddCircle := Fin.cons 0 θ
  have he : torusWave (adaptedMatrix p B) t = torusWave B θ := by
    change (∑ i, (complexPhase (phaseForRow (adaptedMatrix p B i) t)).im) =
      ∑ i, (complexPhase (phaseForRow (B i) θ)).im
    simp [phaseForRow, adaptedMatrix, Fin.sum_univ_succ, p, t]
  have h := sineLevel_torusWave p B 0 t
  rw [he] at h
  simpa [sineLevel,p,t] using h

end
