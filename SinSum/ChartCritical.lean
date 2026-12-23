module

public import SinSum.ProjectiveChart
public import SinSum.SlicedCircle
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-! A globally one-signed squarefree lift has a proper algebraic projection. -/
open scoped Polynomial BigOperators
open MvPolynomial
noncomputable section
namespace SinSum.Chart
variable {d : ℕ} {K : Type*} [Field K]

private theorem affine_positive_multiple (φ : K →+* ℝ) (P : MvPolynomial (Fin d) K)
    (z : Fin d → ℝ) : ∃ θ : Fin d → UnitAddCircle, ∃ c : ℝ, 0<c ∧
      circleLift φ P θ = c*P.eval₂ φ z := by
  let θ (i : Fin d) := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm
    (Circle.exp (Real.arctan (z i)))
  have hp (i : Fin d) : AddCircle.toCircle (θ i) = Circle.exp (Real.arctan (z i)) := by
    rw [←AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _
  let c := ∏ i, (Real.cos (Real.arctan (z i)))^(P.degreeOf i)
  refine ⟨θ,c,Finset.prod_pos (fun i _ => pow_pos (Real.cos_arctan_pos _) _),?_⟩
  simp only [circleLift,ContinuousMap.coe_mk,hp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rw [homValue_chart _ _ _ _ (fun i => (Real.cos_arctan_pos _).ne')]
  simp only [← Real.tan_eq_sin_div_cos,Real.tan_arctan]
  rfl

theorem affine_single_sign (φ : K →+* ℝ) (P : MvPolynomial (Fin d) K)
    (h : (∀ θ,0 ≤ circleLift φ P θ) ∨ (∀ θ,circleLift φ P θ ≤ 0)) :
    (∀ y,0≤P.eval₂ φ y) ∨ (∀ y,P.eval₂ φ y≤0) := by
  rcases h with h|h
  · left; intro y
    obtain ⟨θ,c,hc,he⟩ := affine_positive_multiple φ P y
    exact nonneg_of_mul_nonneg_right (he ▸ h θ) hc
  · right; intro y
    obtain ⟨θ,c,hc,he⟩ := affine_positive_multiple φ P y
    exact nonpos_of_mul_nonpos_right (he ▸ h θ) hc

private theorem affine_split (φ : K →+* ℝ) (P : MvPolynomial (Fin (d+1)) K)
    (x : ℝ) (z : Fin d → ℝ) :
    P.eval₂ φ (Fin.cons x z) =
      (finSuccEquiv K d P).eval₂ (eval₂Hom φ z) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    simp only [eval₂_mul,eval₂_X,map_mul,Polynomial.eval₂_mul,ih]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

private theorem split_squarefree (P : MvPolynomial (Fin (d+1)) K) (hp : Squarefree P) :
    Squarefree (finSuccEquiv K d P) := by
  let e := finSuccEquiv K d
  intro q hq
  have h := map_dvd e.symm hq
  change e.symm (q*q) ∣ e.symm (e P) at h
  rw [map_mul,e.symm_apply_apply] at h
  simpa using (hp _ h).map e

/-- This eliminant has coefficients in the chosen coefficient field. It vanishes
on the base projection of every affine real zero of the one-signed lift. -/
theorem single_sign_eliminant [CharZero K] (φ : K →+* ℝ)
    (P : MvPolynomial (Fin (d+1)) K) (hp : Squarefree P)
    (h : (∀ θ,0 ≤ circleLift φ P θ) ∨ (∀ θ,circleLift φ P θ ≤ 0)) :
    ∃ R : MvPolynomial (Fin d) K, R≠0 ∧ ∀ x z, P.eval₂ φ (Fin.cons x z)=0 → R.eval₂ φ z=0 := by
  let A := MvPolynomial (Fin d) K
  let D := finSuccEquiv K d P
  have hsq := Elimination.map_squarefree_fraction (K := FractionRing A) (split_squarefree P hp)
  have hcop := PerfectField.separable_iff_squarefree.mpr hsq
  rw [Polynomial.separable_def,Polynomial.derivative_map] at hcop
  obtain ⟨R,U,V,hR,he⟩ := Elimination.clear_bezout D D.derivative hcop
  refine ⟨R,hR,?_⟩
  intro x z hz
  let ψ := MvPolynomial.eval₂Hom φ z
  let q := D.map ψ
  have eqv (t) : P.eval₂ φ (Fin.cons t z) = q.eval t := by
    rw [affine_split,Polynomial.eval₂_eq_eval_map]
  have hx : q.eval x=0 := (eqv _).symm.trans hz
  have hg : q.derivative.eval x=0 := by
    have hsign := affine_single_sign φ P h
    rcases hsign with hpos|hneg
    · have hext : IsLocalMin (fun t => q.eval t) x := Filter.Eventually.of_forall (fun t =>
        (hx.trans_le ((hpos (Fin.cons t z)).trans_eq (eqv t))))
      exact hext.hasDerivAt_eq_zero (q.hasDerivAt _)
    · have hext : IsLocalMax (fun t => q.eval t) x := Filter.Eventually.of_forall (fun t =>
        ((eqv t).symm.trans_le (hneg (Fin.cons t z))).trans_eq hx.symm)
      exact hext.hasDerivAt_eq_zero (q.hasDerivAt _)
  have hd : D.derivative.eval₂ ψ x=0 := by
    rwa [show q = D.map ψ from rfl,Polynomial.derivative_map,Polynomial.eval_map] at hg
  have h0 : D.eval₂ ψ x=0 := by rw [Polynomial.eval₂_eq_eval_map]; exact hx
  have e := congrArg (Polynomial.eval₂RingHom ψ x) he
  simp only [map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,h0,hd,
    mul_zero,add_zero] at e
  exact e.symm

end SinSum.Chart
