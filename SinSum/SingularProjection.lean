module

public import SinSum.FractionReduction
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

public section

open MvPolynomial
noncomputable section

namespace SinSum.Projection

variable {d : ℕ}

/- The distinguished coordinate becomes the univariate variable. All
other coordinates retain their natural order under succAbove. -/
private def isolate (i : Fin (d+1)) :
    MvPolynomial (Fin (d+1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin d) ℂ) :=
  (renameEquiv ℂ (finSuccEquiv' i)).trans (optionEquivLeft ℂ (Fin d))

private theorem isolate_C (i : Fin (d+1)) (a : ℂ) :
    isolate i (C a) = Polynomial.C (C a) := by
  simp [isolate, renameEquiv_apply, optionEquivLeft_C]

private theorem isolate_X (i : Fin (d+1)) :
    isolate i (X i) = Polynomial.X := by
  simp [isolate, renameEquiv_apply, optionEquivLeft_X_none]

private theorem isolate_other (i : Fin (d+1)) (j : Fin d) :
    isolate i (X (i.succAbove j)) = Polynomial.C (X j) := by
  simp [isolate, renameEquiv_apply, optionEquivLeft_X_some]

private theorem isolate_derivative (i : Fin (d+1)) (P : MvPolynomial (Fin (d+1)) ℂ) :
    (isolate i P).derivative = isolate i (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [isolate_C, Polynomial.derivative_C, pderiv_C, map_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P j hP =>
    rw [map_mul, Polynomial.derivative_mul, hP, pderiv_mul, map_add, map_mul, map_mul]
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp [isolate_X, pderiv_X]
    · rw [isolate_other, Polynomial.derivative_C, pderiv_X_of_ne (i.succAbove_ne _), map_zero]

private theorem isolate_eval (i : Fin (d+1)) (y : Fin (d+1) → ℂ)
    (P : MvPolynomial (Fin (d+1)) ℂ) :
    (isolate i P).eval₂ (eval fun j => y (i.succAbove j)) (y i) = eval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [isolate_C, Polynomial.eval₂_C, eval_C, eval_C]
  | add P Q hP hQ => rw [map_add, Polynomial.eval₂_add, hP, hQ, map_add]
  | mul_X P j hP =>
    rw [map_mul, Polynomial.eval₂_mul, hP, map_mul, eval_X]
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · rw [isolate_X, Polynomial.eval₂_X]
    · rw [isolate_other, Polynomial.eval₂_C, eval_X]

private theorem isolate_squarefree (i : Fin (d+1)) {P : MvPolynomial (Fin (d+1)) ℂ}
    (hp : Squarefree P) : Squarefree (isolate i P) := by
  intro q hq
  have h := map_dvd (isolate i).symm hq
  rw [map_mul, AlgEquiv.symm_apply_apply] at h
  simpa using (hp _ h).map (isolate i)

end SinSum.Projection

open SinSum.Projection

/-- For each omitted coordinate, the projection of the simultaneous zero
set of a squarefree complex polynomial and that partial derivative lies
on a proper hypersurface. This applies in particular to the singular locus. -/
theorem SinSum.singular_projection {d : ℕ} (P : MvPolynomial (Fin (d+1)) ℂ)
    (hp : Squarefree P) (i : Fin (d+1)) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧ ∀ y : Fin (d+1) → ℂ,
      MvPolynomial.eval y P = 0 → MvPolynomial.eval y (MvPolynomial.pderiv i P) = 0 →
      MvPolynomial.eval (fun j => y (i.succAbove j)) R = 0 := by
  let A := MvPolynomial (Fin d) ℂ
  let D := isolate i P
  have hsq := SinSum.Elimination.map_squarefree_fraction
    (K := FractionRing A) (isolate_squarefree i hp)
  have hcop := PerfectField.separable_iff_squarefree.mpr hsq
  rw [Polynomial.separable_def, Polynomial.derivative_map] at hcop
  obtain ⟨R,U,V,hR,he⟩ := SinSum.Elimination.clear_bezout D D.derivative hcop
  refine ⟨R,hR,?_⟩
  intro y hP hD
  let ψ := MvPolynomial.eval (fun j => y (i.succAbove j))
  have hz : D.eval₂ ψ (y i) = 0 := (isolate_eval i y P).trans hP
  have hd : D.derivative.eval₂ ψ (y i) = 0 := by
    unfold D
    rw [isolate_derivative]
    exact (isolate_eval i y _).trans hD
  have h := congrArg (Polynomial.eval₂RingHom ψ (y i)) he
  simp only [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    hz, hd, mul_zero, add_zero] at h
  exact h.symm

end
