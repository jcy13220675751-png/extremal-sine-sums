module

public import SinSum.LaurentUnits
public import SinSum.PowerSigns
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.IsIntegral

@[expose] public section

open scoped BigOperators ComplexConjugate
open UnitAddTorus
namespace SinSum
open MomentCuts
variable {d : ℕ}

namespace HermitianUnit
noncomputable section

/-- Reverse the exponents and conjugate the coefficients. -/
private def reflect (P : Laurent ℂ d) : Laurent ℂ d :=
  ∑ a ∈ P.coeff.support, AddMonoidAlgebra.single (-a) (conj (P.coeff a))

private theorem eval_reflect (P : Laurent ℂ d) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (reflect P) = conj (ev (RingHom.id ℂ) θ P) := by
  rw [reflect, map_sum, ev_eq _ P]
  simp only [ev_single, RingHom.id_apply, mFourier_neg, map_sum, map_mul]

private theorem coeff_reflect (P : Laurent ℂ d) (k : Fin d → ℤ) :
    (reflect P).coeff k = conj (P.coeff (-k)) := by
  classical
  rw [reflect, AddMonoidAlgebra.coeff_sum]
  change FunLike.evalAddMonoidHom ((Fin d → ℤ) →₀ ℂ) k (∑ a ∈ P.coeff.support,
    (AddMonoidAlgebra.single (-a) (conj (P.coeff a))).coeff) = _
  rw [map_sum]
  simp only [FunLike.evalAddMonoidHom_apply, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_eq_single (-k)]
  · simp
  · intro a _ hne
    exact Finsupp.single_eq_of_ne (fun he => hne (neg_eq_iff_eq_neg.mp he.symm))
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

private theorem reflect_mul (A B : Laurent ℂ d) :
    reflect (A * B) = reflect A * reflect B := by
  apply ev_ext (RingHom.id ℂ)
  intro θ
  simp only [eval_reflect, map_mul]

private theorem reflect_reflect (A : Laurent ℂ d) : reflect (reflect A) = A := by
  apply ev_ext (RingHom.id ℂ)
  intro θ
  rw [eval_reflect, eval_reflect, starRingEnd_self_apply]

private theorem phase {a : ℂ} (alg : IsAlgebraic ℚ a) (norm : a * conj a = 1) :
    ∃ s : ℂ, IsAlgebraic ℚ s ∧ s ≠ 0 ∧ conj s * a = s := by
  by_cases ha : a = -1
  · exact ⟨Complex.I, (Complex.isIntegral_I ℚ).isAlgebraic, Complex.I_ne_zero, by simp [ha]⟩
  · have hn : (1 : ℂ) + a ≠ 0 := by
      intro he
      exact ha (eq_neg_of_add_eq_zero_right he)
    have h1 : IsAlgebraic ℚ (1:ℂ) := mem_algebraicClosure_iff.mp (algebraicClosure ℚ ℂ).one_mem
    refine ⟨1 + a, h1.add alg, hn, ?_⟩
    rw [map_add, map_one, add_mul, one_mul, mul_comm _ a, norm, add_comm]

private theorem double_character (b : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) :
    conj (mFourier b θ) * mFourier b ((2:ℤ) • θ) = mFourier b θ := by
  have he : mFourier b ((2:ℤ) • θ) = mFourier (b+b) θ := by
    simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, two_zsmul, Pi.add_apply,
      add_smul, smul_add]
  rw [he, ← mFourier_neg, ← mFourier_add, neg_add_cancel_left]

private theorem alg_unit_coeff {D : Laurent ℂ d} (hne : D ≠ 0)
    (halg : ∀ k, IsAlgebraic ℚ (D.coeff k)) {b : Fin d → ℤ} {a : ℂ}
    (he : reflect D = D * AddMonoidAlgebra.single b a) : IsAlgebraic ℚ a := by
  have hn : D.coeff.support.Nonempty := by
    rwa [Finsupp.support_nonempty_iff, Ne, AddMonoidAlgebra.coeff_eq_zero]
  obtain ⟨k, hk⟩ := hn
  have hcoeff := congrArg (fun P : Laurent ℂ d => P.coeff (k+b)) he
  change (reflect D).coeff (k+b) = (D * AddMonoidAlgebra.single b a).coeff (k+b) at hcoeff
  rw [coeff_reflect, AddMonoidAlgebra.coeff_mul_single_apply, add_neg_cancel_right] at hcoeff
  have ha : a = conj (D.coeff (-(k+b))) / D.coeff k := by
    rw [eq_div_iff (Finsupp.mem_support_iff.mp hk), mul_comm]
    exact hcoeff.symm
  have hc : IsAlgebraic ℚ (conj (D.coeff (-(k+b)))) :=
    (halg _).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  rw [ha]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem
    (mem_algebraicClosure_iff.mpr hc) (mem_algebraicClosure_iff.mpr (halg k)))

end
end HermitianUnit

open HermitianUnit

/-- A radical generator for a real Laurent polynomial becomes real-valued
after doubling torus coordinates and multiplying by a character and a
nonzero algebraic scalar. -/
theorem hermitian_unit {d : ℕ} (D F : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (hF : F ≠ 0) (hD : D ∣ F) (hpow : ∃ k : ℕ, 0 < k ∧ F ∣ D ^ k)
    (hrad : ∀ R : AddMonoidAlgebra ℂ (Fin d → ℤ), ∀ k : ℕ, 0 < k → F ∣ R ^ k → D ∣ R)
    (hreal : ∀ θ, (ev (RingHom.id ℂ) θ F).im = 0)
    (halg : ∀ k, IsAlgebraic ℚ (D.coeff k)) :
    ∃ (b : Fin d → ℤ) (s : ℂ), IsAlgebraic ℚ s ∧ s ≠ 0 ∧
      ∀ θ, (s * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0 := by
  have hne : D ≠ 0 := by rintro rfl; exact hF (zero_dvd_iff.mp hD)
  obtain ⟨k,hk,Y,hY⟩ := hpow
  have hd : D ∣ reflect D := by
    apply hrad (reflect D) k hk
    refine ⟨reflect Y, ev_ext (RingHom.id ℂ) (fun θ => ?_)⟩
    rw [map_pow, eval_reflect, ← map_pow, ← map_pow, hY, map_mul, map_mul,
      Complex.conj_eq_iff_im.mpr (hreal θ), map_mul, eval_reflect]
  obtain ⟨U,hu⟩ := hd
  have hone : U * reflect U = 1 := by
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, ← hu, mul_one]
    exact (reflect_mul D U).symm.trans ((congrArg reflect hu.symm).trans (reflect_reflect D))
  obtain ⟨b,a,_,ha⟩ := unit_monomial U (IsUnit.of_mul_eq_one _ hone)
  subst U
  have hnorm : a * conj a = 1 := by
    have hz := congrArg (ev (RingHom.id ℂ) (0 : UnitAddTorus (Fin d))) hone
    rw [map_mul,eval_reflect,ev_single] at hz
    simpa [mFourier] using hz
  obtain ⟨s, hs, hs0, hs'⟩ := phase (alg_unit_coeff hne halg hu) hnorm
  refine ⟨b,s,hs,hs0,fun θ => Complex.conj_eq_iff_im.mp ?_⟩
  rw [map_mul, map_mul, ← eval_reflect, hu, map_mul, ev_single, RingHom.id_apply]
  calc
    _ = (conj s * a) * (conj (mFourier b θ) * mFourier b ((2:ℤ) • θ)) *
          ev (RingHom.id ℂ) ((2:ℤ) • θ) D := by ring
    _ = _ := by rw [hs', double_character]

/-- Variant with the equivalent radicality hypothesis on D itself. -/
theorem hermitian_unit_of_isRadical {d : ℕ} (D F : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (hF : F ≠ 0) (hD : D ∣ F) (hpow : ∃ k : ℕ, 0 < k ∧ F ∣ D ^ k)
    (hrad : IsRadical D) (hreal : ∀ θ, (ev (RingHom.id ℂ) θ F).im = 0)
    (halg : ∀ k, IsAlgebraic ℚ (D.coeff k)) :
    ∃ (b : Fin d → ℤ) (s : ℂ), IsAlgebraic ℚ s ∧ s ≠ 0 ∧
      ∀ θ, (s * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0 :=
  hermitian_unit D F hF hD hpow (fun R k _ hh => hrad k R (hD.trans hh)) hreal halg

end SinSum
