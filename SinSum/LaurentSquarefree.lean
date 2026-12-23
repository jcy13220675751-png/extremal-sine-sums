module

public import SinSum.LaurentSingular
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Squarefree.Basic

public section

namespace SinSum
open MomentCuts LaurentSingular

namespace LaurentUFD

noncomputable section
variable {d : ℕ}

private theorem inc_injective :
    Function.Injective (inc : MvPolynomial (Fin d) ℂ → Laurent ℂ d) := by
  have hi : Function.Injective (exponent (d := d)) := by
    intro a b h
    ext i
    exact Int.natCast_inj.mp (congrFun h i)
  exact AddMonoidAlgebra.mapDomain_injective (R := ℂ) hi

private def denoms (d : ℕ) : Submonoid (MvPolynomial (Fin d) ℂ) :=
  (IsUnit.submonoid (Laurent ℂ d)).comap inc

private theorem mono_mem (e : Fin d →₀ ℕ) :
    MvPolynomial.monomial e 1 ∈ denoms d := by
  change IsUnit (inc (MvPolynomial.monomial e 1))
  rw [inc_monomial]
  apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-exponent e) 1)
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]

/- A clearing character w may have negative entries. Multiplying numerator
and denominator by its negative part leaves a denominator with nonnegative
exponents, hence a monomial of the original polynomial ring. -/
private theorem fraction (D : Laurent ℂ d) :
    ∃ Q : MvPolynomial (Fin d) ℂ, ∃ e : Fin d →₀ ℕ,
      D * inc (MvPolynomial.monomial e 1) = inc Q := by
  obtain ⟨P,w,hP⟩ := clear_denominators D
  let a := Finsupp.equivFunOnFinite.symm (fun i => (w i).toNat)
  let b := Finsupp.equivFunOnFinite.symm (fun i => (-w i).toNat)
  have hab : exponent a = w + exponent b := by
    funext i
    simp [exponent,a,b]
    omega
  refine ⟨P * MvPolynomial.monomial b 1, a, ?_⟩
  rw [map_mul, hP, inc_monomial, inc_monomial, mul_assoc,
    AddMonoidAlgebra.single_mul_single, one_mul, hab]

private def localization (d : ℕ) : (denoms d).LocalizationMap (Laurent ℂ d) where
  toMulHom := inc.toMonoidHom.toMulHom
  isLocalizationMap := by
    refine ⟨fun y => y.property, ?_, ?_⟩
    · intro D
      obtain ⟨Q,e,h⟩ := fraction D
      exact ⟨(Q,⟨_,mono_mem e⟩),h⟩
    · intro P Q h
      exact ⟨1,congrArg (fun z => (1 : denoms d).val * z) (inc_injective h)⟩

end
end LaurentUFD

/-- Clearing integer exponents realizes the Laurent algebra as a
localization of the ordinary complex polynomial ring. -/
theorem laurent_ufd (d : ℕ) :
    UniqueFactorizationMonoid (AddMonoidAlgebra ℂ (Fin d → ℤ)) :=
  (LaurentUFD.localization d).uniqueFactorizationMonoid

/-- Squarefree Laurent polynomials generate radical principal ideals. -/
theorem laurent_radical {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (h : Squarefree D) : IsRadical D := by
  let := laurent_ufd d
  exact h.isRadical

/-- Every nonzero Laurent polynomial has a squarefree part with exactly
the same zeros on the complex torus, witnessed by two divisibilities. -/
theorem laurent_squarefree_part {d : ℕ} (F : AddMonoidAlgebra ℂ (Fin d → ℤ)) (hF : F ≠ 0) :
    ∃ D : AddMonoidAlgebra ℂ (Fin d → ℤ), Squarefree D ∧ D ∣ F ∧
      ∃ k : ℕ, 0 < k ∧ F ∣ D ^ k := by
  let := laurent_ufd d
  obtain ⟨D,k,hD,h₁,h₂⟩ := exists_squarefree_dvd_pow_of_ne_zero hF
  exact ⟨D,hD,h₁,k+1,Nat.succ_pos _,by rw [pow_succ]; exact dvd_mul_of_dvd_left h₂ D⟩

end SinSum
