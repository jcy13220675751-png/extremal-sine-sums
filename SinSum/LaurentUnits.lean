module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace SinSum

/-- A Laurent unit over the complex numbers is a nonzero scalar times a
monomial. Two distinct uniquely represented sums in the product of the
supports would force two distinct nonzero coefficients of the constant 1. -/
theorem unit_monomial {d : ℕ} (P : AddMonoidAlgebra ℂ (Fin d → ℤ)) (h : IsUnit P) :
    ∃ (b : Fin d → ℤ) (s : ℂ), s ≠ 0 ∧ P = AddMonoidAlgebra.single b s := by
  classical
  obtain ⟨Q, hQ⟩ := h.exists_right_inv
  have hq : Q ≠ 0 := by rintro rfl; simp at hQ
  have hp : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, Ne, AddMonoidAlgebra.coeff_eq_zero]
    exact h.ne_zero
  have ht : Q.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, Ne, AddMonoidAlgebra.coeff_eq_zero]
    exact hq
  have zero {a b : Fin d → ℤ} (ha : a ∈ P.coeff.support) (hb : b ∈ Q.coeff.support)
      (hu : UniqueAdd P.coeff.support Q.coeff.support a b) : a + b = 0 := by
    have hn : (P * Q).coeff (a + b) ≠ 0 := by
      rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    rw [hQ, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hn
    by_contra hne
    exact hn (Finsupp.single_eq_of_ne hne)
  have le : P.coeff.support.card ≤ 1 := by
    by_contra! hlt
    have hprod : 1 < P.coeff.support.card * Q.coeff.support.card :=
      hlt.trans_le (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr ht))
    obtain ⟨p, hp, q, hq, hne, hu, hv⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hprod
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hq
    have eq := (zero hp₁ hp₂ hu).trans (zero hq₁ hq₂ hv).symm
    exact hne (Prod.ext (hv hp₁ hp₂ eq).1 (hv hp₁ hp₂ eq).2)
  obtain ⟨b, hb⟩ := hp
  refine ⟨b, P.coeff b, Finsupp.mem_support_iff.mp hb, ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_single]
  apply Finsupp.ext
  intro x
  by_cases he : x = b
  · simp [he]
  · rw [Finsupp.single_eq_of_ne he]
    exact Finsupp.notMem_support_iff.mp (fun hx => he (Finset.card_le_one.mp le x hx b hb))

end SinSum
