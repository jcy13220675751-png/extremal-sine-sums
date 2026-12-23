module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace SinSum.Moments
open Matrix

private theorem minor_norm {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (R : ℕ)
    (hA : ∀ i, ∑ j, |A i j| ≤ R) (u v : Fin (n+1)) (i : Fin n) :
    ∑ j, |(A.submatrix u.succAbove v.succAbove) i j| ≤ R := by
  have h := hA (u.succAbove i)
  rw [Fin.sum_univ_succAbove _ v] at h
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans h

/-- Determinant bound in terms of a uniform l¹ bound on the rows, including all minors. -/
theorem det_abs_le_row_budget {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (R : ℕ)
    (hA : ∀ i, ∑ j, |A i j| ≤ R) : |A.det| ≤ (R:ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, |A 0 j| * (R:ℤ)^n := by
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply ih
        intro i
        have h := hA (Fin.succ i)
        rw [Fin.sum_univ_succAbove _ j] at h
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
      _ = (∑ j, |A 0 j|) * (R:ℤ)^n := (Finset.sum_mul ..).symm
      _ ≤ R * (R:ℤ)^n := mul_le_mul_of_nonneg_right (hA 0) (by positivity)
      _ = (R:ℤ)^(n+1) := (pow_succ' ..).symm

/-- Cramer's numerator with a right hand side of size at most one. -/
theorem cramer_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (R : ℕ)
    (hA : ∀ i, ∑ j, |A i j| ≤ R) (b : Fin n → ℤ) (hb : ∀ i, |b i| ≤ 1) (j : Fin n) :
    |A.cramer b j| ≤ (n:ℤ)*(R:ℤ)^(n-1) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [Matrix.cramer_apply,Matrix.det_succ_column _ j]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (n+1), (R:ℤ)^n := by
        apply Finset.sum_le_sum
        intro i _
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Matrix.updateCol_self]
        have he : (A.updateCol j b).submatrix i.succAbove j.succAbove =
            A.submatrix i.succAbove j.succAbove := by
          ext k l
          simp [Matrix.submatrix_apply]
        rw [he]
        exact (mul_le_mul (hb i) (det_abs_le_row_budget _ R (minor_norm A R hA i j))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp

end SinSum.Moments
