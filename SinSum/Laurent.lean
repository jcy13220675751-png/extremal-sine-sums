module

public import SinSum.Construction
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section
open Filter LaurentPolynomial
open scoped BigOperators Topology

namespace SinSum.Moments

def sineLaurent {n : ℕ} (a : Fin n → ℕ) : LaurentPolynomial ℤ :=
  ∑ i, (T (a i : ℤ) - T (-(a i : ℤ)))

/-- The integer recurrence computes every coefficient of the actual Laurent power. -/
theorem laurent_coefficient {n : ℕ} (a : Fin n → ℕ) (m : ℕ) (k : ℤ) :
    (sineLaurent a ^ m).coeff k = signedWalk a m k := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero]
    change (Finsupp.single 0 (1:ℤ)) k = if k=0 then 1 else 0
    rw [Finsupp.single_apply]

  | succ m ih =>
    rw [pow_succ]
    have h (b : ℤ) : (sineLaurent a^m * T b : LaurentPolynomial ℤ).coeff k =
        (sineLaurent a^m).coeff (k-b) := by
      exact (AddMonoidAlgebra.coeff_mul_single_apply (sineLaurent a^m) (1:ℤ) b k).trans
        (by simp [sub_eq_add_neg])
    have e : sineLaurent a^m * sineLaurent a =
        ∑ i, (sineLaurent a^m * T (a i : ℤ) - sineLaurent a^m * T (-(a i : ℤ))) := by
      conv_lhs => rhs; unfold sineLaurent
      rw [Finset.mul_sum]; simp only [mul_sub]
    let ev : LaurentPolynomial ℤ →+ ℤ :=
      (FunLike.evalAddMonoidHom (ℤ →₀ ℤ) k).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
    change ev (sineLaurent a^m * sineLaurent a) = _
    rw [e,map_sum]
    unfold signedWalk
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub]
    change (sineLaurent a^m*T (a i:ℤ) : LaurentPolynomial ℤ).coeff k -
      (sineLaurent a^m*T (-(a i:ℤ)) : LaurentPolynomial ℤ).coeff k = _
    rw [h,h,sub_neg_eq_add,ih,ih]

def leastConstantTerm (n r : ℕ) : ℤ := Finset.univ.inf' Finset.univ_nonempty
  (fun b : MomentBox n r => (-1:ℤ)^r * (sineLaurent (boxFreq b)^(2*r)).coeff 0)

theorem leastConstantTerm_eq (n r : ℕ) : leastConstantTerm n r = minimumScore n r := by
  unfold leastConstantTerm
  simp_rw [laurent_coefficient]
  change Finset.univ.inf' _ (fun b : MomentBox n r => score (boxFreq b) r) = _
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ (winner n r))
  · exact Finset.le_inf' _ _ (fun a _ => winner_le a)

/-- The normalized constant term formula for the original real-frequency infimum. -/
theorem laurent_formula {n : ℕ} (hn : 0 < n) :
    Tendsto (fun r : ℕ => (1/2:ℝ) * (leastConstantTerm n r : ℝ)^(((2*r:ℕ):ℝ)⁻¹))
      atTop (𝓝 (M n)) := by
  simpa only [leastConstantTerm_eq] using integer_formula hn

end SinSum.Moments
