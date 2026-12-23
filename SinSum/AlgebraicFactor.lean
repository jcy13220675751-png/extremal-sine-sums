module

public import SinSum.LaurentSquarefree
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral

public section

open scoped Polynomial BigOperators
open Polynomial

namespace SinSum
open MomentCuts LaurentSingular

namespace AlgebraicFactor

noncomputable section
variable {d : ℕ}

/- Every complex polynomial divisor is algebraic up to one common
scalar. Normalize the product to locate the roots, then normalize
the divisor and recover its coefficients from those roots. -/
private theorem root_alg {F : ℂ[X]} (hF : F ≠ 0)
    (ha : ∀ i, IsAlgebraic ℚ (F.coeff i)) {x : ℂ} (hx : F.eval x = 0) :
    IsIntegral ℚ x := by
  let Q := F * C F.leadingCoeff⁻¹
  have hQ : Q.Monic := monic_mul_leadingCoeff_inv hF
  have he : Q.eval x = 0 := by rw [show Q = _ from rfl, eval_mul, hx, zero_mul]
  apply IsIntegral.of_aeval_monic_of_isIntegral_coeff hQ
  · intro hdeg
    have hh : Q = 1 := hQ.natDegree_eq_zero.mp hdeg
    simp [hh] at he
  · rw [he]; exact isIntegral_zero
  · intro i
    unfold Q
    rw [coeff_mul_C]
    exact (ha i).isIntegral.mul ((ha F.natDegree).isIntegral.inv)

private theorem normalize_factor {P Q : ℂ[X]} (hF : P * Q ≠ 0)
    (ha : ∀ i, IsAlgebraic ℚ ((P * Q).coeff i)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (P.coeff i * a) := by
  have hp : P ≠ 0 := left_ne_zero_of_mul hF
  have hL := leadingCoeff_ne_zero.mpr hp
  refine ⟨P.leadingCoeff⁻¹, inv_ne_zero hL, fun i => ?_⟩
  rw [← coeff_mul_C]
  apply IsIntegral.isAlgebraic
  apply isIntegral_coeff_of_factors _ _ (IsAlgClosed.splits _)
  · intro x hx
    change eval x _ = 0 at hx
    rw [eval_mul, eval_C] at hx
    apply root_alg hF ha
    rw [eval_mul, (mul_eq_zero.mp hx).resolve_right (inv_ne_zero hL), zero_mul]
  · rw [(monic_mul_leadingCoeff_inv hp).leadingCoeff]
    exact isIntegral_one

open Elimination

private theorem code_cons (B : ℕ) (m : Fin (d+1) → ℕ) :
    code B m = m 0 + B * code B (Fin.tail m) := by
  rw [Elimination.code, Fin.sum_univ_succ, Elimination.code, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem code_injective {B : ℕ} (hB : 0 < B) (m l : Fin d → ℕ)
    (hm : ∀ i, m i < B) (hl : ∀ i, l i < B) (he : code B m = code B l) : m = l := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [code_cons, code_cons] at he
    have h0 := congrArg (· % B) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hm 0), Nat.mod_eq_of_lt (hl 0)] at h0
    rw [h0, add_right_inj, mul_right_inj' hB.ne'] at he
    have ht := ih (Fin.tail m) (Fin.tail l) (fun i => hm i.succ) (fun i => hl i.succ) he
    exact (Fin.cons_self_tail m).symm.trans ((congrArg₂ Fin.cons h0 ht).trans (Fin.cons_self_tail l))

private theorem eval_sub (B : ℕ) (P : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    (substitute B P).eval t = MvPolynomial.eval (fun i => t^(B^i.val)) P := by
  simp only [substitute, eval_finsetSum, eval_monomial, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  simp [Elimination.code, Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm]

private theorem sub_mul (B : ℕ) (P Q : MvPolynomial (Fin d) ℂ) :
    substitute B (P*Q) = substitute B P * substitute B Q := by
  apply Polynomial.funext
  intro t
  rw [eval_mul, eval_sub, eval_sub, eval_sub, map_mul]

private theorem sub_alg (B : ℕ) (F : MvPolynomial (Fin d) ℂ)
    (ha : ∀ e, IsAlgebraic ℚ (F.coeff e)) (i : ℕ) :
    IsAlgebraic ℚ ((substitute B F).coeff i) := by
  rw [substitute, finsetSum_coeff]
  apply IsIntegral.isAlgebraic
  apply IsIntegral.sum
  intro e _
  rw [coeff_monomial, Finsupp.single_apply]
  split_ifs
  · exact (ha e).isIntegral
  · exact isIntegral_zero

/- Choose the substitution once for the union of the supports of
the two factors. Distinct monomials there have distinct base-B codes. -/
private theorem separate (s : Finset (Fin d →₀ ℕ)) :
    ∃ B : ℕ, ∀ P : MvPolynomial (Fin d) ℂ, P.support ⊆ s →
      ∀ e ∈ P.support, (substitute B P).coeff (code B e) = P.coeff e := by
  classical
  let bound (e : Fin d →₀ ℕ) := Finset.univ.sup (fun i => e i)
  let B := s.sup bound + 1
  have hB : 0 < B := Nat.succ_pos _
  have small (e) (he : e ∈ s) (i : Fin d) : e i < B := by
    have h1 : e i ≤ bound e := Finset.le_sup (f := fun j => e j) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (h1.trans (Finset.le_sup (f := bound) he))
  refine ⟨B, fun P hP e he => ?_⟩
  simp only [substitute, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem e he]
  · simp
  · intro l hl hne
    exact ite_eq_right (fun h => hne <| DFunLike.coe_injective <|
      code_injective hB _ _ (small l (hP hl)) (small e (hP he)) h.symm)

private theorem normalize_mv {P Q : MvPolynomial (Fin d) ℂ} (hF : P * Q ≠ 0)
    (ha : ∀ e, IsAlgebraic ℚ ((P*Q).coeff e)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ e, IsAlgebraic ℚ (P.coeff e * a) := by
  classical
  let s := P.support ∪ Q.support
  obtain ⟨B,hB⟩ := separate s
  have nz (R : MvPolynomial (Fin d) ℂ) (hR : R ≠ 0) (hs : R.support ⊆ s) :
      substitute B R ≠ 0 := by
    obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hR
    intro hz
    have h := hB R hs e he
    rw [hz, coeff_zero] at h
    exact MvPolynomial.mem_support_iff.mp he h.symm
  have hp : P.support ⊆ s := Finset.subset_union_left
  have hq : Q.support ⊆ s := Finset.subset_union_right
  have hn := mul_ne_zero (nz P (left_ne_zero_of_mul hF) hp) (nz Q (right_ne_zero_of_mul hF) hq)
  obtain ⟨a,ha',hc⟩ := normalize_factor hn (by rw [← sub_mul]; exact sub_alg B _ ha)
  refine ⟨a,ha',fun e => ?_⟩
  by_cases he : e ∈ P.support
  · rw [← hB P hp e he]
    exact hc _
  · rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    exact isIntegral_zero.isAlgebraic

private theorem coeff_inc (P : MvPolynomial (Fin d) ℂ) (e : Fin d →₀ ℕ) :
    (inc P).coeff (exponent e) = P.coeff e := by
  have hi : Function.Injective (exponent (d := d)) := by
    intro a b h
    ext j
    exact Int.natCast_inj.mp (congrFun h j)
  exact Finsupp.mapDomain_apply_of_injective hi P.coeff e

private theorem lift_alg {P : MvPolynomial (Fin d) ℂ} {a : ℂ}
    (h : ∀ e, IsAlgebraic ℚ (P.coeff e * a)) (k : Fin d → ℤ) :
    IsAlgebraic ℚ ((inc P).coeff k * a) := by
  by_cases he : k ∈ Set.range (exponent (d := d))
  · obtain ⟨e,rfl⟩ := he
    rw [coeff_inc]
    exact h e
  · have hx : (inc P).coeff k = 0 := Finsupp.mapDomain_of_notMem_range P.coeff k he
    rw [hx, zero_mul]
    exact isIntegral_zero.isAlgebraic

end
end AlgebraicFactor

open AlgebraicFactor

/-- Every Laurent divisor of a nonzero Laurent polynomial with algebraic
coefficients can be scaled by one nonzero complex constant so that all
of its coefficients are algebraic. -/
theorem laurent_divisor_scaled {d : ℕ} (F D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (hF : F ≠ 0) (hcoeff : ∀ k, IsAlgebraic ℚ (F.coeff k)) (hD : D ∣ F) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ k, IsAlgebraic ℚ (D.coeff k * a) := by
  obtain ⟨G,hG⟩ := hD
  obtain ⟨P,w,hP⟩ := clear_denominators D
  obtain ⟨Q,v,hQ⟩ := clear_denominators G
  have he : inc (P*Q) = F * AddMonoidAlgebra.single (w+v) 1 := by
    rw [map_mul, hP, hQ, mul_mul_mul_comm, ← hG, AddMonoidAlgebra.single_mul_single, one_mul]
  have hn : P*Q ≠ 0 := by
    intro heq
    rw [heq, map_zero] at he
    exact mul_ne_zero hF (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero) he.symm
  have ha (e) : IsAlgebraic ℚ ((P*Q).coeff e) := by
    rw [← coeff_inc, he, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
    exact hcoeff _
  obtain ⟨a,ha',hs⟩ := normalize_mv hn ha
  refine ⟨a,ha',fun k => ?_⟩
  have h := lift_alg hs (k+w)
  rwa [hP, AddMonoidAlgebra.coeff_mul_single_apply, add_neg_cancel_right, mul_one] at h

/-- A squarefree part can be chosen over the field of algebraic numbers. -/
theorem laurent_algebraic_squarefree_part {d : ℕ} (F : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (hF : F ≠ 0) (hcoeff : ∀ k, IsAlgebraic ℚ (F.coeff k)) :
    ∃ D : AddMonoidAlgebra ℂ (Fin d → ℤ), Squarefree D ∧ D ∣ F ∧
      (∃ k : ℕ, 0 < k ∧ F ∣ D ^ k) ∧ ∀ k, IsAlgebraic ℚ (D.coeff k) := by
  obtain ⟨D,hs,hD,k,hk,hpow⟩ := laurent_squarefree_part F hF
  obtain ⟨a,ha,hc⟩ := laurent_divisor_scaled F D hF hcoeff hD
  let u : Laurent ℂ d := AddMonoidAlgebra.single 0 a
  have hu : IsUnit u := by
    apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single 0 a⁻¹)
    rw [show u = _ from rfl, AddMonoidAlgebra.single_mul_single, zero_add,
      mul_inv_cancel₀ ha, AddMonoidAlgebra.one_def]
  have he := associated_mul_unit_right D u hu
  refine ⟨D*u,he.squarefree_iff.mp hs,he.dvd_iff_dvd_left.mp hD,⟨k,hk,?_⟩,fun j => ?_⟩
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left hpow _
  · unfold u
    rw [AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, add_zero]
    exact hc j

end SinSum
