module

public import SinSum.MannTorus

@[expose] public section

/-! Exact arithmetic for deciding whether a rational cyclotomic sum vanishes.
Multiply by the factors 1-X^d at all proper divisors, then reduce exponents modulo N. -/
open scoped Polynomial BigOperators
open Polynomial
namespace SinSum.Mann

private theorem primitive_factor {N : ℕ} (hN : 0<N) (f : ℚ[X]) :
    cyclotomic N ℚ ∣ f ↔ ((X:ℚ[X])^N-1) ∣
      f * ∏ d ∈ N.properDivisors, (1-X^d) := by
  constructor
  · intro h
    rw [← prod_cyclotomic_eq_X_pow_sub_one hN,← Nat.cons_self_properDivisors hN.ne',
      Finset.prod_cons]
    apply mul_dvd_mul h
    apply Finset.prod_dvd_prod_of_dvd
    intro d hd
    simpa only [dvd_neg,neg_sub] using
      (dvd_neg.mpr (cyclotomic.dvd_X_pow_sub_one d ℚ))
  · rintro ⟨g,hg⟩
    let ω := labelRoot N
    have hw : IsPrimitiveRoot ω N := labelRoot_primitive _ hN
    have he := congrArg (aeval ω) hg
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, hw.pow_eq_one, sub_self, zero_mul,
      map_prod] at he
    rw [cyclotomic_eq_minpoly_rat hw hN, minpoly.dvd_iff]
    apply (mul_eq_zero.mp he).resolve_right
    apply Finset.prod_ne_zero_iff.mpr
    intro d hd
    apply sub_ne_zero.mpr
    intro h
    have hdiv := hw.dvd_of_pow_eq_one d h.symm
    exact ((Nat.mem_properDivisors.mp hd).2.not_ge) (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors hd) hdiv)

private theorem power_remainder (N e : ℕ) :
    ((X:ℚ[X])^N-1) ∣ X^e-X^(e%N) := by
  have h := dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one ((X:ℚ[X])^N) (e/N)) (X^(e%N))
  convert h using 1
  calc
    (X:ℚ[X])^e-X^(e%N) = X^(e%N+N*(e/N))-X^(e%N) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul]; ring

private theorem folded_test {ι : Type*} (s : Finset ι) (a : ι → ℚ) (e : ι → ℕ)
    {N : ℕ} (hN : 0<N) :
    ((X:ℚ[X])^N-1) ∣ (∑ i ∈ s, C (a i)*X^(e i)) ↔
      ∀ r : Fin N, (∑ i ∈ s, if r.val=(e i)%N then a i else 0)=0 := by
  let R : ℚ[X] := ∑ i ∈ s, C (a i)*X^(e i%N)
  have hd : ((X:ℚ[X])^N-1) ∣ (∑ i ∈ s, C (a i)*X^(e i))-R := by
    unfold R
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (power_remainder N (e i)) _
  have hcoeff (r : ℕ) : R.coeff r = ∑ i ∈ s, if r=(e i)%N then a i else 0 := by
    simp [R,finsetSum_coeff]
  have hlarge (r : ℕ) (hr : N≤r) : R.coeff r=0 := by
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (ne_of_gt ((Nat.mod_lt _ hN).trans_le hr))
  have hdeg : R.degree < (X^N-1:ℚ[X]).degree := by
    rw [show (1:ℚ[X])=C 1 by simp,degree_X_pow_sub_C hN,degree_lt_iff_coeff_zero]
    exact hlarge
  constructor
  · intro hf
    have hR : R=0 := eq_zero_of_dvd_of_degree_lt ((dvd_sub_right hf).mp hd) hdeg
    intro r
    rw [← hcoeff,hR,coeff_zero]
  · intro hf
    have hR : R=0 := by
      ext r
      rw [coeff_zero]
      by_cases hr : r<N
      · rw [hcoeff]; exact hf ⟨r,hr⟩
      · exact hlarge r (by omega)
    simpa only [hR,sub_zero] using hd

/-- Coefficients after multiplying by the proper-divisor factors and reducing modulo X^N-1. -/
def blockCheck {ι : Type*} [DecidableEq ι] (N : ℕ) (c : ι → ℚ) (lab : ι → ℕ)
    (b : Finset ι) : Bool :=
  let s := b ×ˢ N.properDivisors.powerset
  decide (∀ r : Fin N, (∑ a ∈ s,
    if r.val=(lab a.1+∑ d ∈ a.2, d)%N then c a.1*(-1)^a.2.card else 0)=0)

theorem blockCheck_spec {ι : Type*} [DecidableEq ι] {N : ℕ} (hN : 0<N)
    (c : ι → ℚ) (lab : ι → ℕ) (b : Finset ι) :
    blockCheck N c lab b=true ↔ cyclotomic N ℚ ∣ ∑ i ∈ b, C (c i)*X^(lab i) := by
  let s := b ×ˢ N.properDivisors.powerset
  let a (t : ι × Finset ℕ) := c t.1*(-1)^t.2.card
  let e (t : ι × Finset ℕ) := lab t.1+∑ d ∈ t.2, d
  have heq : (∑ i ∈ b, C (c i)*X^(lab i)) * (∏ d ∈ N.properDivisors,(1-X^d)) =
      ∑ t ∈ s, C (a t)*X^(e t) := by
    rw [Finset.prod_sub (fun _ => (1:ℚ[X])) (fun d : ℕ => X^d)]
    simp only [Finset.prod_const_one,mul_one,Finset.sum_mul,Finset.mul_sum,s,Finset.sum_product,
      a,e,map_mul,map_pow,map_neg,map_one,pow_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_pow_eq_pow_sum]
    ring
  unfold blockCheck
  rw [decide_eq_true_eq,primitive_factor hN,heq,folded_test s a e hN]

/-- Boolean validity test on a Mann partition and its primorial labels. -/
def patternCheck {n : ℕ} (c : Fin n → ℚ) (P : Pattern (Fin n)) : Bool :=
  decide (∀ b ∈ P.1.parts, blockCheck (labelOrder (Fin n)) c (fun i => (P.2 i).val) b=true)

theorem patternCheck_spec {n : ℕ} (c : Fin n → ℚ) (P : Pattern (Fin n)) :
    patternCheck c P=true ↔ validPattern c P := by
  simp [patternCheck,validPattern,blockPolynomial,blockCheck_spec (primorial_pos _),labelOrder]

end SinSum.Mann
