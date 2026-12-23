import SinSum.EliminationSlice
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Relative squarefree reduction, exceptional fibers, and the fixed coefficient
of a sine equation along an admissible integer direction. -/
open Polynomial Set
open scoped BigOperators Polynomial nonZeroDivisors
noncomputable section
namespace SinSum.Elimination

private theorem clear_dvd {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] {P Q : A[X]}
    (h : P.map (algebraMap A K) ∣ Q.map (algebraMap A K)) :
    ∃ c : A, c ≠ 0 ∧ P ∣ C c*Q := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨⟨c,hc⟩,he⟩ := IsLocalization.integerNormalization_map_to_map A⁰ u
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,Subtype.coe_mk] at he
  refine ⟨c,mem_nonZeroDivisors_iff_ne_zero.mp hc,IsLocalization.integerNormalization A⁰ u,?_⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective _ _)
  simp only [Polynomial.map_mul,Polynomial.map_C,he,hu]
  ring

/-- Radical principal ideals stay radical on passing to the fraction field of
the coefficient ring. The elementary proof clears a denominator before applying radicality. -/
theorem map_radical_fraction {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] {D : A[X]} (hd : IsRadical D) :
    IsRadical (D.map (algebraMap A K)) := by
  let φ := algebraMap A K
  intro n q hq
  obtain ⟨⟨b,hb⟩,hQ⟩ := IsLocalization.integerNormalization_map_to_map A⁰ q
  let Q := IsLocalization.integerNormalization A⁰ q
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,Subtype.coe_mk] at hQ
  change Q.map φ = C (φ b)*q at hQ
  have hpow : D.map φ ∣ (Q^(n+1)).map φ := by
    rw [Polynomial.map_pow,hQ,mul_pow]
    exact (hq.trans (pow_dvd_pow q (Nat.le_succ n))).trans (dvd_mul_left _ _)
  obtain ⟨c,hc,hcD⟩ := clear_dvd hpow
  have hp : C c * Q^(n+1) ∣ (C c*Q)^(n+1) := by
    refine ⟨C c^n,?_⟩
    rw [mul_pow,pow_succ (C c)]; ring
  have hnorm := Polynomial.map_dvd φ (hd (n+1) (C c*Q) (hcD.trans hp))
  rw [Polynomial.map_mul,Polynomial.map_C,hQ,← mul_assoc,← map_mul] at hnorm
  have hscalar : IsUnit (C (φ (c*b)) : K[X]) := Polynomial.isUnit_C.mpr
    (IsUnit.mk0 _ ((map_ne_zero_iff φ (IsFractionRing.injective A K)).mpr
      (mul_ne_zero hc (mem_nonZeroDivisors_iff_ne_zero.mp hb))))
  rw [map_mul] at hscalar
  exact hnorm.trans (associated_unit_mul_left q _ hscalar).dvd

theorem map_squarefree_fraction {A K : Type*} [CommRing A] [IsDomain A]
    [DecompositionMonoid A[X]] [Field K] [Algebra A K] [IsFractionRing A K]
    {D : A[X]} (hd : Squarefree D) : Squarefree (D.map (algebraMap A K)) :=
  (map_radical_fraction hd.isRadical).squarefree
    ((Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).mpr hd.ne_zero)

/-- Clearing the scalar denominators of a squarefree part and both divisibilities
does not require factorization over the multivariate coefficient ring. -/
theorem fraction_squarefree_reduction {A : Type*} [CommRing A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {H : A[X]} (hH : H ≠ 0) :
    ∃ (D : A[X]) (a b : A) (N : ℕ), a≠0 ∧ b≠0 ∧
      Squarefree (D.map (algebraMap A K)) ∧ D ∣ C a*H ∧ H ∣ C b*D^N := by
  let φ := algebraMap A K
  have hi : Function.Injective φ := IsFractionRing.injective A K
  have hHK : H.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hi).mpr hH
  obtain ⟨g,N,hg,hgH,hHg⟩ := exists_squarefree_dvd_pow_of_ne_zero hHK
  let D := IsLocalization.integerNormalization A⁰ g
  obtain ⟨⟨c,hc⟩,hD⟩ := IsLocalization.integerNormalization_map_to_map A⁰ g
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,Subtype.coe_mk] at hD
  change D.map φ = C (φ c)*g at hD
  have hunit : IsUnit (C (φ c) : K[X]) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ((map_ne_zero_iff φ hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)))
  have hass : Associated (D.map φ) g := by rw [hD]; exact associated_unit_mul_left g _ hunit
  obtain ⟨a,ha,h1⟩ := clear_dvd (hass.dvd.trans hgH)
  have powdvd : H.map φ ∣ (D^N).map φ := by
    rw [Polynomial.map_pow]; exact hHg.trans (pow_dvd_pow_of_dvd hass.dvd' N)
  obtain ⟨b,hb,h2⟩ := clear_dvd powdvd
  exact ⟨D,a,b,N,ha,hb,hg.squarefree_of_dvd hass.dvd,h1,h2⟩

/-- On every fiber away from the denominator a*b the squarefree part and
the original equation have exactly the same zeros after arbitrary specialization. -/
theorem specialized_zero_iff {A K : Type*} [CommRing A] [Field K] (φ : A →+* K)
    {D H : A[X]} {a b : A} {N : ℕ} (h1 : D ∣ C a*H) (h2 : H ∣ C b*D^N)
    (hc : φ (a*b) ≠ 0) (x : K) :
    D.eval₂ φ x=0 ↔ H.eval₂ φ x=0 := by
  rw [map_mul,mul_ne_zero_iff] at hc
  let ψ := Polynomial.eval₂RingHom φ x
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  have e1 := congrArg ψ hu
  have e2 := congrArg ψ hv
  change ψ (C a*H) = ψ (D*u) at e1
  change ψ (C b*D^N) = ψ (H*v) at e2
  simp only [map_mul,map_pow,ψ,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] at e1 e2
  constructor
  · intro h
    rw [h,zero_mul] at e1
    exact (mul_eq_zero.mp e1).resolve_left hc.1
  · intro h
    rw [h,zero_mul] at e2
    exact (pow_eq_zero_iff (by
      intro hN
      rw [hN,pow_zero,mul_one] at e2; exact hc.2 e2)).mp
        ((mul_eq_zero.mp e2).resolve_left hc.2)

/-- Exceptional fibers from denominator clearing are included in the eliminant.
Consequently only the derivative on *nonexceptional* fibers must vanish. -/
theorem singular_branch_reduction {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (H : (MvPolynomial (Fin d) K)[X]) (hH : H≠0)
    (j : ℕ) (hc : ∀ z : Fin d → K, (∀ i, z i≠0) → MvPolynomial.eval z (H.coeff j) ≠ 0) :
    ∃ (D : (MvPolynomial (Fin d) K)[X]) (E : MvPolynomial (Fin d) K), E ≠ 0 ∧
      Squarefree (D.map (algebraMap _ (FractionRing (MvPolynomial (Fin d) K)))) ∧
      (∀ x z, MvPolynomial.eval z E≠0 →
        (D.eval₂ (MvPolynomial.eval z) x=0 ↔ H.eval₂ (MvPolynomial.eval z) x=0)) ∧
      ∀ Z : K → (Fin d → K) → Prop, (∀ x z, Z x z → H.eval₂ (MvPolynomial.eval z) x=0) →
        (∀ x z, Z x z → MvPolynomial.eval z E≠0 → D.derivative.eval₂ (MvPolynomial.eval z) x=0) →
        ∃ B : ℕ, 2 ≤ B ∧ {s : K×K | s.2≠0 ∧ Z s.1 (fun i => s.2^(B^i.val))}.Finite := by
  obtain ⟨D,a,b,N,ha,hb,hs,h1,h2⟩ := fraction_squarefree_reduction
    (FractionRing (MvPolynomial (Fin d) K)) hH
  let E := a*b
  have hE : E ≠ 0 := mul_ne_zero ha hb
  have iffZ (x z) (h : MvPolynomial.eval z E≠0) := specialized_zero_iff _ h1 h2 h x
  refine ⟨D,E,hE,hs,iffZ,?_⟩
  intro Z hZ hd
  have hcop := PerfectField.separable_iff_squarefree.mpr hs
  rw [Polynomial.separable_def,Polynomial.derivative_map] at hcop
  obtain ⟨R,U,V,hR,he⟩ := clear_bezout D D.derivative hcop
  refine finite_monomial_slice Z (E*R) (mul_ne_zero hE hR) ?_
    (fun z => H.map (MvPolynomial.eval z)) ?_ ?_
  · intro x z hx
    rw [map_mul]
    by_cases hexc : MvPolynomial.eval z E=0
    · rw [hexc,zero_mul]
    · have e := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval z) x) he
      simp only [map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
        (iffZ x z hexc).mpr (hZ _ _ hx),hd _ _ hx hexc,mul_zero,add_zero] at e
      rw [← e,mul_zero]
  · intro z hz hzero
    apply hc z hz
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using
      congrArg (fun p : K[X] => p.coeff j) hzero
  · intro x z h
    rw [Polynomial.eval_map]; exact hZ _ _ h

end SinSum.Elimination
