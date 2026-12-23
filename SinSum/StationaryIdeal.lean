module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Elimination for a perturbed critical system. Each pure coordinate power
equals a polynomial of strictly smaller total degree. -/
noncomputable section
open scoped BigOperators Polynomial
open MvPolynomial
namespace SinSum.Stationary

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def criticalIdeal (s : ℕ) (F : ι → MvPolynomial ι K) : Ideal (MvPolynomial ι K) :=
  Ideal.span (Set.range (fun i => X i ^ s - F i))

def powerProduct {A : Type*} [CommMonoid A] (z : ι → A) (v : ι → ℕ) : A := ∏ i, z i ^ v i

private theorem powerProduct_add {A : Type*} [CommMonoid A] (z : ι → A) (u v : ι → ℕ) :
    powerProduct z (u+v) = powerProduct z u * powerProduct z v := by
  simp [powerProduct,pow_add,Finset.prod_mul_distrib]

private theorem powerProduct_single {A : Type*} [CommMonoid A] (z : ι → A) (i : ι) (s : ℕ) :
    powerProduct z (Pi.single i s) = z i^s := by
  classical
  simp [powerProduct,Pi.single_apply,apply_ite]

theorem finite_critical_quotient (s : ℕ) (F : ι → MvPolynomial ι K)
    (hdeg : ∀ i m, m ∈ (F i).support → (∑ j, m j) < s) :
    Module.Finite K (MvPolynomial ι K ⧸ criticalIdeal s F) := by
  classical
  let I := criticalIdeal s F
  let mk := Ideal.Quotient.mk I
  let z (i : ι) := mk (X i)
  let basis (w : ι → Fin s) := powerProduct z (fun i => (w i).val)
  let T := Finset.univ.image basis
  let S := Submodule.span K (↑T : Set (MvPolynomial ι K ⧸ I))
  have rel (i : ι) : z i^s = mk (F i) := by
    have h : X i^s - F i ∈ I := Ideal.subset_span ⟨i,rfl⟩
    have he := (Ideal.Quotient.eq_zero_iff_mem).mpr h
    simpa only [map_sub,map_pow,sub_eq_zero,mk,z] using he
  have terms (q : MvPolynomial ι K) :
      mk q = ∑ m ∈ q.support, q.coeff m • powerProduct z (fun j => m j) := by
    calc mk q = mk (∑ m ∈ q.support, monomial m (q.coeff m)) := congrArg mk q.as_sum
         _ = _ := by
           rw [map_sum]
           apply Finset.sum_congr rfl
           intro m hm
           rw [monomial_eq, C_mul']
           have hp : mk (m.prod (fun j e => (X j : MvPolynomial ι K)^e)) =
               powerProduct z (fun j => m j) := by
             rw [Finsupp.prod_fintype _ _ (by simp),map_prod]
             simp only [powerProduct,z,map_pow]
           exact (map_smul (Ideal.Quotient.mkₐ K I) (q.coeff m) _).trans
             (congrArg (fun p => q.coeff m • p) hp)
  let size (v : ι → ℕ) := ∑ i, v i
  have mono (v : ι → ℕ) : powerProduct z v ∈ S := by
    induction hv : size v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases small : ∀ i, v i < s
      · let w (i : ι) : Fin s := ⟨v i,small i⟩
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩)
      · push_neg at small
        obtain ⟨i,hi⟩ := small
        let w := Function.update v i (v i-s)
        have he : w + Pi.single i s = v := by
          funext j
          by_cases hj : j=i
          · subst j; simp [w,Nat.sub_add_cancel hi]
          · simp [w,Function.update_of_ne hj,Pi.single_apply,hj,Ne.symm hj]
        have hsz : size w + s = size v := by
          conv_rhs => rw [← he]
          simp [size,Finset.sum_add_distrib,Pi.single_apply]
        rw [←he,powerProduct_add,powerProduct_single,rel i,terms,Finset.mul_sum]
        apply S.sum_mem
        intro m hm
        rw [mul_smul_comm,← powerProduct_add]
        apply S.smul_mem
        apply ih (size (w + fun j => m j)) _ _ rfl
        have hd := hdeg i m hm
        have hadd : size (w+fun j => m j) = size w + ∑ j, m j := by
          simp [size,Finset.sum_add_distrib]
        omega
  apply Module.finite_def.mpr
  refine ⟨T,Submodule.eq_top_iff'.mpr (fun x => ?_)⟩
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
  change mk q ∈ S
  rw [terms]
  exact S.sum_mem (fun m _ => S.smul_mem _ (mono _))

/-- A nonzero univariate equation for the image of every polynomial in the
stationary quotient. The vanishing has an explicit polynomial-ideal witness. -/
theorem has_eliminant (s : ℕ) (F : ι → MvPolynomial ι K)
    (hdeg : ∀ i m, m ∈ (F i).support → (∑ j, m j)<s) (P : MvPolynomial ι K) :
    ∃ H : K[X], H ≠ 0 ∧ Polynomial.aeval P H ∈ criticalIdeal s F := by
  let I := criticalIdeal s F
  letI : Module.Finite K (MvPolynomial ι K ⧸ I) := finite_critical_quotient s F hdeg
  obtain ⟨H,hm,he⟩ := IsIntegral.of_finite K (Ideal.Quotient.mk I P)
  refine ⟨H,hm.ne_zero,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change (Ideal.Quotient.mkₐ K I) (Polynomial.aeval P H) = 0
  rw [← Polynomial.aeval_algHom_apply]
  exact he

end SinSum.Stationary
