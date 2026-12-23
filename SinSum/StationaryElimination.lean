module

public import SinSum.StationaryIdeal
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

/-! Polynomial identities for stationary elimination, including at singular
specializations of the perturbation parameter. -/
noncomputable section
open scoped Polynomial BigOperators nonZeroDivisors
namespace SinSum.Stationary
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {ι A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

private theorem clear_relation (I : Ideal (MvPolynomial ι A)) (P : MvPolynomial ι A)
    (h : ∃ H : K[X], H ≠ 0 ∧ Polynomial.aeval (MvPolynomial.map (algebraMap A K) P) H ∈
      I.map (MvPolynomial.map (algebraMap A K))) :
    ∃ H : A[X], H ≠ 0 ∧ Polynomial.aeval P H ∈ I := by
  obtain ⟨H,hH,hm⟩ := h
  let J := I.map (MvPolynomial.map (algebraMap A K))
  let G := IsLocalization.integerNormalization A⁰ H
  obtain ⟨b,bprop,hb⟩ := IsLocalization.integerNormalization_spec A⁰ H
  change G.map (algebraMap A K) = (b:A) • H at hb
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hb
  have hbne : algebraMap A K (b:A) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp bprop)
  have hG : G ≠ 0 := by
    intro e; rw [e,Polynomial.map_zero] at hb
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hbne) hH) hb.symm
  let f := MvPolynomial.map (σ:=ι) (algebraMap A K)
  have hcomm : (algebraMap K (MvPolynomial ι K)).comp (algebraMap A K) =
        f.comp (algebraMap A (MvPolynomial ι A)) := by
    ext r; simp [f,MvPolynomial.algebraMap_eq]
  have hmap : f (Polynomial.aeval P G) ∈ J := by
    rw [Polynomial.map_aeval_eq_aeval_map hcomm,hb,map_mul]
    exact J.mul_mem_left _ hm
  let M := A⁰.map (MvPolynomial.C (σ:=ι))
  obtain ⟨q,hq,hmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M (MvPolynomial ι K) I
      (Polynomial.aeval P G)).mp hmap
  obtain ⟨a,ha,rfl⟩ := hq
  refine ⟨Polynomial.C a*G,mul_ne_zero (Polynomial.C_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha)) hG,?_⟩
  simpa only [map_mul,Polynomial.aeval_C,MvPolynomial.algebraMap_eq] using hmem

/-- The whole eliminant can be certified by a polynomial identity over the
original coefficient domain. No specialization of a rational function is needed. -/
theorem polynomial_certificate [Fintype ι] [DecidableEq ι] (s : ℕ) (a : A) (ha : a≠0)
    (G : ι → MvPolynomial ι A) (hdeg : ∀ i m, m ∈ (G i).support → (∑ j, m j)<s)
    (P : MvPolynomial ι A) :
    ∃ (H : A[X]) (U : ι → MvPolynomial ι A), H ≠ 0 ∧
      Polynomial.aeval P H = ∑ i, U i * (MvPolynomial.C a*MvPolynomial.X i^s-G i) := by
  classical
  let K := FractionRing A
  let φ := algebraMap A K
  let f := MvPolynomial.map (σ:=ι) φ
  let F (i : ι) : MvPolynomial ι K := MvPolynomial.C (φ a)⁻¹ * f (G i)
  let gen (i : ι) := MvPolynomial.C a * MvPolynomial.X i ^ s - G i
  let I := Ideal.span (Set.range gen)
  have hφ : φ a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  have hsmall (i m) (hm : m ∈ (F i).support) : (∑ j, m j)<s := by
    apply hdeg i m
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    simp only [F,f,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map] at hm
    exact fun h => hm (by simp [h])
  have hinc : criticalIdeal s F ≤ I.map f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : gen i ∈ I := Ideal.subset_span ⟨i,rfl⟩
    have hm := (I.map f).mul_mem_left (MvPolynomial.C (φ a)⁻¹) (Ideal.mem_map_of_mem f hi)
    have he : MvPolynomial.C (φ a)⁻¹ * f (gen i) = MvPolynomial.X i ^ s - F i := by
      simp only [gen,f,map_sub,map_mul,map_pow,MvPolynomial.map_X,MvPolynomial.map_C,mul_sub,F,
        ← mul_assoc,← MvPolynomial.C_mul,inv_mul_cancel₀ hφ,map_one,one_mul]
    change MvPolynomial.X i ^ s - F i ∈ I.map f
    rw [← he]
    exact hm
  obtain ⟨H,hH,hh⟩ := has_eliminant s F hsmall (f P)
  obtain ⟨L,hL,hl⟩ := clear_relation (K:=K) I P ⟨H,hH,hinc hh⟩
  obtain ⟨U,hU⟩ := Ideal.mem_span_range_iff_exists_fun.mp hl
  exact ⟨L,U,hL,hU.symm⟩

end SinSum.Stationary
