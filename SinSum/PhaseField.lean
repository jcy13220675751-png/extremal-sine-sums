module

public import SinSum.PowerSigns
public import SinSum.CoefficientBounds

public section

open scoped BigOperators ComplexConjugate
open UnitAddTorus

namespace SinSum
open MomentCuts OrderedRoot

namespace PhaseField

noncomputable section

variable {d m : ℕ}

private def reflected (P : Laurent ℂ d) : Laurent ℂ d :=
  ∑ a ∈ P.coeff.support, AddMonoidAlgebra.single (-a) (conj (P.coeff a))

private theorem eval_reflected (P : Laurent ℂ d) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (reflected P) = conj (ev (RingHom.id ℂ) θ P) := by
  rw [reflected, map_sum, ev_eq _ P]
  simp only [ev_single, RingHom.id_apply, mFourier_neg, map_sum, map_mul]

private theorem coeff_reflected (P : Laurent ℂ d) (k : Fin d → ℤ) :
    (reflected P).coeff k = conj (P.coeff (-k)) := by
  classical
  rw [reflected, AddMonoidAlgebra.coeff_sum]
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

private theorem halve (θ : UnitAddTorus (Fin d)) :
    ∃ t : UnitAddTorus (Fin d), (2:ℤ) • t = θ := by
  choose x _ hx using fun i => AddCircle.eq_coe_Ico (θ i)
  refine ⟨fun i => ((x i / 2 : ℝ) : UnitAddCircle), ?_⟩
  funext i
  rw [two_zsmul, Pi.add_apply, ← AddCircle.coe_add, add_halves, hx]

private theorem coefficient_relation (D : Laurent ℂ d) (b : Fin d → ℤ) (s : ℂ)
    (h : ∀ θ : UnitAddTorus (Fin d),
      (s * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0) (k : Fin d → ℤ) :
    D.coeff k * s = conj (D.coeff (-(k+b))) * conj s := by
  have he : D * AddMonoidAlgebra.single b s =
      reflected D * AddMonoidAlgebra.single 0 (conj s) := by
    apply ev_ext (RingHom.id ℂ)
    intro θ
    obtain ⟨t,rfl⟩ := halve θ
    have ht := Complex.conj_eq_iff_im.mpr (h t)
    have hmul : conj (mFourier b t) * mFourier b t = 1 := by
      rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero]; rfl
    have hd : mFourier b ((2:ℤ) • t) = mFourier b t * mFourier b t := by
      rw [← mFourier_add]
      simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, two_zsmul, Pi.add_apply,
        add_smul, smul_add]
    rw [map_mul, map_mul, ev_single, ev_single, eval_reflected, RingHom.id_apply,
      RingHom.id_apply, hd, mFourier_zero, one_apply, mul_one]
    calc
      _ = (s * mFourier b t * ev (RingHom.id ℂ) ((2:ℤ) • t) D) * mFourier b t := by ring
      _ = _ := by
        rw [← ht, map_mul, map_mul]
        linear_combination conj s * conj (ev (RingHom.id ℂ) ((2:ℤ) • t) D) * hmul
  have hc := congrArg (fun P : Laurent ℂ d => P.coeff (k+b)) he
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, add_neg_cancel_right, neg_zero, add_zero,
    coeff_reflected] at hc
  exact hc

private theorem replace_scalar {s p z : ℂ} (hs : s ≠ 0) (hp : p * conj s = conj p * s)
    (hz : (s*z).im = 0) : (p*z).im = 0 := by
  have hh := Complex.conj_eq_iff_im.mpr hz
  rw [map_mul] at hh
  apply Complex.conj_eq_iff_im.mp
  rw [map_mul]
  apply mul_left_cancel₀ (show conj s ≠ 0 by simpa using hs)
  calc
    _ = conj p * (conj s * conj z) := by ring
    _ = _ := by rw [hh, ← mul_assoc, ← hp]; ring

/- Let c and a be reflected coefficients. If c*s = conj(a)*conj(s),
then conj(a)+conj(c) and i*(conj(a)-conj(c)) are both on the real line
through s. At least one of them is nonzero when c is nonzero. -/
private theorem scalar {g : Vec m} {l u : ℚ} {x : ℝ} (cert : RootCertificate g l u x)
    {a c s : ℂ} (hc : c ≠ 0) (h : c*s = conj a * conj s)
    (ha' : ∃ p : Pair m, pairValue p x = a) (hc' : ∃ p : Pair m, pairValue p x = c) :
    ∃ p : Pair m, pairValue p x ≠ 0 ∧ pairValue p x * conj s = conj (pairValue p x) * s := by
  obtain ⟨A,hA⟩ := ha'
  obtain ⟨C,hC⟩ := hc'
  have h' := congrArg (starRingEnd ℂ) h
  rw [map_mul, map_mul, starRingEnd_self_apply, starRingEnd_self_apply] at h'
  by_cases he : conj a + conj c = 0
  · refine ⟨pairMul g (imaginary m) (pairStar A - pairStar C), ?_⟩
    rw [pairValue_mul _ _ _ _ cert.root, pairValue_imaginary, pairValue_sub, pairValue_star,
      pairValue_star, hA, hC]
    constructor
    · apply mul_ne_zero Complex.I_ne_zero
      intro hzero
      apply (show conj c ≠ 0 by simpa using hc)
      linear_combination (he - hzero) / 2
    · rw [map_mul, Complex.conj_I, map_sub, starRingEnd_self_apply, starRingEnd_self_apply]
      linear_combination -Complex.I * h - Complex.I * h'
  · refine ⟨pairStar A + pairStar C, ?_⟩
    rw [pairValue_add, pairValue_star, pairValue_star, hA, hC]
    refine ⟨he, ?_⟩
    rw [map_add, starRingEnd_self_apply, starRingEnd_self_apply]
    linear_combination -h + h'

end
end PhaseField

open PhaseField

/-- A real-valued normalization after doubling can always use a nonzero
scalar represented in the same ordered-root coefficient field.
The character b does not change. -/
theorem phase_in_field_fixed {d m : ℕ} {g : Vec m} {l u : ℚ} {x : ℝ}
    (cert : RootCertificate g l u x) (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) (hne : D ≠ 0)
    (hcoeff : ∀ k, ∃ p : Pair m, pairValue p x = D.coeff k)
    (b : Fin d → ℤ) (s : ℂ) (hs : s ≠ 0)
    (h : ∀ θ : UnitAddTorus (Fin d),
      (s * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0) :
    ∃ p : Pair m, pairValue p x ≠ 0 ∧ ∀ θ : UnitAddTorus (Fin d),
      (pairValue p x * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0 := by
  have hn : D.coeff.support.Nonempty := by
    rwa [Finsupp.support_nonempty_iff, Ne, AddMonoidAlgebra.coeff_eq_zero]
  obtain ⟨k,hk⟩ := hn
  obtain ⟨p,hp,he⟩ := scalar cert (Finsupp.mem_support_iff.mp hk)
    (coefficient_relation D b s h k) (hcoeff _) (hcoeff _)
  refine ⟨p,hp,fun θ => ?_⟩
  rw [mul_assoc]
  exact replace_scalar hs he (by rw [← mul_assoc]; exact h θ)

/-- The promise required to search for a normalization over the input
coefficient field follows from the existence of any complex phase. -/
theorem phase_in_field {d m : ℕ} {g : Vec m} {l u : ℚ} {x : ℝ}
    (cert : RootCertificate g l u x) (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) (hne : D ≠ 0)
    (hcoeff : ∀ k, ∃ p : Pair m, pairValue p x = D.coeff k)
    (h : ∃ (b : Fin d → ℤ) (s : ℂ), s ≠ 0 ∧ ∀ θ : UnitAddTorus (Fin d),
      (s * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0) :
    ∃ (b : Fin d → ℤ) (p : Pair m), pairValue p x ≠ 0 ∧ ∀ θ : UnitAddTorus (Fin d),
      (pairValue p x * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0 := by
  obtain ⟨b,s,hs,h⟩ := h
  exact ⟨b, phase_in_field_fixed cert D hne hcoeff b s hs h⟩

end SinSum
