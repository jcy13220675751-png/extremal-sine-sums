import SinSum.IsolateRoot
import SinSum.GridNumerics

/-! Converting a real scalar annihilator to rational data for the level 2 i m. -/
open scoped Polynomial Matrix ComplexConjugate
open Polynomial Set Filter
namespace SinSum.RootInterval
open SinSum.Mann SinSum.Coeffs

/-- Real and imaginary coefficients after substituting b i X. -/
def rotate (b : ℚ) : List ℚ → (List ℚ)×(List ℚ)
  | [] => ([],[])
  | c::cs =>
    let v := rotate b cs
    (c :: Coeffs.scale (-b) v.2, 0 :: Coeffs.scale b v.1)

def rotationNorm (b : ℚ) (cs : List ℚ) : List ℚ :=
  let P := rotate b cs
  Coeffs.add (Coeffs.mul P.1 P.1) (Coeffs.mul P.2 P.2)

private theorem rotate_spec (b : ℚ) (cs : List ℚ) (z : ℂ) :
    let F := coefficientPolynomial cs
    let V := rotate b cs
    let U := aeval z (coefficientPolynomial V.1)
    let W := aeval z (coefficientPolynomial V.2)
    aeval ((b:ℂ)*Complex.I*z) F = U + Complex.I*W ∧
    aeval (-((b:ℂ)*Complex.I*z)) F = U - Complex.I*W := by
  induction cs with
  | nil => simp [coefficientPolynomial,rotate]
  | cons c cs ih =>
    obtain ⟨ep,em⟩ := ih
    dsimp only at ep em ⊢
    simp only [rotate,coefficientPolynomial,scale_spec,map_add,map_mul,aeval_C,aeval_X,map_zero,zero_add,ep,em]
    constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem rotationNorm_eval (b : ℚ) (cs : List ℚ) (z : ℂ) :
    aeval z (coefficientPolynomial (rotationNorm b cs)) =
      aeval ((b:ℂ)*Complex.I*z) (coefficientPolynomial cs) *
      aeval (-((b:ℂ)*Complex.I*z)) (coefficientPolynomial cs) := by
  obtain ⟨hp,hn⟩ := rotate_spec b cs z
  rw [hp,hn]
  simp only [rotationNorm,add_spec,mul_spec,map_add,map_mul]
  ring_nf; simp [Complex.I_sq]

theorem rotationNorm_ne_zero {b : ℚ} (hb : b≠0) {cs : List ℚ} (hn : coefficientPolynomial cs≠0) :
    coefficientPolynomial (rotationNorm b cs)≠0 := by
  let P := coefficientPolynomial cs
  have hmul : (b:ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast hb) Complex.I_ne_zero
  have inj : Function.Injective (fun z : ℂ => (b:ℂ)*Complex.I*z) := mul_right_injective₀ hmul
  have inj' : Function.Injective (fun z : ℂ => -((b:ℂ)*Complex.I*z)) := neg_injective.comp inj
  have h1 := (P.rootSet_finite ℂ).preimage inj.injOn
  have h2 := (P.rootSet_finite ℂ).preimage inj'.injOn
  obtain ⟨z,hz⟩ := (h1.union h2).exists_notMem
  intro he
  have e := rotationNorm_eval b cs z
  rw [he,map_zero] at e
  rcases mul_eq_zero.mp e.symm with z1|z2
  · exact hz (Or.inl ((mem_rootSet_of_ne hn).mpr z1))
  · exact hz (Or.inr ((mem_rootSet_of_ne hn).mpr z2))

private theorem cast_aeval (P : ℚ[X]) (z : ℝ) :
    (aeval z P:ℂ) = aeval (z:ℂ) P := by
  exact aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) z P |>.symm

private theorem conj_aeval (P : ℚ[X]) (z : ℂ) : conj (aeval z P) = aeval (conj z) P := by
  let τ : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  exact (aeval_algHom_apply τ z P).symm

theorem real_as_imaginary {cs : List ℚ} (m : ℝ) :
    aeval m (coefficientPolynomial cs)=0 →
      aeval (imaginaryValue m) (coefficientPolynomial (rotationNorm (-(1/2)) cs))=0 := by
  intro hz
  rw [rotationNorm_eval]
  have he : ((-(1/2):ℚ):ℂ)*Complex.I*imaginaryValue m=m := by
    simp [imaginaryValue]; ring_nf; simp [Complex.I_sq]
  rw [he,←cast_aeval,hz,Complex.ofReal_zero,zero_mul]

theorem imaginary_as_real {cs : List ℚ} (m : ℝ) :
    aeval m (coefficientPolynomial (rotationNorm 2 cs))=0 ↔ aeval (imaginaryValue m) (coefficientPolynomial cs)=0 := by
  rw [←Complex.ofReal_eq_zero,cast_aeval,rotationNorm_eval,mul_eq_zero]
  have eqi : ((2:ℚ):ℂ)*Complex.I*(m:ℂ)=imaginaryValue m := by simp [imaginaryValue]
  rw [eqi]
  have two : conj (2:ℂ) = 2 := by rw [←one_add_one_eq_two,map_add,map_one]
  have hc : conj (imaginaryValue m)= -(imaginaryValue m) := by simp [imaginaryValue,two]
  rw [←hc,←conj_aeval]
  constructor
  · rintro (e|e)
    · exact e
    · simpa using congrArg (fun z : ℂ => conj z) e
  · exact Or.inl

/-- Produce a certified isolating interval for a given rational imaginary-axis annihilator. -/
def imaginaryInterval (cs : List ℚ) (W : ℕ → ℚ×ℚ) (hn : coefficientPolynomial cs≠0)
    (valid : ∃ m : ℝ, Approximates W m ∧ aeval (imaginaryValue m) (coefficientPolynomial cs)=0) : ℚ×ℚ :=
  isolate (rotationNorm 2 cs) W (rotationNorm_ne_zero (by norm_num) hn) (by
    obtain ⟨m,hw,hm⟩ := valid; exact ⟨m,hw,(imaginary_as_real m).mpr hm⟩)

theorem imaginaryInterval_spec (cs : List ℚ) (W : ℕ → ℚ×ℚ) (hn : coefficientPolynomial cs≠0)
    (valid : ∃ m : ℝ, Approximates W m ∧ aeval (imaginaryValue m) (coefficientPolynomial cs)=0)
    {m : ℝ} (hw : Approximates W m) (hm : aeval (imaginaryValue m) (coefficientPolynomial cs)=0) :
    let I := imaginaryInterval cs W hn valid
    Grid.Isolates (coefficientPolynomial cs) m I.1 I.2 := by
  let I := imaginaryInterval cs W hn valid
  obtain ⟨hl,hu,hs⟩ := isolate_spec (rotationNorm 2 cs) W (rotationNorm_ne_zero (by norm_num) hn)
    (by obtain ⟨x,hx,he⟩ := valid; exact ⟨x,hx,(imaginary_as_real x).mpr he⟩) hw ((imaginary_as_real m).mpr hm)
  change (I.1:ℝ)<m at hl; change m<(I.2:ℝ) at hu
  have between {x} (hx : x ∈ Icc (I.1:ℝ) (I.2:ℝ)) (he : aeval (imaginaryValue x) (coefficientPolynomial cs)=0) :=
    hs x hx ((imaginary_as_real x).mpr he)
  refine ⟨by exact_mod_cast hl.trans hu, fun h => hl.ne (between ⟨le_rfl,(hl.trans hu).le⟩ h),
    fun h => hu.ne' (between ⟨(hl.trans hu).le,le_rfl⟩ h),fun x hx => ?_⟩
  exact ⟨fun h => between ⟨h.1.le,h.2.le⟩ hx,fun e => e ▸ ⟨hl,hu⟩⟩

end SinSum.RootInterval
