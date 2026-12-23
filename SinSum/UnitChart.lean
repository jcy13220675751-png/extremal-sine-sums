module

public import SinSum.ChartCritical
public import SinSum.MatrixModel

@[expose] public section

/-! Comparing the affine real chart, multiplicative phases, and the original torus wave. -/
open scoped BigOperators
open MvPolynomial
noncomputable section
namespace SinSum.Elimination

def halfChart (z : ℂ) : ℝ := z.im/(1+z.re)

theorem halfChart_complex {z : ℂ} (hu : ‖z‖=1) (hz : z≠ -1) :
    ((halfChart z : ℝ):ℂ) = -Complex.I*(z-1)/(z+1) := by
  have hsq := Complex.sq_norm z
  rw [hu,one_pow,Complex.normSq_apply] at hsq
  have hd : 1+z.re ≠ 0 := by
    intro e
    have hr : z.re = -1 := by linarith
    have hi : z.im=0 := by nlinarith [sq_nonneg z.im]
    exact hz (Complex.ext (by simpa using hr) (by simpa using hi))
  apply (eq_div_iff (by simpa [add_eq_zero_iff_eq_neg] using hz)).mpr
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;>
    unfold halfChart <;> field_simp [hd] <;> nlinarith

theorem complex_projection_of_single_sign {d : ℕ} {K : Type*} [Field K] [CharZero K]
    (φ : K →+* ℝ) (D : MvPolynomial (Fin (d+1)) K) (hD : Squarefree D)
    (h : (∀ θ, 0≤Chart.circleLift φ D θ) ∨ (∀ θ, Chart.circleLift φ D θ≤0)) :
    ∃ R : MvPolynomial (Fin d) ℂ, R≠0 ∧ ∀ x : ℝ, ∀ z : Fin d → ℂ,
      (∀ i, ‖z i‖=1) → (∀ i,z i ≠ -1) →
      D.eval₂ φ (Fin.cons x (fun i => halfChart (z i))) = 0 →
      MvPolynomial.eval (fun i => -Complex.I*(z i-1)/(z i+1)) R=0 := by
  obtain ⟨P,hP,he⟩ := Chart.single_sign_eliminant φ D hD h
  let ψ := Complex.ofRealHom.comp φ
  refine ⟨MvPolynomial.map ψ P,(map_ne_zero_iff _ (MvPolynomial.map_injective ψ ψ.injective)).mpr hP,?_⟩
  intro x z hN hz hzero
  have hbase := he _ _ hzero
  have e := congrArg Complex.ofRealHom hbase
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eq_eval_map, map_zero] at e
  have hpoint : (Complex.ofRealHom ∘ (fun i => halfChart (z i))) =
      fun i => -Complex.I*(z i-1)/(z i+1) := by
    funext i; exact halfChart_complex (hN _) (hz _)
  rw [hpoint] at e
  exact e

private theorem phase_zsmul (m : ℤ) (x : UnitAddCircle) :
    complexPhase (m • x) = complexPhase x^m := by
  have h := AddCircle.toCircle_addChar.map_zsmul_eq_zpow m x
  change AddCircle.toCircle (m • x) = AddCircle.toCircle x^m at h
  change (↑(AddCircle.toCircle (m • x)) : ℂ) = _
  rw [h]
  cases m <;> rfl

private theorem phase_add (x y : UnitAddCircle) : complexPhase (x+y) = complexPhase x*complexPhase y := by
  simp [complexPhase,AddCircle.toCircle_add]

private theorem phase_sum {d : ℕ} (g : Fin d → UnitAddCircle) :
    complexPhase (∑ i,g i) = ∏ i, complexPhase (g i) := by
  classical
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp [complexPhase]
  | insert a S h ih => rw [Finset.sum_insert h,Finset.prod_insert h,phase_add,ih]

def adaptedMatrix {n d : ℕ} (p : Fin n → ℕ) (v : Fin n → Fin d → ℤ) : IMat n (d+1) :=
  fun i => Fin.cons (p i:ℤ) (v i)

/-- The complex Laurent level used in the algebraic slice is the original sine
level multiplied by 2i, on every tuple of actual torus phases. -/
theorem sineLevel_torusWave {n d : ℕ} (p : Fin n → ℕ) (v : Fin n → Fin d → ℤ)
    (c : ℝ) (θ : Fin (d+1) → UnitAddCircle) :
    sineLevel p v (2*Complex.I*(c:ℂ)) (complexPhase (θ 0)) (fun i => complexPhase (θ i.succ)) =
      2*Complex.I*((torusWave (adaptedMatrix p v) θ:ℂ) - c) := by
  let a := adaptedMatrix p v
  let phase (i : Fin n) := ∑ j, a i j • θ j
  have hθ : torusWave a θ = ∑ i, (complexPhase (phase i)).im := rfl
  have hpos (i : Fin n) : complexPhase (phase i) =
      complexPhase (θ 0) ^ p i * ∏ j, complexPhase (θ j.succ)^v i j := by
    simp only [phase,Fin.sum_univ_succ,phase_add,phase_sum,phase_zsmul,a,adaptedMatrix,
      Fin.cons_zero,Fin.cons_succ,zpow_natCast]
  have hneg (i : Fin n) : (complexPhase (phase i))⁻¹ =
      complexPhase (θ 0)^(-(p i:ℤ)) * ∏ j, complexPhase (θ j.succ)^(-(v i j)) := by
    rw [hpos]
    simp [zpow_neg,Finset.prod_inv_distrib,mul_comm]
  have hterm (i : Fin n) : complexPhase (phase i) - (complexPhase (phase i))⁻¹ =
      2*Complex.I*((complexPhase (phase i)).im:ℂ) := by
    rw [show (complexPhase (phase i))⁻¹ = star (complexPhase (phase i)) from Circle.coe_inv_eq_conj _]
    rw [Complex.star_def,Complex.sub_conj]
    push_cast; ring
  rw [←show a=adaptedMatrix p v from rfl,hθ]
  simp only [sineLevel,← hpos,← hneg,hterm,Complex.ofReal_sum,mul_sub,Finset.mul_sum]

end SinSum.Elimination
