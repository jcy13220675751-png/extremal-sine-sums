import SinSum.FractionReduction
import SinSum.SignSplit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A globally single-valued real lift of the squarefree polynomial on product projective lines. -/
noncomputable section
open scoped BigOperators
open MvPolynomial Set
namespace SinSum.Chart
variable {d : ℕ} {K : Type*} [Field K]

/-- Evaluation of the multihomogenization in the pairs of homogeneous coordinates (xᵢ,yᵢ). -/
def homValue (φ : K →+* ℝ) (P : MvPolynomial (Fin d) K) (x y : Fin d → ℝ) : ℝ :=
  ∑ m ∈ P.support, φ (P.coeff m) * ∏ i, x i ^ m i * y i ^ (P.degreeOf i-m i)

theorem homValue_chart (φ : K →+* ℝ) (P : MvPolynomial (Fin d) K) (x y : Fin d → ℝ)
    (hy : ∀ i, y i ≠ 0) :
    homValue φ P x y = (∏ i, y i ^ P.degreeOf i) * P.eval₂ φ (fun i => x i / y i) := by
  rw [homValue,MvPolynomial.eval₂_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have he : m i + (P.degreeOf i - m i) = P.degreeOf i :=
    Nat.add_sub_of_le (MvPolynomial.monomial_le_degreeOf i hm)
  rw [div_pow,←he,pow_add]
  simp only [Nat.add_sub_cancel_left]
  field_simp [hy i]

private theorem degree_mul {P Q : MvPolynomial (Fin d) K} (hP : P≠0) (hQ : Q≠0) (i : Fin d) :
    (P*Q).degreeOf i = P.degreeOf i + Q.degreeOf i := by
  cases d with
  | zero => exact i.elim0
  | succ d =>
    let e := Equiv.swap i (0 : Fin (d+1))
    let R := MvPolynomial.renameEquiv K e
    let F := MvPolynomial.finSuccEquiv K d
    have eqd (S : MvPolynomial (Fin (d+1)) K) : (F (R S)).natDegree = S.degreeOf i := by
      rw [MvPolynomial.natDegree_finSuccEquiv]
      have he := MvPolynomial.degreeOf_rename_of_injective (p := S) e.injective i
      simpa only [e,Equiv.swap_apply_left] using he
    rw [←eqd,←eqd,←eqd,map_mul,map_mul,Polynomial.natDegree_mul]
    · exact (map_ne_zero_iff F F.injective).mpr ((map_ne_zero_iff R R.injective).mpr hP)
    · exact (map_ne_zero_iff F F.injective).mpr ((map_ne_zero_iff R R.injective).mpr hQ)

theorem homValue_cont {X : Type*} [TopologicalSpace X] (φ : K →+* ℝ) (P : MvPolynomial (Fin d) K)
    (x y : X → Fin d → ℝ) (hx : ∀ i, Continuous (fun t => x t i))
    (hy : ∀ i, Continuous (fun t => y t i)) : Continuous (fun t => homValue φ P (x t) (y t)) := by
  unfold homValue
  exact continuous_finset_sum _ fun m _ => continuous_const.mul (continuous_finset_prod _ fun i _ =>
    ((hx i).pow _).mul ((hy i).pow _))

/-- Products homogenize multiplicatively, including at any collection of chart poles. -/
theorem homValue_mul (φ : K →+* ℝ) (P Q : MvPolynomial (Fin d) K) (x y : Fin d → ℝ) :
    homValue φ (P*Q) x y = homValue φ P x y * homValue φ Q x y := by
  classical
  by_cases hP : P=0
  · simp [hP,homValue]
  by_cases hQ : Q=0
  · simp [hQ,homValue]
  let Y (t : ℝ) (i : Fin d) := if y i = 0 then t else y i
  have cY i : Continuous (fun t => Y t i) := by
    by_cases h : y i=0 <;> simp [Y,h,continuous_const,continuous_id']
  have cp (S : MvPolynomial (Fin d) K) : Continuous (fun t => homValue φ S x (Y t)) :=
    homValue_cont φ S _ Y (fun _ => continuous_const) cY
  have heq : ∀ t : ℝ, t ≠ 0 → homValue φ (P*Q) x (Y t) = homValue φ P x (Y t) * homValue φ Q x (Y t) := by
    intro t ht
    have hy i : Y t i ≠ 0 := by by_cases h : y i = 0 <;> simp [Y,h,ht]
    rw [homValue_chart _ _ _ _ hy,homValue_chart _ _ _ _ hy,homValue_chart _ _ _ _ hy,
      MvPolynomial.eval₂_mul]
    simp_rw [degree_mul hP hQ,pow_add,Finset.prod_mul_distrib]
    ring
  have closed := isClosed_eq (cp (P*Q)) ((cp P).mul (cp Q))
  have hz : (0:ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by rw [closure_compl_singleton]; trivial
  have eqzero := closure_minimal (t := {t : ℝ | homValue φ (P*Q) x (Y t) =
    homValue φ P x (Y t) * homValue φ Q x (Y t)}) (fun t ht => heq t ht) closed hz
  have hy0 : Y 0 = y := by funext i; by_cases h : y i=0 <;> simp [Y,h]
  simpa only [Set.mem_setOf_eq,hy0] using eqzero


@[simp] theorem homValue_one (φ : K →+* ℝ) (x y : Fin d → ℝ) :
    homValue φ 1 x y = 1 := by
  classical
  have hs : (1 : MvPolynomial (Fin d) K).support = {0} := by
    change (MvPolynomial.monomial 0 (1:K) : MvPolynomial (Fin d) K).support = {0}
    rw [MvPolynomial.support_monomial,if_neg one_ne_zero]
  have hd (i : Fin d) : (1 : MvPolynomial (Fin d) K).degreeOf i = 0 := MvPolynomial.degreeOf_C 1 i
  simp [homValue,hs,hd]

theorem homValue_pow (φ : K →+* ℝ) (P : MvPolynomial (Fin d) K) (k : ℕ) (x y : Fin d → ℝ) :
    homValue φ (P^k) x y = (homValue φ P x y)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,homValue_mul,ih,pow_succ]

/-- The squarefree part has exactly the same zero locus, even at projective
chart poles where some denominator coordinates vanish. -/
theorem exists_squarefree_lift (P : MvPolynomial (Fin d) K) (hP : P≠0) :
    ∃ D : MvPolynomial (Fin d) K, Squarefree D ∧ D ∣ P ∧
      (∀ (φ : K →+* ℝ) (x y : Fin d → ℝ), homValue φ D x y=0 ↔ homValue φ P x y=0) := by
  obtain ⟨D,k,hs,hd,hk⟩ := exists_squarefree_dvd_pow_of_ne_zero hP
  refine ⟨D,hs,hd,fun φ x y => ?_⟩
  constructor
  · obtain ⟨A,hA⟩ := hd
    intro hz; rw [hA,homValue_mul,hz,zero_mul]
  · obtain ⟨A,hA⟩ := hk
    intro hz
    have ht : (homValue φ D x y)^k = 0 := by
      rw [← homValue_pow, hA, homValue_mul,hz,zero_mul]
    by_contra hn; exact pow_ne_zero k hn ht

/-- Periodic remaining squarefree value after lifting each half-angle to the double torus. -/
def circleLift (φ : K →+* ℝ) (P : MvPolynomial (Fin d) K) : C(UnitAddTorus (Fin d),ℝ) where
  toFun t := homValue φ P (fun i => ((AddCircle.toCircle (t i):Circle):ℂ).im)
    (fun i => ((AddCircle.toCircle (t i):Circle):ℂ).re)
  continuous_toFun := by
    apply homValue_cont
    · intro i
      exact Complex.continuous_im.comp (continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp (continuous_apply i)))
    · intro i
      exact Complex.continuous_re.comp (continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp (continuous_apply i)))

/-- If a nonnegative or nonpositive real lift vanishes, its derivative along
every real parameterized curve vanishes there. -/
theorem singular_of_single_sign {X : Type*} (g : X → ℝ)
    (h : (∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0)) (γ : ℝ → X) {t : ℝ} (hz : g (γ t)=0) :
    deriv (fun s => g (γ s)) t = 0 := by
  rcases h with hp|hn
  · apply IsLocalMin.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro y; change g (γ t) ≤ g (γ y); rw [hz]; exact hp (γ y)
  · apply IsLocalMax.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro y; change g (γ y) ≤ g (γ t); rw [hz]; exact hn (γ y)

end SinSum.Chart
