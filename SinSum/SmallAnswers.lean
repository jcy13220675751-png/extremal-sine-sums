module

public import SinSum.OptimizerClassification
public import SinSum.FirstValues
public import SinSum.SmallRays
public import SinSum.SmallRootIdentities

@[expose] public section

/-! Immediately executable exact values and equality systems for two, three,
and four frequencies. Coefficients are listed in ascending powers. -/
open scoped Polynomial BigOperators
open Polynomial Set
namespace SinSum.SymbolicSolution
open Moments Mann RootInterval SmallRootIdentities

private theorem signed_unique (p : List ℚ) (l u : ℚ) (hs : signed p (l,u)=true) :
    InjOn (fun x : ℝ => aeval x (coefficientPolynomial p)) (Icc (l:ℝ) (u:ℝ)) := by
  let P := coefficientPolynomial p
  have bound (x : ℝ) (hx : x∈interior (Icc (l:ℝ) (u:ℝ))) :
      ((rangeValue l u (Coeffs.derivative p)).1:ℝ) ≤ deriv (fun t : ℝ => aeval t P) x ∧
      deriv (fun t : ℝ => aeval t P) x ≤ ((rangeValue l u (Coeffs.derivative p)).2:ℝ) := by
    rw [(range_cast _ _ _).1,(range_cast _ _ _).2,P.deriv_aeval,←Coeffs.derivative_spec]
    exact range_bounds _ _ _ _ (interior_subset hx)
  rcases of_decide_eq_true hs with hp|hn
  · have h : (0:ℝ)<((rangeValue l u (Coeffs.derivative p)).1:ℝ) := by exact_mod_cast hp
    exact (strictMonoOn_of_deriv_pos (convex_Icc ..) P.continuous_aeval.continuousOn
      (fun x hx => h.trans_le (bound x hx).1)).injOn
  · have h : ((rangeValue l u (Coeffs.derivative p)).2:ℝ)<0 := by exact_mod_cast hn
    exact (strictAntiOn_of_deriv_neg (convex_Icc ..) P.continuous_aeval.continuousOn
      (fun x hx => (bound x hx).2.trans_lt h)).injOn

private theorem fixed_result {n : ℕ} (b : Fin n→ℕ) (hp : ∀ i,0<b i) (hM : peak (ofNat b)=M n)
    (p : List ℚ) (l u : ℚ) (h0 : Coeffs.equal p []=false)
    (bounds : (l:ℝ)<M n ∧ M n<(u:ℝ)) (hr : aeval (M n) (coefficientPolynomial p)=0)
    (hs : signed p (l,u)=true) : (OptimizerSearch.Result.mk b p l u).correct := by
  have nz : coefficientPolynomial p≠0 := by
    intro he
    have eq := (Coeffs.equal_spec p []).mpr (show coefficientPolynomial p=coefficientPolynomial [] from he)
    simp [h0] at eq
  exact ⟨hp,hM,nz,bounds.1,bounds.2,hr,fun z hl hu hz =>
    signed_unique p l u hs ⟨hl,hu⟩ ⟨bounds.1.le,bounds.2.le⟩ (hz.trans hr.symm)⟩

def answerTwo : Answer 2 :=
  ⟨⟨![1,3],[-64,0,27],3/2,8/5⟩,[[![-3,1]],[![1,-3]]]⟩

theorem answerTwo_correct : answerTwo.correct := by
  have ha : Positive (ofNat (![1,3] : Fin 2→ℕ)) := by intro i; fin_cases i <;> norm_num [ofNat]
  have opt := (peak_eq_M_two_iff ha).mpr (Or.inl (by norm_num [ofNat]))
  have mpos : 0<M 2 := by rw [M_two]; positivity
  have sq : (M 2)^2=(64:ℝ)/27 := by
    rw [M_two,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · apply fixed_result _ (by intro i; fin_cases i <;> decide) opt _ _ _ (by decide +kernel) _ _ (by decide +kernel)
    · norm_num; constructor <;> nlinarith
    · simp [coefficientPolynomial]; nlinarith [sq]
  · intro a ha
    rw [peak_eq_M_two_iff ha]
    change _ ↔ accepted [[![-3,1]],[![1,-3]]] a
    simp [accepted,rowAt,Fin.sum_univ_two]
    constructor
    · rintro (h|h); left <;> linarith
      right; linarith
    · rintro (h|h); left <;> linarith
      right; linarith

def bThree : Fin 3→ℕ := ![1,3,7]
def bFour : Fin 4→ℕ := ![1,3,7,17]

private theorem three_eq : ofNat bThree = triple := by funext i; fin_cases i <;> norm_num [ofNat,bThree,triple]
private theorem four_eq : ofNat bFour = quadruple := by funext i; fin_cases i <;> norm_num [ofNat,bFour,quadruple]

def answerThree : Answer 3 :=
  ⟨⟨bThree,hThree,1947116658104/10^12,1947116658105/10^12⟩,SmallRays.systems bThree⟩

def answerFour : Answer 4 :=
  ⟨⟨bFour,hFour,2392265784414/10^12,2392265784415/10^12⟩,SmallRays.systems bFour⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem answerThree_correct : answerThree.correct := by
  constructor
  · apply fixed_result bThree (by intro i; fin_cases i <;> decide) (three_eq ▸ M_three.symm) _ _ _
      (by decide +kernel) _ hThree_root (by decide +kernel)
    simpa using M_three_decimal
  · intro a ha
    rw [peak_eq_M_three_iff ha]
    change _ ↔ accepted (SmallRays.systems bThree) a
    rw [SmallRays.systems_spec bThree rfl _ ha,←three_eq]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem answerFour_correct : answerFour.correct := by
  constructor
  · apply fixed_result bFour (by intro i; fin_cases i <;> decide) (four_eq ▸ M_four.symm) _ _ _
      (by decide +kernel) _ hFour_root (by decide +kernel)
    simpa using M_four_decimal
  · intro a ha
    rw [peak_eq_M_four_iff ha]
    change _ ↔ accepted (SmallRays.systems bFour) a
    rw [SmallRays.systems_spec bFour rfl _ ha]
    unfold QuadrupleShape
    rw [←four_eq]; rfl

end SinSum.SymbolicSolution
