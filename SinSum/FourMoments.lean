module

public import SinSum.FourierAverages
public import SinSum.FourChecks

@[expose] public section

noncomputable section
namespace SinSum.FourMoments
open SinSum.FourFinite
open SinSum.ThreeMoments (character character_add_frequency expansion constTerm constTerm_nonpos)
open scoped BigOperators

private theorem dotR_add (a : Fin 4 → ℝ) (h g : Quad) :
    dotR a (h+g) = dotR a h + dotR a g := by simp [dotR,add_mul]; ring
private theorem dotR_neg (a : Fin 4 → ℝ) (h : Quad) :
    dotR a (-h) = -(dotR a h) := by simp [dotR]; ring

def phase (a : Fin 4 → ℝ) (x : ℝ) (h : Quad) := character (dotR a h) x

private theorem translate_eval (a : Fin 4 → ℝ) (x : ℝ) (h : Quad) (rs : Rows) :
    evalRows (phase a x) (translateRows h rs) = evalRows (phase a x) rs * phase a x h := by
  rw [eval_translateRows]
  simpa only [phase,dotR_add,character_add_frequency] using
    (eval_const_mul (phase a x) (phase a x h) rs)

private theorem phase_difference (u x : ℝ) :
    character u x - character (-u) x = 2*Complex.I*(Real.sin (u*x) : ℂ) := by
  unfold character
  rw [Complex.exp_mul_I,Complex.exp_mul_I,neg_mul,Complex.ofReal_neg,
    Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
  ring

private theorem axis_eval (a : Fin 4 → ℝ) (x : ℝ) (h : Quad) (rs : Rows) :
    evalRows (phase a x) (stepAxis h rs) =
      evalRows (phase a x) rs * (2*Complex.I*(Real.sin (dotR a h*x):ℂ)) := by
  rw [stepAxis,eval_mergeRows,eval_scaleRows,translate_eval,translate_eval]
  simp only [Int.cast_neg,Int.cast_one]
  rw [← phase_difference,phase,phase,dotR_neg]
  ring

private theorem walk_eval (a : Fin 4 → ℝ) (x : ℝ) (k : ℕ) :
    evalRows (phase a x) (walk k) = (2*Complex.I*(wave a x : ℂ)) ^ k := by
  induction k with
  | zero => simp [walk,evalRows,phase,dotR,ThreeMoments.character_zero]
  | succ k ih =>
    rw [walk_succ,eval_mergeRows,eval_mergeRows,eval_mergeRows]
    simp only [axis_eval,ih,pow_succ]
    simp [e1,e2,e3,e4,dotR,wave,Fin.sum_univ_succ]
    ring

private theorem expansion_eval (a : Fin 4 → ℝ) (x : ℝ) (rs : Rows) :
    expansion (dotR a) rs x = evalRows (phase a x) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rcases r with ⟨h,w⟩; exact congrArg (_ + ·) ih

theorem moment_pointwise (a : Fin 4 → ℝ) (x : ℝ) (j : ℕ) :
    expansion (dotR a) (momentRows (j+1)) x =
      ((25*(2*wave a x)^(2*(j+1)) - 576*(2*wave a x)^(2*j) : ℝ) : ℂ) := by
  rw [expansion_eval,momentRows,eval_mergeRows,eval_scaleRows,eval_scaleRows,
    Nat.add_sub_cancel,walk_eval,walk_eval]
  push_cast
  let V : ℂ := 2*(wave a x : ℂ)
  have hpow (k : ℕ) : (2*Complex.I*(wave a x:ℂ))^(2*k) = (-1:ℂ)^k * V^(2*k) := by
    rw [show 2*Complex.I*(wave a x:ℂ)=Complex.I*V by dsimp [V]; ring, mul_pow, pow_mul,Complex.I_sq]
  rw [hpow,hpow]
  have hh (k : ℕ) : (-1:ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  have hm : (-1:ℂ)^(j+1) * (-1)^j = -1 := by rw [pow_succ]; linear_combination -hh j
  change 25*(-1:ℂ)^(j+1)*((-1:ℂ)^(j+1)*V^(2*(j+1))) +
    576*(-1:ℂ)^(j+1)*((-1:ℂ)^j*V^(2*j)) = 25*V^(2*(j+1))-576*V^(2*j)
  linear_combination 25*V^(2*(j+1))*hh (j+1) + 576*V^(2*j)*hm

theorem moment_nonpos {a : Fin 4 → ℝ} (hm : peak a ≤ 12/5) (j : ℕ) :
    constTerm (dotR a) (momentRows (j+1)) ≤ 0 := by
  apply constTerm_nonpos
  intro x
  rw [moment_pointwise,Complex.ofReal_re]
  obtain ⟨lo,hi⟩ := abs_le.mp ((abs_wave_le_peak a x).trans hm)
  have hs : 25*(2*wave a x)^2 ≤ 576 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 12/5+wave a x by linarith)]
  have hh : 0 ≤ (2*wave a x)^(2*j) := by rw [pow_mul]; positivity
  rw [show 2*(j+1) = 2*j+2 by omega,pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right hs hh]

private theorem portion_const (a : Fin 4 → ℝ) (rs : Rows) :
    portion (fun h => decide (dotR a h = 0)) rs = constTerm (dotR a) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨g,w⟩
    change w*(if decide (dotR a g = 0) = true then 1 else 0) + _ = _
    change _ = (if dotR a g = 0 then w else 0) + constTerm (dotR a) rs
    by_cases hh : dotR a g = 0 <;> simp [hh,← ih,portion]

private theorem vec_zero {h : Quad} (hh : ∀ i, asVec h i = 0) : h = 0 := by
  exact Prod.ext (hh 0) (Prod.ext (hh 1) (Prod.ext (hh 2) (hh 3)))

private theorem dot_eq_sum (a : Fin 4 → ℝ) (h : Quad) :
    dotR a h = ∑ i, (asVec h i : ℝ)*a i := by
  simp [dotR,asVec,Fin.sum_univ_succ]; ring

private theorem orthogonal_nonnegative {a : Fin 4 → ℝ} (ha : Positive a) {h : Quad}
    (hh : dotR a h = 0) (hn : ∀ i, 0 ≤ asVec h i) : h = 0 := by
  rw [dot_eq_sum] at hh
  apply vec_zero
  intro i
  have he := Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
    mul_nonneg (show (0:ℝ) ≤ (asVec h j:ℝ) by exact_mod_cast hn j) (ha j).le) |>.mp hh i (Finset.mem_univ _)
  exact_mod_cast (mul_eq_zero.mp he).resolve_right (ha i).ne'

private theorem mixed_of_orthogonal {a : Fin 4 → ℝ} (ha : Positive a) {h : Quad}
    (hne : h ≠ 0) (hh : dotR a h = 0) : mixed h = true := by
  simp only [mixed,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · by_contra! hbad
    simp only [le_min_iff] at hbad
    apply hne (orthogonal_nonnegative ha hh _)
    intro i; fin_cases i <;> dsimp [asVec] <;> tauto
  · by_contra! hbad
    simp only [max_le_iff] at hbad
    apply hne (neg_eq_zero.mp (orthogonal_nonnegative ha (h := -h) (by rw [dotR_neg,hh,neg_zero]) _))
    intro i; fin_cases i <;> simp [asVec] <;> omega

private theorem dot_of_sameLine {a : Fin 4 → ℝ} {h g : Quad} (hne : h ≠ 0)
    (hh : dotR a h = 0) (he : sameLine h g = true) : dotR a g = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, asVec h i ≠ 0 := by by_contra! hn; exact hne (vec_zero hn)
  have hm (i j : Fin 4) : asVec h i * asVec g j = asVec g i * asVec h j := by
    simp only [sameLine,Bool.and_eq_true,beq_iff_eq] at he
    fin_cases i <;> fin_cases j <;> simp [asVec] <;> grind
  have hmul : (asVec h i : ℝ) * dotR a g = (asVec g i : ℝ) * dotR a h := by
    simp only [dot_eq_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,← mul_assoc,show (asVec h i:ℝ)*(asVec g j:ℝ) = (asVec g i:ℝ)*(asVec h j:ℝ)
        by exact_mod_cast hm i j]
  rw [hh,mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hi)

theorem first_relation {a : Fin 4 → ℝ} (ha : Positive a) (hm : peak a ≤ 12/5) :
    ∃ h ∈ negativeRows 3, dotR a h = 0 := by
  let p (h : Quad) := decide (dotR a h = 0)
  obtain ⟨r,hr,hp,hq,hw⟩ := negative_witness p (· == 0) (momentRows 3)
    (by
      intro g hg
      have hg0 : g = 0 := by simpa using hg
      subst g
      simp [p,dotR])
    (by rw [origin6]; decide) ((portion_const a _).trans_le (moment_nonpos hm 2))
  exact ⟨r.1,mem_negative hr hw (mixed_of_orthogonal ha (by simpa using hq) (of_decide_eq_true hp)),
    of_decide_eq_true hp⟩

theorem second_relation {a : Fin 4 → ℝ} (ha : Positive a) (hm : peak a ≤ 12/5) (h : Quad)
    (hne : h ≠ 0) (hh : dotR a h = 0) (hpos : 0 < portion (sameLine h) (momentRows (nextOrder h))) :
    ∃ g ∈ negativeRows (nextOrder h), dotR a g = 0 ∧ sameLine h g = false := by
  let p (g : Quad) := decide (dotR a g = 0)
  have hct : constTerm (dotR a) (momentRows (nextOrder h)) ≤ 0 := by
    unfold nextOrder; split
    · exact moment_nonpos hm 5
    · exact moment_nonpos hm 2
  obtain ⟨r,hr,hp,hq,hw⟩ := negative_witness p (sameLine h) (momentRows (nextOrder h))
    (fun g hl => decide_eq_true (dot_of_sameLine hne hh hl)) hpos ((portion_const a _).trans_le hct)
  have hnr : r.1 ≠ 0 := by intro hz; simp [sameLine,hz] at hq
  exact ⟨r.1,mem_negative hr hw (mixed_of_orthogonal ha hnr (of_decide_eq_true hp)),of_decide_eq_true hp,hq⟩

end SinSum.FourMoments
