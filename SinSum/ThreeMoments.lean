import SinSum.FourierAverages
import SinSum.Basic
import SinSum.ThreeFinite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace SinSum.ThreeMoments

/-- The first exceptional primitive triple already exceeds 2 at π/8. -/
theorem triple_125_exceeds :
    ∃ x : ℝ, 2 < Real.sin x + Real.sin (2*x) + Real.sin (5*x) := by
  let x := Real.pi/8
  have hdouble : 2*x = Real.pi/4 := by dsimp [x]; ring
  have hfifth : 5*x = x + Real.pi/2 := by dsimp [x]; ring
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [x]; positivity) (by dsimp [x]; linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have hroot : (7 : ℝ)/5 < Real.sqrt 2 := by
    calc (7 : ℝ)/5 = Real.sqrt (((7 : ℝ)/5)^2) := (Real.sqrt_sq (by norm_num)).symm
         _ < _ := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hp := Real.sin_two_mul x
  rw [hdouble, Real.sin_pi_div_four] at hp
  have hsum : (13 : ℝ)/10 < Real.sin x + Real.cos x := by
    by_contra! hn
    nlinarith [Real.sin_sq_add_cos_sq x,
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 13/10 + (Real.sin x + Real.cos x) by linarith)]
  refine ⟨x, ?_⟩
  rw [hdouble, hfifth, Real.sin_add_pi_div_two, Real.sin_pi_div_four]
  linarith

/-- The second exceptional primitive triple exceeds 2 at π/16. -/
theorem triple_179_exceeds :
    ∃ x : ℝ, 2 < Real.sin x + Real.sin (7*x) + Real.sin (9*x) := by
  let x := Real.pi/16
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [x]; positivity) (by dsimp [x]; linarith [Real.pi_pos])
  have hsmall : Real.sin x ≤ 1/2 := by
    rw [← Real.sin_pi_div_six]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    all_goals dsimp [x]; linarith [Real.pi_pos]
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  refine ⟨x, ?_⟩
  rw [show 7*x = Real.pi/2-x by dsimp [x]; ring,
    show 9*x = x+Real.pi/2 by dsimp [x]; ring, Real.sin_pi_div_two_sub,
    Real.sin_add_pi_div_two]
  by_contra! hn
  nlinarith [Real.sin_sq_add_cos_sq x,
    mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2 - Real.sin x + 2 * Real.cos x by linarith),
    mul_pos hs (show 0 < 4 - 5 * Real.sin x by linarith)]

open SinSum.ThreeFinite

def dotR (a : Fin 3 → ℝ) (h : Triple) : ℝ :=
  h.1 * a 0 + h.2.1 * a 1 + h.2.2 * a 2

theorem dotR_add (a : Fin 3 → ℝ) (g h : Triple) :
    dotR a (g+h) = dotR a g + dotR a h := by
  simp [dotR, add_mul]; ring

theorem dotR_neg (a : Fin 3 → ℝ) (h : Triple) : dotR a (-h) = - dotR a h := by
  simp [dotR]; ring

private def phase (a : Fin 3 → ℝ) (x : ℝ) (h : Triple) := character (dotR a h) x

private theorem phase_translate (a : Fin 3 → ℝ) (x : ℝ) (h : Triple) (rs : Rows) :
    evalRows (phase a x) (translateRows h rs) = evalRows (phase a x) rs * phase a x h := by
  rw [eval_translateRows]
  simpa only [phase, dotR_add, character_add_frequency] using
    (eval_const_mul (phase a x) (phase a x h) rs)

private theorem phase_difference (u x : ℝ) :
    character u x - character (-u) x = 2 * Complex.I * (Real.sin (u*x) : ℂ) := by
  unfold character
  rw [Complex.exp_mul_I, Complex.exp_mul_I, neg_mul, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

private theorem step_evaluation (a : Fin 3 → ℝ) (x : ℝ) (h : Triple) (rs : Rows) :
    evalRows (phase a x) (stepAxis h rs) =
      evalRows (phase a x) rs * (2 * Complex.I * (Real.sin (dotR a h*x) : ℂ)) := by
  rw [stepAxis, eval_mergeRows, eval_scaleRows, phase_translate, phase_translate]
  simp only [Int.cast_neg, Int.cast_one]
  rw [← phase_difference, phase, phase, dotR_neg]
  ring

theorem walk_evaluation (a : Fin 3 → ℝ) (x : ℝ) (k : ℕ) :
    evalRows (phase a x) (walk k) = (2 * Complex.I * (wave a x : ℂ)) ^ k := by
  induction k with
  | zero => simp [walk, evalRows, phase, dotR]
  | succ k ih =>
    rw [walk_succ, eval_mergeRows, eval_mergeRows, step_evaluation, step_evaluation,
      step_evaluation, ih, pow_succ]
    simp [e1, e2, e3, dotR, wave, Fin.sum_univ_three]
    ring

private theorem expansion_eq_eval (a : Fin 3 → ℝ) (x : ℝ) (rows : Rows) :
    expansion (dotR a) rows x = evalRows (phase a x) rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rcases r with ⟨h,w⟩; exact congrArg (_+·) ih

theorem moment10_pointwise (a : Fin 3 → ℝ) (x : ℝ) :
    expansion (dotR a) momentRows10 x =
      (((2 * wave a x)^10 - 16*(2 * wave a x)^8 : ℝ) : ℂ) := by
  rw [expansion_eq_eval, momentRows10, eval_mergeRows, eval_scaleRows, eval_scaleRows,
    walk_evaluation, walk_evaluation]
  push_cast
  simp only [mul_pow]
  have h8 : Complex.I ^ 8 = 1 := by
    rw [show (8 : ℕ) = 2*4 by decide, pow_mul, Complex.I_sq]; norm_num
  have h10 : Complex.I ^ 10 = -1 := by
    rw [show (10 : ℕ) = 2*5 by decide, pow_mul, Complex.I_sq]; norm_num
  rw [h8, h10]
  ring

theorem moment10_nonpos {a : Fin 3 → ℝ} (ha : peak a ≤ 2) :
    constTerm (dotR a) momentRows10 ≤ 0 := by
  apply constTerm_nonpos
  intro x
  rw [moment10_pointwise, Complex.ofReal_re]
  have habs := (abs_wave_le_peak a x).trans ha
  obtain ⟨lo, hi⟩ := abs_le.mp habs
  have hs : 0 ≤ (2 - wave a x)*(2 + wave a x) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [mul_nonneg hs (show 0 ≤ 1024 * (wave a x)^8 by positivity)]

theorem portion_eq_constTerm (a : Fin 3 → ℝ) (rs : Rows) :
    portion (fun h => decide (dotR a h = 0)) rs = constTerm (dotR a) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨g,w⟩
    change w * (if decide (dotR a g = 0) = true then 1 else 0) + _ = _
    change _ = (if dotR a g = 0 then w else 0) + constTerm (dotR a) rs
    by_cases hh : dotR a g = 0 <;> simp [hh, ← ih, portion]

private theorem dot_nonneg_zero {a : Fin 3 → ℝ} (ha : Positive a) {h : Triple}
    (hz : dotR a h = 0) (h0 : 0 ≤ h.1) (h1 : 0 ≤ h.2.1) (h2 : 0 ≤ h.2.2) : h = 0 := by
  have n0 : 0 ≤ (h.1 : ℝ) * a 0 := mul_nonneg (by exact_mod_cast h0) (ha 0).le
  have n1 : 0 ≤ (h.2.1 : ℝ) * a 1 := mul_nonneg (by exact_mod_cast h1) (ha 1).le
  have n2 : 0 ≤ (h.2.2 : ℝ) * a 2 := mul_nonneg (by exact_mod_cast h2) (ha 2).le
  unfold dotR at hz
  have z0 : (h.1 : ℝ) = 0 := (mul_eq_zero.mp (show (h.1 : ℝ)*a 0 = 0 by linarith)).resolve_right (ha 0).ne'
  have z1 : (h.2.1 : ℝ) = 0 := (mul_eq_zero.mp (show (h.2.1 : ℝ)*a 1 = 0 by linarith)).resolve_right (ha 1).ne'
  have z2 : (h.2.2 : ℝ) = 0 := (mul_eq_zero.mp (show (h.2.2 : ℝ)*a 2 = 0 by linarith)).resolve_right (ha 2).ne'
  apply Prod.ext (by exact_mod_cast z0)
  exact Prod.ext (by exact_mod_cast z1) (by exact_mod_cast z2)

theorem mixed_of_orthogonal {a : Fin 3 → ℝ} (ha : Positive a) {h : Triple}
    (hne : h ≠ 0) (hz : dotR a h = 0) : mixed h = true := by
  simp only [mixed, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · by_contra! hn
    obtain ⟨h0,h1,h2⟩ := (le_min_iff.mp hn).imp_right le_min_iff.mp
    exact hne (dot_nonneg_zero ha hz h0 h1 h2)
  · by_contra! hn
    obtain ⟨h0,h1,h2⟩ := (max_le_iff.mp hn).imp_right max_le_iff.mp
    have z : -h = 0 := dot_nonneg_zero ha (by rw [dotR_neg, hz, neg_zero])
      (by change 0 ≤ -h.1; omega) (by change 0 ≤ -h.2.1; omega) (by change 0 ≤ -h.2.2; omega)
    exact hne (neg_eq_zero.mp z)

private theorem cross_components {h g : Triple} (hcross : cross h g = 0) :
    (h.2.1:ℝ)*g.2.2 - h.2.2*g.2.1 = 0 ∧
    (h.2.2:ℝ)*g.1 - h.1*g.2.2 = 0 ∧
    (h.1:ℝ)*g.2.1 - h.2.1*g.1 = 0 := by
  have h0 := congrArg (fun t : Triple => t.1) hcross
  have h1 := congrArg (fun t : Triple => t.2.1) hcross
  have h2 := congrArg (fun t : Triple => t.2.2) hcross
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem dotR_of_sameLine {a : Fin 3 → ℝ} {h g : Triple}
    (hne : h ≠ 0) (hh : dotR a h = 0) (hl : sameLine h g = true) : dotR a g = 0 := by
  have hz : cross h g = 0 := by simpa [sameLine] using hl
  obtain ⟨hz0,hz1,hz2⟩ := cross_components hz
  unfold dotR at *
  by_cases h0 : h.1 = 0
  · by_cases h1 : h.2.1 = 0
    · have h2 : h.2.2 ≠ 0 := fun e => hne (Prod.ext h0 (Prod.ext h1 e))
      have h2r : (h.2.2:ℝ) ≠ 0 := by exact_mod_cast h2
      apply (mul_eq_zero.mp (show (h.2.2:ℝ) * _ = 0 from ?_)).resolve_left h2r
      linear_combination (g.2.2:ℝ) * hh + a 0 * hz1 - a 1 * hz0
    · have h1r : (h.2.1:ℝ) ≠ 0 := by exact_mod_cast h1
      apply (mul_eq_zero.mp (show (h.2.1:ℝ) * _ = 0 from ?_)).resolve_left h1r
      linear_combination (g.2.1:ℝ) * hh - a 0 * hz2 + a 2 * hz0
  · have h0r : (h.1:ℝ) ≠ 0 := by exact_mod_cast h0
    apply (mul_eq_zero.mp (show (h.1:ℝ) * _ = 0 from ?_)).resolve_left h0r
    linear_combination (g.1:ℝ) * hh + a 1 * hz2 - a 2 * hz1

/-- Two independent relations force a strictly positive real triple onto
    the rational line given by their cross product. -/
theorem cross_direction {a : Fin 3 → ℝ} (ha : Positive a) {h g : Triple}
    (hh : dotR a h = 0) (hg : dotR a g = 0) (hne : cross h g ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ a 0 = s*(cross h g).1 ∧
      a 1 = s*(cross h g).2.1 ∧ a 2 = s*(cross h g).2.2 := by
  have eq1 : ((cross h g).1:ℝ) * a 1 = ((cross h g).2.1:ℝ) * a 0 := by
    unfold cross; push_cast; unfold dotR at hh hg
    linear_combination (g.2.2:ℝ)*hh - (h.2.2:ℝ)*hg
  have eq2 : ((cross h g).1:ℝ) * a 2 = ((cross h g).2.2:ℝ) * a 0 := by
    unfold cross; push_cast; unfold dotR at hh hg
    linear_combination (h.2.1:ℝ)*hg - (g.2.1:ℝ)*hh
  have h0 : ((cross h g).1:ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at eq1 eq2
    have z1 := (mul_eq_zero.mp eq1.symm).resolve_right (ha 0).ne'
    have z2 := (mul_eq_zero.mp eq2.symm).resolve_right (ha 0).ne'
    exact hne (Prod.ext (by exact_mod_cast hz) (Prod.ext (by exact_mod_cast z1) (by exact_mod_cast z2)))
  refine ⟨a 0/((cross h g).1:ℝ), div_ne_zero (ha 0).ne' h0, ?_, ?_, ?_⟩
  · field_simp
  · field_simp; linarith
  · field_simp; linarith

theorem positive_direction {a : Fin 3 → ℝ} (ha : Positive a) {v : Triple} {s : ℝ}
    (h0 : a 0 = s*v.1) (h1 : a 1 = s*v.2.1) (h2 : a 2 = s*v.2.2) :
    let c := if v.1 < 0 then -v else v
    ∃ t : ℝ, 0 < t ∧ a 0 = t*c.1 ∧ a 1 = t*c.2.1 ∧ a 2 = t*c.2.2 := by
  have hprod : 0 < s*(v.1:ℝ) := h0 ▸ ha 0
  by_cases hv : v.1 < 0
  · have hvr : (v.1:ℝ) < 0 := by exact_mod_cast hv
    have hs' : s < 0 := (mul_pos_iff.mp hprod).resolve_left (fun h => (not_lt_of_gt hvr) h.2)
      |>.1
    refine ⟨-s, neg_pos.mpr hs', ?_, ?_, ?_⟩
    all_goals simp [hv, h0, h1, h2]
  · have hvr : 0 ≤ (v.1:ℝ) := by exact_mod_cast (le_of_not_gt hv)
    have hs' := ((mul_pos_iff.mp hprod).resolve_right (fun h => (not_lt_of_ge hvr) h.2)).1
    exact ⟨s, hs', by simpa [hv] using h0, by simpa [hv] using h1, by simpa [hv] using h2⟩

private theorem ct_of_direction {a : Fin 3 → ℝ} {v : Triple} {s : ℝ}
    (hs : s ≠ 0) (h0 : a 0 = s*v.1) (h1 : a 1 = s*v.2.1) (h2 : a 2 = s*v.2.2)
    (rows : Rows) : ct v rows = constTerm (dotR a) rows := by
  rw [← portion_eq_constTerm, ct]
  congr 1
  funext h
  have he : dotR a h = s * (dot h v : ℝ) := by
    simp only [dotR, h0, h1, h2, dot, Int.cast_add, Int.cast_mul]; ring
  by_cases hd : dot h v = 0
  · simp [hd, he]
  · have hdr : ((dot h v : ℤ):ℝ) ≠ 0 := by exact_mod_cast hd
    simp [hd, he, hs, hdr]

private theorem exclude_pattern {a : Fin 3 → ℝ} (ha : Positive a) (hm : peak a ≤ 2)
    {p q : ℝ} (h1 : a 1 = p * a 0) (h2 : a 2 = q * a 0)
    (bad : ∃ x : ℝ, 2 < Real.sin x + Real.sin (p*x) + Real.sin (q*x)) : False := by
  obtain ⟨z, hz⟩ := bad
  have he : a 0 * (z / a 0) = z := by field_simp [(ha 0).ne']
  have hle := (wave_le_peak a (z / a 0)).trans hm
  simp only [wave, Fin.sum_univ_three, h1, h2, mul_assoc, he] at hle
  linarith

private theorem sorted_direction {a : Fin 3 → ℝ} (ha : Positive a) (h01 : a 0 ≤ a 1)
    (h12 : a 1 ≤ a 2) {v : Triple} {s : ℝ} (hs : 0 < s) (h0 : a 0 = s*v.1)
    (h1 : a 1 = s*v.2.1) (h2 : a 2 = s*v.2.2) :
    0 < v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ v.2.2 := by
  have hp := ha 0
  rw [h0] at hp h01
  rw [h1] at h01 h12
  rw [h2] at h12
  exact ⟨by exact_mod_cast (pos_of_mul_pos_right hp hs.le),
    by exact_mod_cast ((mul_le_mul_iff_right₀ hs).mp h01),
    by exact_mod_cast ((mul_le_mul_iff_right₀ hs).mp h12)⟩

private theorem ratios_of_exception {a : Fin 3 → ℝ} (ha : Positive a) (hm : peak a ≤ 2)
    {v : Triple} {s : ℝ} (h0 : a 0 = s*v.1) (h1 : a 1 = s*v.2.1) (h2 : a 2 = s*v.2.2)
    (he : (v.2.1 = 2*v.1 ∧ v.2.2 = 5*v.1) ∨
      (v.2.1 = 3*v.1 ∧ v.2.2 = 7*v.1) ∨ (v.2.1 = 7*v.1 ∧ v.2.2 = 9*v.1)) :
    a 1 = 3 * a 0 ∧ a 2 = 7 * a 0 := by
  rcases he with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exfalso
    apply exclude_pattern ha hm (p := 2) (q := 5) _ _ triple_125_exceeds
    · rw [h0,h1,hp]; push_cast; ring
    · rw [h0,h2,hq]; push_cast; ring

  · constructor
    · rw [h0,h1,hp]; push_cast; ring
    · rw [h0,h2,hq]; push_cast; ring
  · exfalso
    apply exclude_pattern ha hm (p := 7) (q := 9) _ _ triple_179_exceeds
    · rw [h0,h1,hp]; push_cast; ring
    · rw [h0,h2,hq]; push_cast; ring

private theorem nonzero_of_negative {h : Triple} (hh : h ∈ negativeRows) : h ≠ 0 := by
  intro hz
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hh
  have hb := (List.mem_filter.mp hr).2
  change (decide (r.2 < 0) && mixed r.1) = true at hb
  simp only [Bool.and_eq_true] at hb
  have hm := hb.2
  rw [he, hz] at hm
  exact (by decide : mixed 0 ≠ true) hm

/-- Transfer the rank and finite-direction tests to arbitrary real tuples. -/
theorem three_sorted_ratios_from_checks {a : Fin 3 → ℝ} (ha : Positive a)
    (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2) (hm : peak a ≤ 2)
    (pairCheck : ∀ (p : Triple → Bool), p 0 = true →
      (∀ h, p h = true → h ≠ 0 → mixed h = true) →
      (∀ h ∈ negativeRows, p h = true → ∀ g, sameLine h g = true → p g = true) →
      portion p momentRows10 ≤ 0 →
      ∃ h ∈ negativeRows, ∃ g ∈ negativeRows,
        p h = true ∧ p g = true ∧ sameLine h g = false)
    (rayCheck : ∀ h ∈ negativeRows, ∀ g ∈ negativeRows,
      let w := cross h g
      let v := if w.1 < 0 then -w else w
      (0 < v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ v.2.2) →
      ct v momentRows10 ≤ 0 →
      (v.2.1 = 2*v.1 ∧ v.2.2 = 5*v.1) ∨
      (v.2.1 = 3*v.1 ∧ v.2.2 = 7*v.1) ∨ (v.2.1 = 7*v.1 ∧ v.2.2 = 9*v.1)) :
    a 1 = 3 * a 0 ∧ a 2 = 7 * a 0 := by
  let p := fun h : Triple => decide (dotR a h = 0)
  have p0 : p 0 = true := by simp [p, dotR]
  have pmix (h : Triple) (ph : p h = true) (hn : h ≠ 0) : mixed h = true :=
    mixed_of_orthogonal ha hn (of_decide_eq_true ph)
  have pline (h : Triple) (hh : h ∈ negativeRows) (ph : p h = true)
      (g : Triple) (he : sameLine h g = true) : p g = true :=
    decide_eq_true (dotR_of_sameLine (nonzero_of_negative hh) (of_decide_eq_true ph) he)
  have hct : portion p momentRows10 ≤ 0 :=
    (portion_eq_constTerm a momentRows10).trans_le (moment10_nonpos hm)
  obtain ⟨h, hh, g, hg, ph, pg, hne⟩ := pairCheck p p0 pmix pline hct
  have hcross : cross h g ≠ 0 := by simpa only [sameLine, beq_eq_false_iff_ne] using hne
  obtain ⟨s, _, v0, v1, v2⟩ := cross_direction ha (of_decide_eq_true ph) (of_decide_eq_true pg) hcross
  obtain ⟨t, ht, e0, e1, e2⟩ := positive_direction ha v0 v1 v2
  exact ratios_of_exception ha hm e0 e1 e2 <| rayCheck h hh g hg
    (sorted_direction ha h01 h12 ht e0 e1 e2)
    ((ct_of_direction ht.ne' e0 e1 e2 momentRows10).trans_le (moment10_nonpos hm))

/-- The only sorted positive real triple with peak at most two is proportional
    to (1,3,7). The finite checks are applied to the actual orthogonality
    predicate for the given real input. -/
theorem three_sorted_ratios {a : Fin 3 → ℝ} (ha : Positive a)
    (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2) (hm : peak a ≤ 2) :
    a 1 = 3 * a 0 ∧ a 2 = 7 * a 0 := by
  apply three_sorted_ratios_from_checks ha h01 h12 hm negative_pair
  intro h hh g hg
  dsimp only
  intro hs hb
  have ho : orderedPositive (orientedCross h g) = true := by
    simpa only [orderedPositive, orientedCross, Bool.and_eq_true, decide_eq_true_eq,
      and_assoc] using hs
  have he := classify_pair hh hg ho hb
  simpa only [exceptional, orientedCross, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, or_assoc] using he

end SinSum.ThreeMoments
