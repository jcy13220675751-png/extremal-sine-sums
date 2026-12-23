module

public import SinSum.DyadicCode
public import SinSum.Reduction
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace SinSum.Dyadic
open Set
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def coeff (k : ℕ) : ℤ := if k % 2 = 0 then 0 else (-1)^(k/2)

private theorem coeff_eq (k : ℕ) : iteratedDeriv k Real.sin 0 = (coeff k : ℝ) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp [coeff]
  · rw [Real.iteratedDeriv_odd_sin]; simp [coeff,show (2*m+1)/2=m by omega]

/-- The Taylor weights are tested in integer arithmetic, one odd coefficient at
a time, to keep the individual kernel reductions small. -/
private def weightOK (k : ℕ) (c : ℤ) : Bool :=
  decide (c * ((2*k+1).factorial : ℤ) * 512000000000^(2*k+1) =
    den * coeff (2*k+1) * 3141592654^(2*k+1))

private noncomputable def partialSum (j : ℤ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2*k), ((i.factorial : ℝ)⁻¹ *
    (3141592654*(j:ℝ)/512000000000)^i) * (coeff i : ℝ)

private theorem extend (j : ℤ) (k : ℕ) (c : ℤ) (h : weightOK k c = true) :
    partialSum j (k+1) = partialSum j k + (j:ℝ)^(2*k+1) * (c:ℝ)/(den:ℝ) := by
  have even : coeff (2*k) = 0 := by simp [coeff]
  unfold partialSum
  rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [even, Int.cast_zero, mul_zero, add_zero]
  congr 1
  unfold weightOK at h
  have hh := of_decide_eq_true h
  have he : (c:ℝ) * ((2*k+1).factorial : ℝ) * 512000000000^(2*k+1) =
      (den:ℝ) * (coeff (2*k+1):ℝ) * 3141592654^(2*k+1) := by exact_mod_cast hh
  have hd : (den:ℝ) ≠ 0 := by norm_num [den]
  have hf : ((2*k+1).factorial:ℝ) ≠ 0 := by positivity
  rw [div_pow, mul_pow]
  field_simp
  linear_combination -((j:ℝ)^(2*k+1)) * he

private theorem horner (j : ℤ) (k : ℕ) (c tail : ℤ) (h : weightOK k c = true) :
    partialSum j k + (j:ℝ)^(2*k+1) * ((c + j^2 * tail:ℤ):ℝ)/(den:ℝ) =
    partialSum j (k+1) + (j:ℝ)^(2*(k+1)+1) * (tail:ℝ)/(den:ℝ) := by
  rw [extend j k c h, show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
  push_cast
  ring

private theorem start_horner (j c : ℤ) :
    (j:ℝ) * (c:ℝ) / (den:ℝ) =
    partialSum j 0 + (j:ℝ)^(2*0+1) * (c:ℝ)/(den:ℝ) := by simp [partialSum]

private theorem numerator_eq (j : ℤ) (x : ℝ) (hx : x = 3141592654*j/512000000000) :
    (∑ k ∈ Finset.range 36, ((k.factorial : ℝ)⁻¹ * x^k) * (coeff k : ℝ)) =
    (num j : ℝ) / (den : ℝ) := by
  subst x
  change partialSum j 18 = _
  symm
  rw [num, Int.cast_mul, start_horner]
  iterate 17
    refine (horner j _ _ _ ?_).trans ?_
    decide +kernel
  exact (extend j 17 _ (by decide +kernel)).symm

theorem taylor_lower {j : ℤ} (hj : 0 ≤ j) (hj' : j < 1024) :
    (num j : ℝ)/(den : ℝ) - 1/10000000 ≤ Real.sin (2*Real.pi*j/1024) := by
  by_cases h0 : j = 0
  · subst j; norm_num [num,den]
  have jpos : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have jlt : (j:ℝ) < 1024 := by exact_mod_cast hj'
  let x : ℝ := 3141592654*j/512000000000
  have hx : 0 < x := by dsimp [x]; positivity
  have hx7 : x ≤ 7 := by dsimp [x]; linarith
  obtain ⟨t, _, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Real.sin) (n := 35)
    hx.ne Real.contDiff_sin.contDiffOn
  rw [uIcc_of_le hx.le, taylor_within_apply] at ht
  simp only [Real.iteratedDerivWithin_sin_Icc _ hx (Set.left_mem_Icc.mpr hx.le),
    coeff_eq, sub_zero, smul_eq_mul] at ht
  rw [numerator_eq j x rfl] at ht
  have hd := (abs_le.mp (Real.abs_iteratedDeriv_sin_le_one 36 t)).1
  have hp := pow_le_pow_left₀ hx.le hx7 36
  have herr := mul_le_mul_of_nonneg_right hd (pow_nonneg hx.le 36)
  norm_num [Nat.factorial] at ht hp herr
  have hpi : |x - 2*Real.pi*j/1024| ≤ 1/100000000 := by
    have h : |(3141592654:ℝ)/512000000000-2*Real.pi/1024| ≤ 1/102400000000 :=
      abs_le.mpr ⟨by linarith [Real.pi_lt_d20], by linarith [Real.pi_gt_d20]⟩
    calc |x-2*Real.pi*j/1024| = |(3141592654/512000000000-2*Real.pi/1024)*(j:ℝ)| := by
           congr 1; dsimp [x]; ring
         _ ≤ _ := by rw [abs_mul,abs_of_pos jpos]; nlinarith [mul_le_mul_of_nonneg_right h jpos.le]
  have hs := le_of_abs_le ((sin_dist_bound x (2*Real.pi*j/1024)).trans hpi)
  linarith

end SinSum.Dyadic
