module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Int.GCD
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Tactic

@[expose] public section

namespace SinSum

private theorem sqrt_three_lower : (5 : ℝ) / 3 < Real.sqrt 3 := by
  calc (5 : ℝ) / 3 = Real.sqrt (((5 : ℝ) / 3) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
       _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private theorem candidate_as_radical : 8 / (3 * Real.sqrt 3) = 8 * Real.sqrt 3 / 9 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  field_simp
  nlinarith

private theorem candidate_lt_eight_fifths : 8 / (3 * Real.sqrt 3) < (8 : ℝ) / 5 := by
  apply (div_lt_iff₀ (by positivity : 0 < 3 * Real.sqrt 3)).2
  linarith [sqrt_three_lower]

/-- The exact upper bound for frequencies 1 and 3, valid on the real line. -/
theorem twoFrequencyCandidate_bound (x : ℝ) :
    Real.sin x + Real.sin (3 * x) ≤ 8 / (3 * Real.sqrt 3) := by
  let s := Real.sqrt 3 / 3
  have hs : s ^ 2 = (1 : ℝ) / 3 := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsign : 0 ≤ Real.sin x + 2 * s := by
    dsimp [s]
    linarith [Real.neg_one_le_sin x, sqrt_three_lower]
  have hfactor :
      Real.sin x + (3 * Real.sin x - 4 * Real.sin x ^ 3) +
        4 * (Real.sin x - s) ^ 2 * (Real.sin x + 2 * s) = 8 * s / 3 := by
    linear_combination (8 * s - 12 * Real.sin x) * hs
  have hn : 0 ≤ 4 * (Real.sin x - s) ^ 2 * (Real.sin x + 2 * s) :=
    mul_nonneg (by positivity) hsign
  rw [Real.sin_three_mul, candidate_as_radical]
  calc Real.sin x + (3 * Real.sin x - 4 * Real.sin x ^ 3) ≤ 8 * s / 3 := by
          linarith only [hfactor, hn]
       _ = _ := by dsimp [s]; ring

/-- An explicit angle attaining the upper bound in the preceding theorem. -/
theorem twoFrequencyCandidate_attains :
    ∃ x : ℝ, Real.sin x + Real.sin (3 * x) = 8 / (3 * Real.sqrt 3) := by
  let s := Real.sqrt 3 / 3
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : s ^ 2 = (1 : ℝ) / 3 := by dsimp [s]; nlinarith
  have hlo : -1 ≤ s := by dsimp [s]; linarith [sqrt_three_lower]
  have hhi : s ≤ 1 := by
    dsimp [s]
    nlinarith [sq_nonneg (Real.sqrt 3 - 2)]
  refine ⟨Real.arcsin s, ?_⟩
  rw [Real.sin_three_mul, Real.sin_arcsin hlo hhi, candidate_as_radical]
  calc s + (3 * s - 4 * s ^ 3) = 8 * s / 3 := by linear_combination -4 * s * hs
       _ = _ := by dsimp [s]; ring

theorem twoFrequencyCandidate_isGreatest :
    IsGreatest (Set.range (fun x : ℝ => Real.sin x + Real.sin (3 * x)))
      (8 / (3 * Real.sqrt 3)) :=
  ⟨twoFrequencyCandidate_attains, by
    rintro _ ⟨x, rfl⟩
    exact twoFrequencyCandidate_bound x⟩

theorem twoFrequencyScaled_isGreatest (a : ℝ) (ha : 0 < a) :
    IsGreatest (Set.range (fun x : ℝ => Real.sin (a * x) + Real.sin ((3*a) * x)))
      (8 / (3 * Real.sqrt 3)) := by
  constructor
  · obtain ⟨x, hx⟩ := twoFrequencyCandidate_attains
    refine ⟨x / a, ?_⟩
    have hax : a * (x / a) = x := by field_simp [ne_of_gt ha]
    simpa [mul_assoc, hax] using hx
  · rintro _ ⟨x, rfl⟩
    simpa [mul_assoc] using twoFrequencyCandidate_bound (a*x)

private theorem sqrt_two_lower : (6 : ℝ) / 5 < Real.sqrt 2 := by
  calc (6 : ℝ) / 5 = Real.sqrt (((6 : ℝ) / 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
       _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- A quarter-turn grid gives a uniform strict gap as soon as the larger
    denominator of a reduced frequency ratio is at least four. -/
theorem twoFrequencyLargeDenominator (p q : ℕ) (hcop : p.Coprime q) (hq : 4 ≤ q) :
    ∃ x : ℝ, (8 : ℝ) / 5 < Real.sin (p * x) + Real.sin (q * x) := by
  let l : ℤ := ((q : ℤ) - p + 2) / 4
  let e : ℤ := (p : ℤ) - q + 4 * l
  let m := l * Nat.gcdA p q
  let k := -(l * Nat.gcdB p q)
  have hb := Nat.gcd_eq_gcd_ab p q
  rw [show p.gcd q = 1 from hcop] at hb
  have hcong : (p : ℤ) * (1 + 4 * m) = (q : ℤ) + e + 4 * q * k := by
    dsimp [m, e, k]
    push_cast at hb
    linear_combination -4 * l * hb
  have hreal :
      (p : ℝ) * (1 + 4 * (m : ℝ)) = (q : ℝ) + (e : ℝ) + 4 * q * (k : ℝ) := by
    exact_mod_cast hcong
  have he_lo : (-2 : ℤ) ≤ e := by dsimp [e, l]; omega
  have he_hi : e ≤ (2 : ℤ) := by dsimp [e, l]; omega
  have he : |(e : ℝ)| ≤ 2 := abs_le.mpr ⟨by exact_mod_cast he_lo, by exact_mod_cast he_hi⟩
  have hqr : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  let x := Real.pi * (1 + 4 * (m : ℝ)) / (2 * q)
  let delta := (e : ℝ) * Real.pi / (2 * q)
  have hxq : (q : ℝ) * x = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
    dsimp [x]
    field_simp [ne_of_gt hqp]
    ring
  have hxp : (p : ℝ) * x = (delta + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
    dsimp [x, delta]
    field_simp [ne_of_gt hqp]
    nlinarith only [hreal, congrArg (fun u : ℝ => u * Real.pi) hreal]
  have hd : |delta| ≤ Real.pi / 4 := by
    dsimp [delta]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * (q : ℝ))]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr he) Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr hqr) Real.pi_pos.le]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg delta)
    (show Real.pi / 4 ≤ Real.pi by linarith [Real.pi_pos]) hd
  rw [Real.cos_abs, Real.cos_pi_div_four] at hcos
  refine ⟨x, ?_⟩
  rw [hxp, hxq, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.sin_add_pi_div_two, Real.sin_pi_div_two]
  linarith [sqrt_two_lower]

/-- Every sorted, positive, reduced integer pair other than (1,3) has a
    value strictly larger than the optimal two-frequency peak. -/
theorem twoFrequencyPrimitive_strict (p q : ℕ) (hp : 0 < p) (hpq : p ≤ q)
    (hcop : p.Coprime q) (hne : ¬ (p = 1 ∧ q = 3)) :
    ∃ x : ℝ, 8 / (3 * Real.sqrt 3) < Real.sin (p * x) + Real.sin (q * x) := by
  by_cases hq : 4 ≤ q
  · obtain ⟨x, hx⟩ := twoFrequencyLargeDenominator p q hcop hq
    exact ⟨x, candidate_lt_eight_fifths.trans hx⟩
  have hsmall : q ≤ 3 := by omega
  have cases : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) := by
    have : p ≤ 3 := hpq.trans hsmall
    interval_cases q <;> interval_cases p <;> norm_num [Nat.Coprime] at *
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨Real.pi / 2, ?_⟩
    simp only [Nat.cast_one, one_mul, Real.sin_pi_div_two]
    linarith [candidate_lt_eight_fifths]
  · refine ⟨Real.pi / 4, ?_⟩
    push_cast
    rw [one_mul, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_four, Real.sin_pi_div_two]
    linarith [sqrt_two_lower, candidate_lt_eight_fifths]
  · refine ⟨Real.pi / 6, ?_⟩
    push_cast
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
      show 3 * (Real.pi / 6) = Real.pi / 2 by ring,
      Real.sin_pi_div_three, Real.sin_pi_div_two]
    linarith [sqrt_three_lower, candidate_lt_eight_fifths]

/-- An irrational ratio allows the first sine to approach one while the
    second sine is exactly one. -/
theorem twoFrequencyIrrational (a b t : ℝ) (hb : 0 < b) (hirr : Irrational (a / b))
    (ht : t < 2) : ∃ x : ℝ, t < Real.sin (a*x) + Real.sin (b*x) := by
  let r := a / b
  have hd : Dense (AddSubgroup.closure ({r, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa [r] using hirr)
  let U : Set ℝ := {z | t - 1 < Real.sin (2 * Real.pi * z + r * (Real.pi / 2))}
  have ho : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hu : U.Nonempty := by
    refine ⟨(1-r)/4, ?_⟩
    change t - 1 < Real.sin _
    rw [show 2 * Real.pi * ((1-r)/4) + r * (Real.pi/2) = Real.pi/2 by ring,
      Real.sin_pi_div_two]
    linarith
  obtain ⟨z, hz, hsin⟩ := hd.exists_mem_open ho hu
  obtain ⟨m, n, hm⟩ := AddSubgroup.mem_closure_pair.mp hz
  simp only [zsmul_eq_mul, mul_one] at hm
  let x := (Real.pi / 2 + (m : ℝ) * (2 * Real.pi)) / b
  have hbphase : b*x = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
    dsimp [x]
    field_simp [ne_of_gt hb]
  have haphase : 2 * Real.pi * z + r * (Real.pi/2) = a*x + (n : ℝ) * (2 * Real.pi) := by
    rw [← hm]
    dsimp [r, x]
    ring
  change t - 1 < Real.sin (2 * Real.pi * z + r * (Real.pi / 2)) at hsin
  rw [haphase, Real.sin_add_int_mul_two_pi] at hsin
  refine ⟨x, ?_⟩
  rw [hbphase, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  linarith

/-- Every nonoptimal sorted positive real pair strictly exceeds the
    candidate at some angle, even when the frequencies are incommensurable. -/
theorem twoFrequencyReal_strict (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hne : b ≠ 3 * a) :
    ∃ x : ℝ, 8 / (3 * Real.sqrt 3) < Real.sin (a*x) + Real.sin (b*x) := by
  have hb : 0 < b := ha.trans_le hab
  by_cases hi : Irrational (a / b)
  · exact twoFrequencyIrrational a b _ hb hi (by linarith [candidate_lt_eight_fifths])
  · obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = a / b := Classical.not_not.mp hi
    have hrpos' : 0 < (r : ℝ) := by rw [hr]; exact div_pos ha hb
    have hrpos : 0 < r := by exact_mod_cast hrpos'
    let p := r.num.natAbs
    let q := r.den
    have hq : 0 < q := r.pos
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hnum : (p : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hrpos).le
    have hnum' : (p : ℝ) = (r.num : ℝ) := by exact_mod_cast hnum
    have hrat : (p : ℝ) / q = a / b := by
      rw [← hr, Rat.cast_def, hnum']
    have hprod : (p : ℝ) * b = a * q := (div_eq_div_iff hqr.ne' hb.ne').1 hrat
    have hp : 0 < p := by
      have h : (0 : ℝ) < p := by
        rw [hnum']
        exact_mod_cast (Rat.num_pos.mpr hrpos)
      exact_mod_cast h
    have hpq : p ≤ q := by
      have hlt : (p : ℝ) / q ≤ 1 := by rw [hrat]; exact (div_le_one hb).2 hab
      have h : (p : ℝ) ≤ q := by simpa using (div_le_iff₀ hqr).1 hlt
      exact_mod_cast h
    have hne' : ¬ (p = 1 ∧ q = 3) := by
      rintro ⟨hp1, hq3⟩
      rw [hp1, hq3] at hprod
      norm_num at hprod
      exact hne (by linarith)
    obtain ⟨z, hz⟩ := twoFrequencyPrimitive_strict p q hp hpq r.reduced hne'
    refine ⟨(q : ℝ) * z / b, ?_⟩
    have ha' : a * (q * z / b) = p * z := by
      field_simp [hb.ne']
      linear_combination -z * hprod
    have hb' : b * (q * z / b) = q * z := by field_simp [hb.ne']
    rwa [ha', hb']

end SinSum
