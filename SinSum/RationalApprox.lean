module

public import SinSum.SharpMoment
public import SinSum.Construction
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace SinSum.Moments

/-- An explicit even-moment order for the factor bound 1+1/D. -/
def precisionOrder (n D : ℕ) := n*(4*n*D^2)

theorem precision_factor {n D : ℕ} (hn : 0 < n) (hD : 0 < D) :
    factor n (precisionOrder n D) ≤ 1 + 1/(D:ℝ) := by
  let m := 4*n*D^2
  let r := n*m
  have hm : 0 < m := by dsimp [m]; positivity
  have hr : 0 < 2*r := by dsimp [r]; positivity
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have bern := one_add_mul_le_pow (a := 1/(D:ℝ))
    ((by norm_num : -(2:ℝ) ≤ 0).trans (by positivity)) m
  have hbase : ((2*r+1:ℕ):ℝ) ≤ (1+1/(D:ℝ))^(2*m) := by
    have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 + (m:ℝ)*(1/(D:ℝ))) bern 2
    rw [← pow_mul] at hsq
    rw [Nat.mul_comm m 2] at hsq
    apply le_trans _ hsq
    dsimp [r,m]
    push_cast
    field_simp
    nlinarith only [sq_nonneg ((n:ℝ)*D),mul_nonneg (Nat.cast_nonneg n) hd.le]
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ((2*r+1:ℕ):ℝ)) hbase n
  rw [← pow_mul,show 2*m*n=2*r by dsimp [r]; ring] at hp
  have hroot := Real.rpow_le_rpow (by positivity : (0:ℝ)≤((2*r+1:ℕ):ℝ)^n) hp
    (show (0:ℝ) ≤ (((2*r:ℕ):ℝ)⁻¹) by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hr.ne',← Real.rpow_natCast_mul (by positivity)] at hroot
  simpa only [factor,div_eq_mul_inv,one_mul] using! hroot

/-- The numerator of a lower approximation to D*L obtained with integer powers alone. -/
def lowerNumerator (n r D : ℕ) : ℕ :=
  Nat.findGreatest (fun j : ℕ => (2*j)^(2*r) ≤ D^(2*r) * (minimumScore n r).toNat) (n*D)

theorem lowerNumerator_eq {n r D : ℕ} (hr : 0 < r) (hD : 0 < D) :
    lowerNumerator n r D = ⌊(D:ℝ)*L n r⌋₊ := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hs : 0 ≤ minimumScore n r := score_nonneg _ _
  have hsc : (0:ℝ) ≤ minimumScore n r := by exact_mod_cast hs
  have hL : 0 ≤ L n r := by rw [L_eq_integer_formula _ _ hr]; positivity
  have hnum : ((minimumScore n r).toNat : ℝ) = (minimumScore n r : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hs
  let P := fun j : ℕ => (2*j)^(2*r) ≤ D^(2*r) * (minimumScore n r).toNat
  have eqv (j : ℕ) : P j ↔ j ≤ ⌊(D:ℝ)*L n r⌋₊ := by
    rw [Nat.le_floor_iff (mul_nonneg hd.le hL),L_eq_integer_formula _ _ hr]
    have he : (((minimumScore n r:ℝ)^(((2*r:ℕ):ℝ)⁻¹))^(2*r)) = (minimumScore n r:ℝ) :=
      Real.rpow_inv_natCast_pow hsc (by omega)
    have hh : (2:ℝ)*j ≤ D*(minimumScore n r:ℝ)^(((2*r:ℕ):ℝ)⁻¹) ↔
        (2*(j:ℝ))^(2*r) ≤ ((D:ℝ)*(minimumScore n r:ℝ)^(((2*r:ℕ):ℝ)⁻¹))^(2*r) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).symm
    have eR : ((D:ℝ)*(minimumScore n r:ℝ)^(((2*r:ℕ):ℝ)⁻¹))^(2*r) =
        (D:ℝ)^(2*r)*((minimumScore n r).toNat:ℝ) := by rw [mul_pow,he,hnum]
    rw [eR] at hh
    constructor
    · intro h
      have h' := hh.mpr (by exact_mod_cast h)
      linarith
    · intro h
      have h' := hh.mp (by linarith)
      exact_mod_cast h'
  have hMn : M n ≤ n := (M_le_peak (a := fun _ : Fin n => 1) (fun _ => zero_lt_one)).trans (peak_le_count _)
  have hbound : ⌊(D:ℝ)*L n r⌋₊ ≤ n*D := by
    apply Nat.floor_le_of_le
    push_cast
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left ((sharp_enclosure n r hr).1.trans hMn) hd.le
  apply le_antisymm
  · apply (eqv _).mp
    exact Nat.findGreatest_spec (Nat.zero_le _) ((eqv 0).mpr (Nat.zero_le _))
  · exact Nat.le_findGreatest hbound ((eqv _).mpr le_rfl)

/-- Finite computation of an approximating rational number with dyadic error.
The explicit bounds target proof of computability rather than speed. -/
def rationalApprox (n k : ℕ) : ℚ :=
  let d := 2^(k+1)
  (lowerNumerator n (precisionOrder n (n*d)) d : ℚ) / d

theorem rationalApprox_spec {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (rationalApprox n k:ℝ) ≤ M n ∧ M n < (rationalApprox n k:ℝ) + 1/(2:ℝ)^k := by
  let d := 2^(k+1)
  let D := n*d
  let r := precisionOrder n D
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 0 < D := Nat.mul_pos hn hd
  have hr : 0 < r := by dsimp [r,precisionOrder]; positivity
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hL : 0 ≤ L n r := by rw [L_eq_integer_formula _ _ hr]; have := score_nonneg (boxFreq (winner n r)) r; unfold minimumScore; positivity
  have hval : (rationalApprox n k:ℝ) = (⌊(d:ℝ)*L n r⌋₊:ℝ)/d := by
    change (((lowerNumerator n r d:ℚ)/(d:ℚ):ℚ):ℝ) = _
    rw [Rat.cast_div, Rat.cast_natCast,Rat.cast_natCast]
    rw [lowerNumerator_eq hr hd]
  have hround := Nat.floor_le (mul_nonneg hdR.le hL)
  have hnext := Nat.lt_floor_add_one ((d:ℝ)*L n r)
  have herr := sharp_additive_error n r hr
  have hf : factor n r ≤ 1 + 1/(D:ℝ) := precision_factor hn hD
  have hacc : M n - L n r ≤ 1/(d:ℝ) := by
    calc _ ≤ (factor n r-1)*n := herr
         _ ≤ (1/(D:ℝ))*n := by apply mul_le_mul_of_nonneg_right _ hnR.le; linarith
         _ = _ := by dsimp [D]; push_cast; field_simp
  rw [hval]
  constructor
  · apply le_trans _ (sharp_enclosure n r hr).1
    apply (div_le_iff₀ hdR).mpr
    linarith only [hround]
  · have he : 2/(d:ℝ) = 1/(2:ℝ)^k := by dsimp [d]; push_cast; rw [pow_succ]; field_simp
    rw [← he,← add_div,(lt_div_iff₀ hdR)]
    have ha := (le_div_iff₀ hdR).mp hacc
    nlinarith only [ha,hnext]

end SinSum.Moments
