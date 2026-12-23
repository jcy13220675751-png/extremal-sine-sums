module

public import SinSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! Simultaneous approximation of a positive real tuple by a common dilation
of integer frequencies, uniform on one period of the integer competitor. -/

noncomputable section
open Set
open scoped BigOperators

namespace SinSum

theorem sin_dist_bound (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x-y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  calc
    |(2:ℝ)| * |Real.sin ((x-y)/2)| * |Real.cos ((x+y)/2)|
        ≤ (2 * |(x-y)/2|) * 1 := by
          rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by rw [abs_div]; norm_num; ring

theorem integer_period_representative {n : ℕ} (a : Fin n → ℕ) (x : ℝ) :
    ∃ y ∈ Icc 0 (2*Real.pi), wave (ofNat a) x = wave (ofNat a) y := by
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  let k : ℤ := ⌊x/p⌋
  let y := Int.fract (x/p)*p
  have hx : x = y + (k:ℝ)*p := by
    dsimp [y,k]
    rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hp.ne']
  refine ⟨y, ⟨mul_nonneg (Int.fract_nonneg _) hp.le, ?_⟩, ?_⟩
  · exact (mul_le_of_le_one_left hp.le (Int.fract_lt_one _).le)
  · unfold wave
    apply Finset.sum_congr rfl
    intro i _
    have hh : ofNat a i * x = ofNat a i * y + ((a i : ℤ)*k : ℤ) * (2*Real.pi) := by
      rw [hx]
      simp only [ofNat, Int.cast_mul, Int.cast_natCast, p]
      ring
    rw [hh, Real.sin_add_int_mul_two_pi]

theorem integer_peak_attained {n : ℕ} (a : Fin n → ℕ) :
    ∃ x ∈ Icc 0 (2*Real.pi), wave (ofNat a) x = peak (ofNat a) := by
  have hcont : Continuous (wave (ofNat a)) := by unfold wave; fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0:ℝ) ≤ 2*Real.pi)) hcont.continuousOn
  refine ⟨x,hx,le_antisymm (wave_le_peak _ _) (peak_le_iff.mpr ?_)⟩
  intro t
  obtain ⟨y,hy,e⟩ := integer_period_representative a t
  rw [e]
  exact hm hy

/-- Simultaneously approximate the coordinates of a positive dilation by integers. -/
theorem simultaneous_round {n : ℕ} (v : Fin n → ℝ) (K : ℕ) (hK : 0 < K) :
    ∃ t : ℝ, 1 ≤ t ∧ ∃ b : Fin n → ℤ, ∀ i, |t*v i - b i| < 1/(K:ℝ) := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  let u (s : ℕ) (i : Fin n) : ℝ := Int.fract ((s:ℝ)*v i)
  let cell (s : ℕ) (i : Fin n) : Fin K :=
    ⟨⌊(K:ℝ)*u s i⌋₊, (Nat.floor_lt (mul_nonneg hk.le (Int.fract_nonneg _))).mpr
      (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((s:ℝ)*v i)) hk)⟩
  obtain ⟨s,t,hst,heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := cell) (fun _ => Set.mem_univ _)
  refine ⟨(t:ℝ)-s, ?_, fun i => ⌊(t:ℝ)*v i⌋ - ⌊(s:ℝ)*v i⌋, ?_⟩
  · have h : s+1 ≤ t := hst
    exact sub_le_sub_right (by exact_mod_cast h : (s:ℝ)+1 ≤ t) (s:ℝ) |> fun h' => by linarith
  · intro i
    have he : ⌊(K:ℝ)*u s i⌋₊ = ⌊(K:ℝ)*u t i⌋₊ := congrArg Fin.val (congrFun heq i)
    have hlo (j : ℕ) := Nat.floor_le (a := (K:ℝ)*u j i) (mul_nonneg hk.le (Int.fract_nonneg _))
    have hhi (j : ℕ) := Nat.lt_floor_add_one ((K:ℝ)*u j i)
    have hst' : (K:ℝ)*u s i < (K:ℝ)*u t i + 1 := by
      have h := hhi s; rw [he] at h; linarith [hlo t]
    have hts' : (K:ℝ)*u t i < (K:ℝ)*u s i + 1 := by
      have h := hhi t; rw [← he] at h; linarith [hlo s]
    have ee : ((t:ℝ)-s)*v i - ((⌊(t:ℝ)*v i⌋ - ⌊(s:ℝ)*v i⌋ : ℤ):ℝ) = u t i-u s i := by
      simp only [u, Int.fract, Int.cast_sub]
      ring
    rw [ee, abs_lt]
    constructor
    · have h : u s i-u t i < 1/(K:ℝ) := (lt_div_iff₀ hk).mpr (by nlinarith)
      linarith
    · exact (lt_div_iff₀ hk).mpr (by nlinarith)

/-- The real and positive-integer versions have the same infimum. -/
theorem real_eq_integer (n : ℕ) : M n = MI n := by
  refine le_antisymm (M_le_MI n) (le_M_iff.mpr ?_)
  intro a ha
  by_contra! hg
  let C := 1 + ∑ i, (a i)⁻¹
  have hC : ∀ i, 1 ≤ C*a i := by
    intro i
    have hb : (a i)⁻¹ ≤ ∑ j, (a j)⁻¹ := Finset.single_le_sum
      (fun j _ => (inv_nonneg.mpr (ha j).le)) (Finset.mem_univ i)
    have hm := mul_le_mul_of_nonneg_right hb (ha i).le
    rw [inv_mul_cancel₀ (ha i).ne'] at hm
    dsimp [C]
    linarith [show 0 < a i from ha i, add_mul (1:ℝ) (∑ j, (a j)⁻¹) (a i)]
  obtain ⟨N,hN⟩ := exists_nat_gt (((n:ℝ)*(2*Real.pi))/(MI n-peak a)+1)
  have hgap : 0 < MI n - peak a := by linarith
  have hquot : 0 ≤ ((n:ℝ)*(2*Real.pi))/(MI n-peak a) := by positivity
  have hN1 : (1:ℝ) < N := by linarith
  have hNp : 0 < N := by exact_mod_cast (zero_lt_one.trans hN1 : (0:ℝ) < N)
  have hNr : (0:ℝ) < N := by positivity
  obtain ⟨t,ht,z,hz⟩ := simultaneous_round (fun i => C*a i) N hNp
  have hsmall : 1/(N:ℝ) < 1 := (div_lt_one hNr).mpr hN1
  have hzpos (i : Fin n) : 0 < z i := by
    have h := (abs_lt.mp (hz i)).2
    have ht' : 1 ≤ t*(C*a i) := one_le_mul_of_one_le_of_one_le ht (hC i)
    have : (0:ℝ) < z i := by linarith
    exact_mod_cast this
  let b : Fin n → ℕ := fun i => (z i).toNat
  have hb (i : Fin n) : 0 < b i := by
    have h := hzpos i
    dsimp [b]
    omega
  have he (i : Fin n) : ofNat b i = (z i : ℝ) := by
    dsimp [ofNat,b]; exact_mod_cast Int.toNat_of_nonneg (hzpos i).le
  obtain ⟨x,hx,hmax⟩ := integer_peak_attained b
  have hcomp (i : Fin n) : Real.sin (ofNat b i*x) ≤
      Real.sin (a i*((t*C)*x)) + (1/(N:ℝ))*(2*Real.pi) := by
    have hh := sin_dist_bound (ofNat b i*x) (a i*((t*C)*x))
    have ee : ofNat b i*x-a i*((t*C)*x) = -((t*(C*a i)-(z i:ℝ))*x) := by rw [he]; ring
    rw [ee, abs_neg, abs_mul, abs_of_nonneg hx.1] at hh
    have hl := (le_abs_self (Real.sin (ofNat b i*x)-Real.sin (a i*((t*C)*x)))).trans hh
    have hu := mul_le_mul (hz i).le hx.2 hx.1 (by positivity : (0:ℝ) ≤ 1/(N:ℝ))
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcomp i)
  rw [Finset.sum_add_distrib] at hs
  change wave (ofNat b) x ≤ wave a ((t*C)*x) + _ at hs
  have hbnd := MI_le_peak hb
  rw [← hmax] at hbnd
  have hh := wave_le_peak a ((t*C)*x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hineq : (n:ℝ)*(2*Real.pi) < (MI n - peak a)*(N:ℝ) := by
    have := (div_lt_iff₀ hgap).mp (show ((n:ℝ)*(2*Real.pi))/(MI n-peak a) < N by linarith)
    linarith
  have hstrict : (n:ℝ)*(1/(N:ℝ)*(2*Real.pi)) < MI n-peak a := by
    calc
      _ = (n:ℝ)*(2*Real.pi)/N := by ring
      _ < _ := (div_lt_iff₀ hNr).mpr hineq
  linarith

end SinSum
