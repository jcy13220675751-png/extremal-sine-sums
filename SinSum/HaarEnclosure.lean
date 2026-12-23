module

public import SinSum.SharpMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! The Haar covering estimate, with independently variable mesh K and moment order 2r. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators

namespace SinSum.Moments

def bin (K : ℕ) (hK : 0 < K) (x : ℝ) : Fin K :=
  ⟨⌊(K:ℝ) * Int.fract x⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
    (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (show (0:ℝ)<K by exact_mod_cast hK))⟩

private theorem bin_close {K : ℕ} (hK : 0 < K) {x y : ℝ} (he : bin K hK x = bin K hK y) :
    |Int.fract x - Int.fract y| ≤ 1/(K:ℝ) := by
  have h := congrArg Fin.val he
  change ⌊(K:ℝ)*Int.fract x⌋₊ = ⌊(K:ℝ)*Int.fract y⌋₊ at h
  have hlo (t : ℝ) := Nat.floor_le (a := (K:ℝ)*Int.fract t)
      (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  have hhi (t : ℝ) := Nat.lt_floor_add_one ((K:ℝ)*Int.fract t)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hxy : (Int.fract x - Int.fract y) ≤ 1/(K:ℝ) := by
    apply (le_div_iff₀ hk).mpr
    have h' := hhi x
    rw [h] at h'
    nlinarith only [h',hlo y]
  have hyx : (Int.fract y - Int.fract x) ≤ 1/(K:ℝ) := by
    apply (le_div_iff₀ hk).mpr
    have h' := hhi y
    rw [← h] at h'
    nlinarith only [h',hlo x]
  exact abs_le.mpr ⟨by linarith,hxy⟩

private theorem same_cell_loss {n K : ℕ} (hK : 0 < K) (a : Fin n → ℕ) (p y z : ℝ)
    (same : ∀ i, bin K hK ((a i:ℝ)*y) = bin K hK ((a i:ℝ)*z)) :
    wave (ofNat a) (2*Real.pi*p) - wave (ofNat a) (2*Real.pi*(p-z+y)) ≤ 2*Real.pi*n/K := by
  have ht (i : Fin n) :
      Real.sin ((a i:ℝ)*(2*Real.pi*p)) - Real.sin ((a i:ℝ)*(2*Real.pi*(p-z+y))) ≤ 2*Real.pi/K := by
    let Y := (a i:ℝ)*y
    let Z := (a i:ℝ)*z
    let B := (a i:ℝ)*(2*Real.pi*p)
    have hd : |Int.fract Y - Int.fract Z| ≤ 1/(K:ℝ) := bin_close hK (same i)
    have he : (a i:ℝ)*(2*Real.pi*(p-z+y)) =
        (B+2*Real.pi*(Int.fract Y-Int.fract Z)) + ((⌊Y⌋-⌊Z⌋:ℤ):ℝ)*(2*Real.pi) := by
      simp only [B,Y,Z,Int.fract,Int.cast_sub]
      ring
    rw [he,Real.sin_add_int_mul_two_pi]
    change Real.sin B - _ ≤ _
    refine (le_abs_self _).trans ((sin_dist_bound _ _).trans ?_)
    rw [show B - (B+2*Real.pi*(Int.fract Y-Int.fract Z)) = -(2*Real.pi*(Int.fract Y-Int.fract Z)) by ring,
      abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*Real.pi)
  simp only [wave,ofNat,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans_eq ?_
  simp; ring

private theorem near_peak_mass {n K : ℕ} (hK : 0 < K) (a : Fin n → ℕ) :
    1 ≤ (K:ℝ)^n * (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      {t | peak (ofNat a) - 2*Real.pi*n/K ≤ ‖circleWave a t‖} := by
  classical
  let E := {t : UnitAddCircle | peak (ofNat a) - 2*Real.pi*n/K ≤ ‖circleWave a t‖}
  let μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)
  obtain ⟨x,_,hx⟩ := integer_peak_attained a
  let p := x/(2*Real.pi)
  have hp : 2*Real.pi*p = x := by dsimp [p]; field_simp
  let label (y : ℝ) := fun i : Fin n => bin K hK ((a i:ℝ)*y)
  let anchor (b : Fin n → Fin K) : ℝ := if h : ∃ y, label y = b then h.choose else 0
  have hanchor (y : ℝ) : label (anchor (label y)) = label y := by
    have hy : ∃ z, label z = label y := ⟨y,rfl⟩
    simpa only [anchor,dif_pos hy] using hy.choose_spec
  let shift (b : Fin n → Fin K) : UnitAddCircle := ((p-anchor b : ℝ):UnitAddCircle)
  let covers (b : Fin n → Fin K) := (fun t => shift b+t) ⁻¹' E
  have hc : (⋃ b, covers b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨y,_,rfl⟩ := AddCircle.eq_coe_Ico t
    refine Set.mem_iUnion.mpr ⟨label y,?_⟩
    change peak (ofNat a) - 2*Real.pi*n/K ≤ ‖circleWave a (shift (label y)+(y:UnitAddCircle))‖
    change _ ≤ ‖circleWave a (((p-anchor (label y):ℝ):UnitAddCircle)+(y:UnitAddCircle))‖
    rw [← AddCircle.coe_add,circleWave_coe,Complex.norm_real,Real.norm_eq_abs]
    have hd := same_cell_loss hK a p y (anchor (label y)) (fun i => congrFun (hanchor y).symm i)
    rw [hp,hx] at hd
    exact (by linarith : peak (ofNat a)-2*Real.pi*n/K ≤ wave (ofNat a) (2*Real.pi*(p-anchor (label y)+y))).trans (le_abs_self _)
  have hcov := measureReal_iUnion_fintype_le (μ := μ) covers
  rw [hc,show μ.real Set.univ = 1 by simp [Measure.real,μ]] at hcov
  have he (b) : μ.real (covers b) = μ.real E := by simp [Measure.real,covers,μ]
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow] using hcov

/-- Each integer-frequency wave obeys the Haar covering estimate, uniformly in its frequencies. -/
theorem peak_mesh_moment {n r K : ℕ} (hr : 0 < r) (hK : 0 < K) (a : Fin n → ℕ) :
    peak (ofNat a) ≤ 2*Real.pi*n/K + (K:ℝ)^((n:ℝ)/((2*r:ℕ):ℝ))*momentNorm a r := by
  let U := peak (ofNat a) - 2*Real.pi*n/K
  have hmn : 0 ≤ evenMoment a r := integral_nonneg (fun _ => by positivity)
  have hx : 0 ≤ momentNorm a r := Real.rpow_nonneg hmn _
  by_cases hU : 0 ≤ U
  · let E := {t : UnitAddCircle | U ≤ ‖circleWave a t‖}
    let μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)
    have hm : 1 ≤ (K:ℝ)^n * μ.real E := near_peak_mass hK a
    have hmeas : MeasurableSet E := isClosed_le continuous_const (circleWave a).continuous.norm |>.measurableSet
    have hi : Integrable (fun t => ‖circleWave a t‖^(2*r)) μ :=
      ((circleWave a).continuous.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlo : U^(2*r) * μ.real E ≤ evenMoment a r := by
      rw [mul_comm]
      exact (setIntegral_ge_of_const_le hmeas (measure_ne_top μ E) (fun t ht => pow_le_pow_left₀ hU ht _) hi.integrableOn).trans
        (setIntegral_le_integral hi (Eventually.of_forall fun _ => by positivity))
    have hpow : U^(2*r) ≤ (K:ℝ)^n * evenMoment a r := by
      calc
        _ ≤ U^(2*r)*((K:ℝ)^n*μ.real E) := le_mul_of_one_le_right (pow_nonneg hU _) hm
        _ = (K:ℝ)^n * (U^(2*r)*μ.real E) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    have he := Real.rpow_le_rpow (pow_nonneg hU _) hpow
      (show 0 ≤ (((2*r:ℕ):ℝ)⁻¹) by positivity)
    rw [Real.pow_rpow_inv_natCast hU (by omega),Real.mul_rpow (by positivity) hmn,
      ← Real.rpow_natCast_mul (by positivity)] at he
    change U ≤ (K:ℝ)^((n:ℝ)*(((2*r:ℕ):ℝ))⁻¹)*momentNorm a r at he
    rw [← div_eq_mul_inv] at he
    dsimp [U] at he
    linarith
  · have ht : 0 ≤ (K:ℝ)^((n:ℝ)/((2*r:ℕ):ℝ))*momentNorm a r := by positivity
    dsimp [U] at hU
    linarith

/-- The two-parameter enclosure at the original height n(2r)^(n−1). -/
theorem haar_enclosure (n r K : ℕ) (hr : 0 < r) (hK : 0 < K) :
    L n r ≤ M n ∧ M n ≤ 2*Real.pi*n/K + (K:ℝ)^((n:ℝ)/((2*r:ℕ):ℝ))*L n r := by
  refine ⟨(sharp_enclosure n r hr).1,?_⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (MomentBox n r)))
    Finset.univ_nonempty (fun a => momentNorm (boxFreq a) r)
  change L n r = momentNorm (boxFreq a) r at ha
  rw [ha]
  exact (M_le_peak (a := ofNat (boxFreq a)) (fun i => by dsimp [ofNat,boxFreq]; positivity)).trans
    (peak_mesh_moment hr hK _)

end SinSum.Moments
