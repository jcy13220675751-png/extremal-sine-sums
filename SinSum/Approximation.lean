module

public import SinSum.Reduction
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! A finite-grid formula for all n. The outer limit exhausts the frequencies;
the inner grid error is uniform for all tuples in the indicated finite box. -/

noncomputable section
open scoped BigOperators Topology
open Set Filter

namespace SinSum

abbrev Box (n B : ℕ) := Fin n → Fin (B+1)
def boxFreq {n B : ℕ} (a : Box n B) : Fin n → ℕ := fun i => (a i).val+1

def boxPeak (n B : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : Box n B => peak (ofNat (boxFreq a)))

theorem boxPeak_le {n B : ℕ} (a : Box n B) :
    boxPeak n B ≤ peak (ofNat (boxFreq a)) :=
  Finset.inf'_le _ (Finset.mem_univ a)

theorem boxPeak_antitone (n : ℕ) : Antitone (boxPeak n) := by
  intro A B hab
  apply Finset.le_inf'
  intro a _
  let b : Box n B := fun i => ⟨(a i).val, lt_of_lt_of_le (a i).isLt (by omega)⟩
  exact boxPeak_le b

theorem boxPeak_tendsto (n : ℕ) : Tendsto (boxPeak n) atTop (𝓝 (M n)) := by
  apply tendsto_atTop_isGLB (boxPeak_antitone n)
  constructor
  · rintro _ ⟨B, rfl⟩
    apply Finset.le_inf'
    intro a _
    exact M_le_peak (a := ofNat (boxFreq a)) (fun i => by dsimp [ofNat, boxFreq]; positivity)
  · intro r hr
    rw [real_eq_integer]
    apply le_MI_iff.mpr
    intro a ha
    let B := ∑ i, a i
    let b : Box n B := fun i => ⟨a i - 1, by
      have : a i ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
    have he : boxFreq b = a := by funext i; simp [boxFreq,b, Nat.sub_add_cancel (ha i)]
    exact (hr (mem_range_self B)).trans (he ▸ boxPeak_le b)

def gridAngle (H j : ℕ) : ℝ := (2*Real.pi)*(j:ℝ)/(H:ℝ)

def samplePeak {n : ℕ} (a : Fin n → ℕ) (H : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (H+1) => wave (ofNat a) (gridAngle H j.val))

theorem samplePeak_le {n : ℕ} (a : Fin n → ℕ) (H : ℕ) :
    samplePeak a H ≤ peak (ofNat a) :=
  Finset.sup'_le _ _ (fun _ _ => wave_le_peak _ _)

theorem peak_le_samplePeak {n : ℕ} (a : Fin n → ℕ) {H : ℕ} (hH : 0 < H) :
    peak (ofNat a) ≤ samplePeak a H + (∑ i, (a i : ℝ))*(2*Real.pi)/(H:ℝ) := by
  obtain ⟨x,hx,hm⟩ := integer_peak_attained a
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  let u := x*(H:ℝ)/p
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hx.1 hh.le) hp.le
  have hub : u ≤ H := (div_le_iff₀ hp).mpr (by nlinarith [mul_le_mul_of_nonneg_right hx.2 hh.le])
  let j : Fin (H+1) := ⟨⌊u⌋₊, by
    have q := Nat.floor_le hu
    have : ⌊u⌋₊ ≤ H := by exact_mod_cast q.trans hub
    omega⟩
  let y := gridAngle H j.val
  have hy : y ≤ x := by
    change p*(⌊u⌋₊ : ℝ)/H ≤ x
    apply (div_le_iff₀ hh).mpr
    have h := (le_div_iff₀ hp).mp (Nat.floor_le hu)
    linarith
  have hxy : x-y ≤ p/H := by
    change x-p*(⌊u⌋₊ : ℝ)/H ≤ p/H
    have q := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one u)
    apply (le_div_iff₀ hh).mpr
    rw [sub_mul, div_mul_cancel₀ _ hh.ne']
    nlinarith
  have hd (i : Fin n) : Real.sin (ofNat a i*x) ≤ Real.sin (ofNat a i*y)+(a i:ℝ)*(p/H) := by
    have h := sin_dist_bound (ofNat a i*x) (ofNat a i*y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ ofNat a i by simp [ofNat]),
      abs_of_nonneg (sub_nonneg.mpr hy)] at h
    have h' := (le_abs_self _).trans h
    have h'' := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg (a i) : (0:ℝ) ≤ a i)
    dsimp [ofNat] at h'
    change Real.sin ((a i:ℝ)*x) ≤ Real.sin ((a i:ℝ)*y) + (a i:ℝ)*(p/H)
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  have hl : wave (ofNat a) y ≤ samplePeak a H :=
    Finset.le_sup' (fun k : Fin (H+1) => wave (ofNat a) (gridAngle H k.val)) (Finset.mem_univ j)
  change wave (ofNat a) x ≤ wave (ofNat a) y + _ at hs
  rw [hm] at hs
  calc
    _ ≤ samplePeak a H + (∑ i, (a i:ℝ))*(p/H) := by linarith
    _ = _ := by dsimp [p]; ring

def gridValue (n B : ℕ) : ℝ := Finset.univ.inf' Finset.univ_nonempty
  (fun a : Box n B => samplePeak (boxFreq a) ((B+1)^2))

theorem gridValue_le_boxPeak (n B : ℕ) : gridValue n B ≤ boxPeak n B := by
  apply Finset.le_inf'
  intro a _
  exact (Finset.inf'_le (fun a : Box n B => samplePeak (boxFreq a) ((B+1)^2))
    (Finset.mem_univ a)).trans (samplePeak_le _ _)

theorem boxPeak_sub_le_gridValue (n B : ℕ) :
    boxPeak n B - ((n:ℝ)*(2*Real.pi))*(1/((B:ℝ)+1)) ≤ gridValue n B := by
  apply Finset.le_inf'
  intro a _
  have h := peak_le_samplePeak (boxFreq a) (H := (B+1)^2) (by positivity)
  have hi (i : Fin n) : (boxFreq a i : ℝ) ≤ (B:ℝ)+1 := by
    have hi := (a i).isLt
    dsimp [boxFreq]
    exact_mod_cast (show (a i).val+1 ≤ B+1 by omega)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at h
  have hpos : (0:ℝ) < B+1 := by positivity
  have he : ((∑ i, (boxFreq a i : ℝ))*(2*Real.pi))/((B:ℝ)+1)^2 ≤
      ((n:ℝ)*(2*Real.pi))*(1/((B:ℝ)+1)) := by
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hmul := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2*Real.pi)
    convert hmul using 1; field_simp
  linarith [boxPeak_le a]

/-- Each entry is a minimum and a maximum of two explicit finite arrays of sine
values at rational multiples of π. The limit equals the original real infimum. -/
theorem gridValue_tendsto (n : ℕ) : Tendsto (gridValue n) atTop (𝓝 (M n)) := by
  have he := tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    (a := (n:ℝ)*(2*Real.pi))
  have hl := (boxPeak_tendsto n).sub he
  simp only [mul_zero, sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl (boxPeak_tendsto n)
    (boxPeak_sub_le_gridValue n) (gridValue_le_boxPeak n)

end SinSum
