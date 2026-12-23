module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

/-! The extremal problem on the whole real line, with repetitions allowed. -/

noncomputable section
open scoped BigOperators
open Set

namespace SinSum

def wave {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : ℝ := ∑ i, Real.sin (a i * x)
def Positive {n : ℕ} (a : Fin n → ℝ) : Prop := ∀ i, 0 < a i
def peak {n : ℕ} (a : Fin n → ℝ) : ℝ := sSup (range (wave a))
def M (n : ℕ) : ℝ := sInf (peak '' {a : Fin n → ℝ | Positive a})
def ofNat {n : ℕ} (a : Fin n → ℕ) : Fin n → ℝ := fun i => (a i : ℝ)
def MI (n : ℕ) : ℝ := sInf ((fun a => peak (ofNat a)) '' {a : Fin n → ℕ | ∀ i, 0 < a i})

theorem wave_le {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : wave a x ≤ n := by
  simpa [wave] using (Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin n) _ => Real.sin_le_one (a i * x)))

theorem wave_zero {n : ℕ} (a : Fin n → ℝ) : wave a 0 = 0 := by simp [wave]

theorem wave_neg {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : wave a (-x) = -wave a x := by
  simp [wave, Finset.sum_neg_distrib]

theorem wave_le_peak {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : wave a x ≤ peak a :=
  le_csSup ⟨(n : ℝ), by rintro _ ⟨t, rfl⟩; exact wave_le a t⟩ (mem_range_self x)

theorem peak_le_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} :
    peak a ≤ b ↔ ∀ x, wave a x ≤ b := by
  constructor
  · exact fun h x => (wave_le_peak a x).trans h
  · intro h
    exact csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

theorem peak_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ peak a := by
  simpa [wave_zero] using wave_le_peak a 0

theorem peak_le_count {n : ℕ} (a : Fin n → ℝ) : peak a ≤ n :=
  peak_le_iff.mpr (wave_le a)

theorem abs_wave_le_peak {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : |wave a x| ≤ peak a := by
  have h := wave_le_peak a (-x)
  rw [wave_neg] at h
  exact abs_le.mpr ⟨by linarith, wave_le_peak a x⟩

theorem peak_eq_abs_sup {n : ℕ} (a : Fin n → ℝ) :
    peak a = sSup (range (fun x => |wave a x|)) := by
  apply le_antisymm
  · apply peak_le_iff.mpr
    intro x
    exact (le_abs_self _).trans (le_csSup
      ⟨peak a, by rintro _ ⟨t, rfl⟩; exact abs_wave_le_peak a t⟩ (mem_range_self x))
  · exact csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact abs_wave_le_peak a t)

theorem peak_scale {n : ℕ} (a : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    peak (fun i => c * a i) = peak a := by
  have h (x : ℝ) : wave (fun i => c * a i) x = wave a (c*x) := by
    unfold wave
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  apply le_antisymm
  · exact peak_le_iff.mpr (fun x => (h x).le.trans (wave_le_peak a _))
  · apply peak_le_iff.mpr
    intro x
    have e : c * (x / c) = x := by field_simp
    simpa only [h, e] using wave_le_peak (fun i => c * a i) (x / c)

theorem peak_perm {n : ℕ} (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    peak (a ∘ e) = peak a := by
  have h : wave (a ∘ e) = wave a := by
    funext x
    exact Equiv.sum_comp e (fun i => Real.sin (a i * x))
  simp only [peak, h]

theorem M_le_peak {n : ℕ} {a : Fin n → ℝ} (ha : Positive a) : M n ≤ peak a :=
  csInf_le ⟨0, by rintro _ ⟨b, _, rfl⟩; exact peak_nonneg b⟩ ⟨a, ha, rfl⟩

theorem MI_le_peak {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    MI n ≤ peak (ofNat a) :=
  csInf_le ⟨0, by rintro _ ⟨b, _, rfl⟩; exact peak_nonneg (ofNat b)⟩ ⟨a, ha, rfl⟩

theorem le_M_iff {n : ℕ} {b : ℝ} :
    b ≤ M n ↔ ∀ a : Fin n → ℝ, Positive a → b ≤ peak a := by
  constructor
  · exact fun h a ha => h.trans (M_le_peak ha)
  · intro h
    apply le_csInf
    · exact ⟨_, fun _ => 1, (by intro i; exact zero_lt_one : Positive (fun _ : Fin n => 1)), rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact h a ha

theorem le_MI_iff {n : ℕ} {b : ℝ} :
    b ≤ MI n ↔ ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → b ≤ peak (ofNat a) := by
  constructor
  · exact fun h a ha => h.trans (MI_le_peak ha)
  · intro h
    apply le_csInf
    · exact ⟨_, fun _ => 1, (by intro i; exact Nat.zero_lt_one), rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact h a ha

theorem M_nonneg (n : ℕ) : 0 ≤ M n := le_M_iff.mpr (fun a _ => peak_nonneg a)

theorem M_le_MI (n : ℕ) : M n ≤ MI n :=
  le_MI_iff.mpr (fun a ha => M_le_peak (a := ofNat a) (fun i => by
    change (0 : ℝ) < (a i : ℝ)
    exact_mod_cast ha i))

theorem peak_one {a : Fin 1 → ℝ} (ha : Positive a) : peak a = 1 := by
  apply le_antisymm (by simpa using peak_le_count a)
  have h := wave_le_peak a (Real.pi / 2 / a 0)
  have he : a 0 * (Real.pi / 2 / a 0) = Real.pi / 2 := by
    field_simp [ne_of_gt (ha 0)]
  simpa [wave, Fin.sum_univ_one, he, Real.sin_pi_div_two] using h

theorem M_one : M 1 = 1 := by
  apply le_antisymm
  · have hp : Positive (fun _ : Fin 1 => (1:ℝ)) := fun _ => zero_lt_one
    simpa only [peak_one hp] using M_le_peak hp
  · exact le_M_iff.mpr (fun a ha => (peak_one ha).ge)

end SinSum
