module

public import SinSum.ComplexPowerArithmetic

@[expose] public section

/-! Executable magnitude bounds, sign, subtraction, and conjugation for finite Fourier data. -/
open scoped BigOperators ComplexConjugate
namespace SinSum.OrderedRoot

def upperSum {d : ℕ} (l u : ℚ) (a : Vec d) : ℚ := ∑ i, |a i| * (bound l u)^i.val

def pairUpper {d : ℕ} (l u : ℚ) (a : Pair d) : ℕ := ⌈upperSum l u a.1 + upperSum l u a.2⌉₊

theorem value_abs_le {d : ℕ} {l u : ℚ} {x : ℝ} (hl : (l:ℝ)≤x) (hu : x≤(u:ℝ))
    (a : Vec d) : |value a x| ≤ (upperSum l u a:ℝ) := by
  have hB : |x| ≤ (bound l u:ℝ) := by
    simp only [bound,Rat.cast_max,Rat.cast_abs]
    obtain ⟨h₁,_⟩ := abs_le.mp (le_max_left |(l:ℝ)| |(u:ℝ)|)
    obtain ⟨_,h₂⟩ := abs_le.mp (le_max_right |(l:ℝ)| |(u:ℝ)|)
    exact abs_le.mpr ⟨h₁.trans hl,hu.trans h₂⟩
  simp only [value,upperSum,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_pow]
  gcongr

theorem pairUpper_spec_of_bounds {d : ℕ} {l u : ℚ} {x : ℝ} (hl : (l:ℝ)≤x) (hu : x≤(u:ℝ))
    (a : Pair d) : ‖pairValue a x‖ ≤ (pairUpper l u a:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add (value_abs_le hl hu a.1) (value_abs_le hl hu a.2)).trans
  exact_mod_cast Nat.le_ceil (upperSum l u a.1+upperSum l u a.2)

theorem pairUpper_spec {d : ℕ} (g : Vec d) (l u : ℚ) (x : ℝ) (cert : RootCertificate g l u x)
    (a : Pair d) : ‖pairValue a x‖ ≤ (pairUpper l u a:ℝ) := by
  obtain ⟨_,ha,hb,_⟩ := box_bounds g l u x cert 0
  exact pairUpper_spec_of_bounds ha hb a

def positiveValue {d : ℕ} (g : Vec d) (l u : ℚ) (cert : ∃ x,RootCertificate g l u x)
    (a : Vec d) : Bool := vectorSign g a l u cert == .gt

theorem positiveValue_spec {d : ℕ} (g : Vec d) (l u : ℚ) (x : ℝ) (cert : RootCertificate g l u x)
    (a : Vec d) : positiveValue g l u ⟨x,cert⟩ a=true ↔ 0<value a x := by
  simp [positiveValue,vectorSign_spec g a l u x cert,compare_gt_iff_gt]

def pairStar {d : ℕ} (a : Pair d) : Pair d := (a.1,-a.2)

theorem pairValue_star {d : ℕ} (a : Pair d) (x : ℝ) : pairValue (pairStar a) x=conj (pairValue a x) := by
  apply Complex.ext <;> simp [pairValue,pairStar,value_neg]

theorem pairValue_sub {d : ℕ} (a b : Pair d) (x : ℝ) : pairValue (a-b) x=pairValue a x-pairValue b x := by
  apply Complex.ext <;> simp [pairValue,value_sub]

end SinSum.OrderedRoot
