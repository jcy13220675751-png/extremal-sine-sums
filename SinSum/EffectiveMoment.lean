import SinSum.RelationBox
import SinSum.MomentLimit

/-! Direct finite upper and lower bounds for every even moment order. -/
noncomputable section
open scoped BigOperators

namespace SinSum.Moments

abbrev EnclosureBox (n r : ℕ) := Box n (relationHeight n (2*r) - 1)

/-- Finite lower bound, valid even at the first moment order. -/
def enclosureLower (n r : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : EnclosureBox n r => momentNorm (boxFreq a) r)

theorem explicit_enclosure (n r : ℕ) (hr : 0 < r) :
    enclosureLower n r ≤ M n ∧ M n ≤ factor n r * enclosureLower n r := by
  constructor
  · obtain ⟨a,ha,hM⟩ := integer_optimizer_exists n
    obtain ⟨b,hb,he⟩ := evenMoment_compression hr a ha
    let u : EnclosureBox n r := fun i => ⟨b i - 1, by have := hb i; omega⟩
    have hu : boxFreq u = b := by funext i; simp [u,boxFreq,Nat.sub_add_cancel (hb i).1]
    have hm : momentNorm (boxFreq u) r = momentNorm a r := by simp only [momentNorm,hu,he]
    exact (Finset.inf'_le _ (Finset.mem_univ u)).trans (hm.le.trans ((momentNorm_bounds a hr).1.trans hM.le))
  · obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (EnclosureBox n r)))
        Finset.univ_nonempty (fun a => momentNorm (boxFreq a) r)
    change enclosureLower n r = momentNorm (boxFreq a) r at ha
    rw [ha]
    have hp : Positive (ofNat (boxFreq a)) := fun i => by dsimp [ofNat,boxFreq]; positivity
    exact (M_le_peak hp).trans (momentNorm_bounds (boxFreq a) hr).2

/-- A priori additive width requiring only n and r. -/
theorem enclosure_width_bound (n r : ℕ) (hr : 0 < r) :
    M n - enclosureLower n r ≤ (factor n r - 1) * n := by
  obtain ⟨hl,hu⟩ := explicit_enclosure n r hr
  have hM : M n ≤ n := (M_le_peak (a := fun _ : Fin n => 1) (fun _ => zero_lt_one)).trans (peak_le_count _)
  have hf : 1 ≤ factor n r := by
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ 2*r+1 by omega)
    · positivity
  calc
    M n - enclosureLower n r ≤ factor n r * enclosureLower n r - enclosureLower n r := sub_le_sub_right hu _
    _ = (factor n r - 1) * enclosureLower n r := by ring
    _ ≤ (factor n r - 1) * n := mul_le_mul_of_nonneg_left (hl.trans hM) (sub_nonneg.mpr hf)

end SinSum.Moments

