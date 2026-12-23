module

public import SinSum.StabilizingData
public import SinSum.FlatEquations

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SinSum.Moments

private theorem mem_candidates {n r : ℕ} {A : List (Fin n → ℤ)} :
    A ∈ spaceCandidates n r ↔ ∃ b : MomentBox n r,
      score (boxFreq b) r ≤ ((2*r+1:ℕ):ℤ)^n * minimumScore n r ∧ equations r (boxFreq b) = A := by
  simp only [spaceCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨b,⟨_,hs⟩,he⟩ => ⟨b,hs,he⟩,
    fun ⟨b,hs,he⟩ => ⟨b,⟨mem_tuples _,hs⟩,he⟩⟩

/-- At every positive order the explicit family includes every minimizer. -/
theorem optimizer_accepted {n r : ℕ} (hr : 0 < r) {a : Fin n → ℝ}
    (ha : Positive a) (hm : peak a = M n) : accepted (spaceCandidates n r) a := by
  obtain ⟨F,hF⟩ := minimizing_spaces n
  obtain ⟨W,hW,hw⟩ := (hF a ha).mp hm
  let allRows := equations r (fun _ : Fin n => 0)
  obtain ⟨b,hb,hspace,havoid⟩ := approximate_in_flat W ha hw allRows
  have hpos : Positive (ofNat b) := by intro i; change (0:ℝ)<(b i:ℝ); exact_mod_cast hb i
  have hopt := (hF (ofNat b) hpos).mpr ⟨W,hW,hspace⟩
  obtain ⟨u,hu,huRel⟩ := sharp_box_with_relations hr b hb
  have hnorm : momentNorm (boxFreq u) r = momentNorm b r := by simp only [momentNorm,hu]
  have htest : momentNorm (boxFreq u) r ≤ factor n r * L n r := by
    rw [hnorm]
    exact (momentNorm_bounds _ hr).1.trans (hopt.le.trans (sharp_enclosure n r hr).2)
  refine ⟨equations r (boxFreq u),mem_candidates.mpr ⟨u,(score_threshold_iff _ hr).mpr htest,rfl⟩,?_⟩
  intro h hh
  obtain ⟨hs,hz⟩ := (mem_equations _ _).mp hh
  have hlen : (∑ i, |h i|) ≤ ((2*r:ℕ):ℤ) := by
    simpa only [Nat.cast_sum,Int.natCast_natAbs] using (show ((∑ i, (h i).natAbs : ℕ):ℤ) ≤
      ((2*r:ℕ):ℤ) by exact_mod_cast hs)
  exact havoid h ((mem_equations _ _).mpr ⟨hs,by simp [relationDot]⟩) ((huRel h hlen).mp hz)

/-- Every candidate space is eventually contained in the full sublevel,
including its points outside the positive orthant. -/
theorem candidates_eventually_bounded {n : ℕ} (hn : 0 < n) :
    ∀ᶠ r in atTop, ∀ a : Fin n → ℝ, accepted (spaceCandidates n r) a → peak a ≤ M n := by
  obtain ⟨F,G,hG,hcover⟩ := finite_rational_sublevels n (M n)
  obtain ⟨R,hR⟩ := Flat.exists_uniform_equations F
  have ht : Tendsto (fun r => factor n r*(factor n r * L n r)) atTop (𝓝 (M n)) := by
    simpa using (factor_tendsto n).mul ((factor_tendsto n).mul (moment_formula hn))
  filter_upwards [ht.eventually_lt_const hG,eventually_ge_atTop R,eventually_gt_atTop 0]
    with r hgap hrR hr
  intro a
  rintro ⟨A,hA,hrows⟩
  obtain ⟨u,hs,rfl⟩ := mem_candidates.mp hA
  have htest := (score_threshold_iff _ hr).mp hs
  have hpeak : peak (ofNat (boxFreq u)) < G :=
    ((momentNorm_bounds _ hr).2.trans (mul_le_mul_of_nonneg_left htest (factor_pos n r).le)).trans_lt hgap
  obtain ⟨W,hw,hu⟩ := (hcover _).1.mp hpeak
  obtain ⟨S,hlen,heq⟩ := hR W hw
  have haW : a ∈ W.space := by
    apply (heq _).mpr
    intro h hh
    have hv := (heq _).mp hu h hh
    change rowAt h (ofNat (boxFreq u)) = 0 at hv
    rw [rowAt_ofNat,Int.cast_eq_zero] at hv
    have hsize := hlen h hh
    exact hrows h ((mem_equations _ _).mpr ⟨by omega,hv⟩)
  exact (hcover a).2.mpr ⟨W,hw,haW⟩

/-- Uniform exact stabilization over the whole positive orthant.
The lists themselves may change, but their unions of solution spaces agree. -/
theorem candidates_eventually_exact {n : ℕ} (hn : 0 < n) :
    ∀ᶠ r in atTop, ∀ a : Fin n → ℝ, Positive a →
      (peak a = M n ↔ accepted (spaceCandidates n r) a) := by
  filter_upwards [candidates_eventually_bounded hn,eventually_gt_atTop 0] with r hr hrpos
  exact fun a ha => ⟨optimizer_accepted hrpos ha,fun hm => le_antisymm (hr a hm) (M_le_peak ha)⟩

/-- A characterization with no unknown cutoff in its statement. Each individual
test is a finite list of systems of integer linear equations computed from n,r. -/
theorem optimizer_iff_all_orders {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : Positive a) :
    peak a = M n ↔ ∀ r : ℕ, 0 < r → accepted (spaceCandidates n r) a := by
  refine ⟨fun h r hr => optimizer_accepted hr ha h,fun h => ?_⟩
  obtain ⟨r,hc,hr⟩ := ((candidates_eventually_exact hn).and (eventually_gt_atTop 0)).exists
  exact (hc a ha).mpr (h r hr)

end SinSum.Moments
