module

public import SinSum.OpenLevel
public import SinSum.Reduction
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-! The finite open-level obstruction on arbitrary real torus flows. -/

noncomputable section
open scoped BigOperators Topology
open Set Filter

namespace SinSum

/-- Each real velocity whose orbit misses an open superlevel is on one of finitely many
rational hyperplanes. The hyperplanes depend only on the level and the continuous function. -/
theorem exists_finite_real_open_level {d : ℕ} (f : C(UnitAddTorus (Fin d), ℝ)) (b : ℝ)
    (h : ∃ x, b < f x) :
    ∃ s : Finset (Fin d → ℤ), (∀ m ∈ s, m ≠ 0) ∧
      ∀ v : Fin d → ℝ, (∀ t : ℝ, f (fun i => ((v i * t : ℝ) : UnitAddCircle)) ≤ b) →
        ∃ m ∈ s, ∑ i, (m i : ℝ) * v i = 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := h
  let c := (b + f x₀)/2
  have hbc : b < c := by dsimp [c]; linarith
  have hcx : c < f x₀ := by dsimp [c]; linarith
  obtain ⟨s, hs, hInt⟩ := exists_finite_open_level f c ⟨x₀, hcx⟩
  refine ⟨s, hs, fun v hmiss => ?_⟩
  by_contra! hnon
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hu (c-b) (sub_pos.mpr hbc)
  have hstable : ∀ᶠ w : Fin d → ℝ in 𝓝 v, ∀ m ∈ s, ∑ i, (m i : ℝ)*w i ≠ 0 := by
    apply (eventually_all_finset s).mpr
    intro m hm
    exact (show Continuous (fun w : Fin d → ℝ => ∑ i, (m i : ℝ)*w i) by
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
      ).continuousAt.eventually_ne (hnon m hm)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hstable
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ hr)
  obtain ⟨t, ht, z, hz'⟩ := simultaneous_round v (N+1) (by omega)
  have hz (i) : |t*v i - z i| < min δ r := by
    have h₁ : |t*v i - z i| < 1/((N:ℝ)+1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hz' i
    exact h₁.trans hN
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let w : Fin d → ℝ := fun i => (z i : ℝ)/t
  have hw : w ∈ Metric.ball v r := by
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    have he : w i - v i = -((t*v i - z i)/t) := by dsimp [w]; field_simp; ring
    rw [he, abs_neg, abs_div, abs_of_pos ht0]
    apply (div_lt_iff₀ ht0).mpr
    exact ((hz i).trans_le (min_le_right ..)).trans_le (by nlinarith)
  have hcircle (u : UnitAddCircle) : f (fun i => z i • u) ≤ c := by
    obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico u
    let p : UnitAddTorus (Fin d) := fun i => z i • (y : UnitAddCircle)
    let q : UnitAddTorus (Fin d) := fun i => ((v i * (t*y) : ℝ) : UnitAddCircle)
    have hd : dist p q < δ := by
      apply (dist_pi_lt_iff hδ).mpr
      intro i
      change dist (z i • (y : UnitAddCircle)) ((v i * (t*y) : ℝ) : UnitAddCircle) < δ
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, dist_eq_norm, ← AddCircle.coe_sub]
      have hh : ‖((((z i : ℝ)*y - v i*(t*y) : ℝ)) : UnitAddCircle)‖ ≤
          |(z i : ℝ)*y - v i*(t*y)| := QuotientAddGroup.norm_mk_le_norm
      apply hh.trans_lt
      rw [show (z i : ℝ)*y - v i*(t*y) = -(t*v i - z i)*y by ring,
        abs_mul, abs_neg, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy.2.le).trans_lt
        ((hz i).trans_le (min_le_left ..))
    have hd' := huc hd
    rw [Real.dist_eq] at hd'
    have hq : f q ≤ b := hmiss (t*y)
    have hp : f p - f q < c - b := (le_abs_self _).trans_lt hd'
    change f p ≤ c
    linarith
  obtain ⟨m, hm, hdot⟩ := hInt z hcircle
  apply hball hw m hm
  change ∑ i, (m i : ℝ)*((z i : ℝ)/t) = 0
  simp only [← mul_div_assoc, ← Finset.sum_div]
  have he : (∑ i, (m i : ℝ)*(z i : ℝ)) = 0 := by exact_mod_cast hdot
  simp [he]

end SinSum
