module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

/-! A vertex, with a nonsingular choice of tight constraints, for a feasible finite
system containing all positive coordinate inequalities. -/
noncomputable section
open scoped BigOperators Matrix
open Set Matrix

namespace SinSum.Moments

private theorem full_active {n : ℕ} {ι : Type} [Fintype ι] (C : ι → Fin n → ℝ)
    (q : ι → ℝ) (coord : ∀ i : Fin n, ∃ j, C j = Pi.single i 1)
    (h0 : ∃ x, ∀ j, q j ≤ C j ⬝ᵥ x) :
    ∃ x, (∀ j, q j ≤ C j ⬝ᵥ x) ∧
      ∀ v : Fin n → ℝ, (∀ j, C j ⬝ᵥ x = q j → C j ⬝ᵥ v = 0) → v = 0 := by
  classical
  let active (x : Fin n → ℝ) := Finset.univ.filter fun j => C j ⬝ᵥ x = q j
  let counts := (Finset.range (Fintype.card ι+1)).filter fun k =>
    ∃ x, (∀ j, q j ≤ C j ⬝ᵥ x) ∧ (active x).card = k
  have seen (x) (hx : ∀ j, q j ≤ C j ⬝ᵥ x) : (active x).card ∈ counts :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)),x,hx,rfl⟩
  obtain ⟨x₀,hx₀⟩ := h0
  let H : counts.Nonempty := ⟨_,seen x₀ hx₀⟩
  obtain ⟨x,hx,hmax⟩ := (Finset.mem_filter.mp (counts.max'_mem H)).2
  refine ⟨x,hx,fun v hv => ?_⟩
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change v i ≠ 0 at hi
  let w := if v i < 0 then v else -v
  have hw : w i < 0 := by
    dsimp [w]
    split_ifs with h
    · exact h
    · exact neg_neg_of_pos ((lt_or_gt_of_ne hi).resolve_left h)
  have hw0 (j) (hj : C j ⬝ᵥ x = q j) : C j ⬝ᵥ w = 0 := by
    dsimp [w]; split <;> simp [hv j hj]
  let cut := Finset.univ.filter fun j => C j ⬝ᵥ w < 0
  obtain ⟨b,hb⟩ := coord i
  have hcut : cut.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hb] using hw⟩⟩
  let step (j : ι) := (C j ⬝ᵥ x - q j) / -(C j ⬝ᵥ w)
  obtain ⟨j,hj,hmin⟩ := cut.exists_min_image step hcut
  have hj' := (Finset.mem_filter.mp hj).2
  have hstep : 0 ≤ step j := div_nonneg (sub_nonneg.mpr (hx j)) (neg_nonneg.mpr hj'.le)
  let y := x + step j • w
  have hyrow (l : ι) : C l ⬝ᵥ y = C l ⬝ᵥ x + step j * (C l ⬝ᵥ w) := by
    simp [y,dotProduct_add,dotProduct_smul]
  have hy : ∀ l, q l ≤ C l ⬝ᵥ y := by
    intro l
    rw [hyrow]
    by_cases hl : C l ⬝ᵥ w < 0
    · have hb := (le_div_iff₀ (neg_pos.mpr hl)).mp (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))
      linarith
    · exact (hx l).trans (le_add_of_nonneg_right (mul_nonneg hstep (le_of_not_gt hl)))
  have hsub : active x ⊆ active y := by
    intro l hl
    have h := (Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hyrow,hw0 l h,h,mul_zero,add_zero]⟩
  have hnew : j ∈ active y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hyrow]
    dsimp [step]
    field_simp [ne_of_lt hj']
    ring
  have hold : j ∉ active x := fun h => hj'.ne (hw0 j (Finset.mem_filter.mp h).2)
  have hmore := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hold (he ▸ hnew)⟩)
  have hless := counts.le_max' _ (seen y hy)
  omega

/-- A solution of a feasible system, with n independent tight inequalities. -/
theorem exists_vertex {n : ℕ} {ι : Type} [Fintype ι] (C : ι → Fin n → ℝ)
    (q : ι → ℝ) (coord : ∀ i : Fin n, ∃ j, C j = Pi.single i 1)
    (h0 : ∃ x, ∀ j, q j ≤ C j ⬝ᵥ x) :
    ∃ (x : Fin n → ℝ) (rows : Fin n → ι), (∀ j, q j ≤ C j ⬝ᵥ x) ∧
      (∀ i, C (rows i) ⬝ᵥ x = q (rows i)) ∧ (Matrix.of (fun i j => C (rows i) j)).det ≠ 0 := by
  classical
  obtain ⟨x,hx,hv⟩ := full_active C q coord h0
  let J := {j : ι // C j ⬝ᵥ x = q j}
  let A : Matrix J (Fin n) ℝ := Matrix.of fun j i => C j.val i
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hz
    exact hv v (fun j hj => congrFun hz (⟨j,hj⟩ : J))
  have hr : A.rank = n := by
    rw [← A.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_pi, Fintype.card_fin]
  obtain ⟨K,idx,hidx,hspan,hli⟩ := exists_linearIndependent' ℝ A.row
  let : Finite K := Finite.of_injective idx hidx
  let : Fintype K := Fintype.ofFinite K
  have hk : Fintype.card K = n := by
    rw [← finrank_span_eq_card hli, hspan, A.finrank_span_range_row, hr]
  let e : Fin n ≃ K := Fintype.equivOfCardEq (by simp [hk])
  let rows (i : Fin n) := (idx (e i)).val
  refine ⟨x,rows,hx,fun i => (idx (e i)).property, ?_⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C (rows i) j
  have hbi : LinearIndependent ℝ B.row := hli.comp e e.injective
  have hu : IsUnit Bᵀ := Matrix.mulVec_injective_iff_isUnit.mp
    (Matrix.mulVec_injective_iff.mpr (by simpa using hbi))
  exact isUnit_iff_ne_zero.mp (by simpa using ((Matrix.isUnit_iff_isUnit_det Bᵀ).mp hu))

end SinSum.Moments
