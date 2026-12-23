module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

open Set

namespace SinSum

/-- Replacing each coordinate of an algebraically independent tuple by a
twist by an integral power of a common element loses at most one independent
coordinate. This also allows repeated coordinates in the resulting tuple. -/
theorem independent_except_one {K E : Type*} [Field K] [Field E] [Algebra K E]
    {d : ℕ} {z y : Fin (d+1) → E} {x : E} {v : Fin (d+1) → ℤ}
    (h : ∀ i, z i = y i * x ^ (-(v i))) (hz : AlgebraicIndependent K z) :
    ∃ i : Fin (d+1), AlgebraicIndependent K (fun j : Fin d => y (i.succAbove j)) := by
  classical
  let M := AlgebraicIndependent.matroid K E
  have hsub : range z ⊆ M.closure (insert x (range y)) := by
    dsimp only [M]
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    rw [h i,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    let R := Algebra.adjoin K (insert x (range y))
    have hx : IsAlgebraic R x :=
      isAlgebraic_algebraMap (⟨x,Algebra.subset_adjoin (mem_insert ..)⟩ : R)
    have hy : IsAlgebraic R (y i) :=
      isAlgebraic_algebraMap (⟨y i,Algebra.subset_adjoin
        (mem_insert_of_mem _ (mem_range_self i))⟩ : R)
    apply hy.mul
    cases -(v i) with
    | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact hx.pow n
    | negSucc n => rw [zpow_negSucc]; exact (hx.pow (n+1)).inv
  -- Choose one index for each element of a maximal independent set of values.
  obtain ⟨I,hI⟩ := M.exists_isBasis (range y) (by simp [M])
  choose f hf using fun t : I => hI.subset t.property
  have hf' : Function.Injective f := by
    intro a b hab
    exact Subtype.ext ((hf a).symm.trans ((congrArg y hab).trans (hf b)))
  -- Adjoining x raises rank by at most one, so f omits at most one index.
  have hi : M.Indep (range z) := hz.to_subtype_range
  have hcard : (range z).encard ≤ I.encard + 1 := by
    calc
      _ ≤ M.eRk (M.closure (insert x (range y))) := hi.encard_le_eRk_of_subset hsub
      _ = M.eRk (insert x I) := by rw [M.eRk_closure_eq, hI.eRk_eq_eRk_insert]
      _ ≤ (insert x I).encard := M.eRk_le_encard _
      _ ≤ _ := encard_insert_le I x
  have : Finite I := Finite.of_injective f hf'
  have hc : (range f)ᶜ.encard ≤ 1 := by
    apply (ENat.add_le_add_iff_left (encard_ne_top_iff.mpr (finite_range f))).mp
    rw [encard_add_encard_compl, hf'.encard_range]
    rw [hz.injective.encard_range] at hcard
    exact hcard
  obtain ⟨i,hi⟩ : ∃ i : Fin (d+1), ∀ j, j ≠ i → j ∈ range f := by
    rcases encard_le_one_iff_eq.mp hc with h0 | ⟨i,hi⟩
    · refine ⟨0,fun j _ => Classical.byContradiction fun h => ?_⟩
      have hj : j ∈ (range f)ᶜ := h
      rw [h0] at hj
      exact hj
    · refine ⟨i,fun j hj => Classical.byContradiction fun h => ?_⟩
      have hj' : j ∈ (range f)ᶜ := h
      rw [hi] at hj'
      exact hj hj'
  choose g hg using fun j : Fin d => hi (i.succAbove j) (Fin.succAbove_ne _ _)
  have hg' : Function.Injective g := by
    intro a b hab
    exact Fin.succAbove_right_injective ((hg a).symm.trans ((congrArg f hab).trans (hg b)))
  have hlin : AlgebraicIndependent K ((↑) : I → E) := hI.indep
  have he : (fun j : Fin d => y (i.succAbove j)) = ((↑) : I → E) ∘ g := by
    funext j
    exact (congrArg y (hg j).symm).trans (hf (g j))
  exact ⟨i,he.symm ▸ hlin.comp g hg'⟩

end SinSum
