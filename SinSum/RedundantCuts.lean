module

public import SinSum.MatrixModel

@[expose] public section

open scoped BigOperators
namespace SinSum

/-- Transport finitely many exceptional hyperplanes through the integral
surjection (s,y) ↦ y+s*v. Hyperplanes which do not contain its kernel
exclude only a single real choice of the lifting parameter. -/
theorem redundant_cuts {d : ℕ} (v : Fin d → ℤ) (S : Finset (Fin (d+1) → ℤ))
    (proper : ∀ h ∈ S, h ≠ 0) :
    ∃ U : Finset (Fin d → ℤ), (∀ h ∈ U, h ≠ 0) ∧
    ∀ u : Fin d → ℝ, (∀ h ∈ U, (∑ i, (h i:ℝ)*u i) ≠ 0) →
      ∃ s : ℝ, ∀ h ∈ S,
        (∑ i, (h i:ℝ)*(Fin.cons (α := fun _ => ℝ) s (u - s • (fun j => (v j:ℝ))) i)) ≠ 0 := by
  classical
  let tail (h : Fin (d+1) → ℤ) (i : Fin d) := h i.succ
  let a (h : Fin (d+1) → ℤ) := h 0 - ∑ i, tail h i * v i
  let U := (S.filter (fun h => a h = 0)).image tail
  refine ⟨U,?_,?_⟩
  · intro g hg he
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hm,hzero⟩ := Finset.mem_filter.mp hh
    have h0 : h 0 = 0 := by simpa [a,he] using hzero
    exact proper h hm (funext (Fin.cases h0 (fun i => congrFun he i)))
  · intro u hu
    let b (h : Fin (d+1) → ℤ) := ∑ i, ((tail h i):ℝ)*u i
    let bad := S.image (fun h => -(b h)/(a h:ℝ))
    obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset bad
    refine ⟨s,fun h hm hz => ?_⟩
    have hterm (i : Fin d) :
        (h i.succ:ℝ) * (u i-s*(v i:ℝ)) =
          ((tail h i):ℝ)*u i - s*(((tail h i):ℝ)*(v i:ℝ)) := by dsimp [tail]; ring
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.cons_zero,Fin.cons_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hterm,
      Finset.sum_sub_distrib,← Finset.mul_sum] at hz
    have eqn : (a h:ℝ)*s + b h = 0 := by
      dsimp [a,b]; push_cast
      linarith only [hz]
    by_cases ha : a h = 0
    · have hmem : tail h ∈ U := Finset.mem_image.mpr ⟨h,Finset.mem_filter.mpr ⟨hm,ha⟩,rfl⟩
      apply hu _ hmem
      simpa [ha,b] using eqn
    · have hn : (a h:ℝ) ≠ 0 := by exact_mod_cast ha
      have hbad : s = -(b h)/(a h:ℝ) := (eq_div_iff hn).mpr (by linarith only [eqn])
      exact hs (Finset.mem_image.mpr ⟨h,hm,hbad.symm⟩)

end SinSum
