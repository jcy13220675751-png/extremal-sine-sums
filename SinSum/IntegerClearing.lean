import SinSum.FiberClearing
import Mathlib.Data.Nat.Find

/-! Searching integer clearing witnesses for arbitrary rectangular integer matrices. -/
open scoped Matrix BigOperators
namespace SinSum.Fiber

private def lowerMatrix {d m : ℕ} (k : ℕ) (V : Fin d → Fin m → Fin (2*k+1)) : IMat d m :=
  fun i j => ((V i j).val:ℤ) - k

private def goodScalar {d m : ℕ} (D : IMat m d) (k B : ℕ) : Bool := decide
  (0<B ∧ ∃ V : Fin d → Fin m → Fin (2*k+1), D*lowerMatrix k V*D = (B:ℤ) • D)

private def goodBound {d m : ℕ} (D : IMat m d) (k : ℕ) : Bool :=
  decide (∃ b : Fin (k+1), goodScalar D k b.val = true)

private theorem bound_exists {d m : ℕ} (D : IMat m d) : ∃ k,goodBound D k=true := by
  obtain ⟨B,hB,U,hU⟩ := exists_clearing D
  let k := B + ∑ i, ∑ j, (U i j).natAbs
  have hb : B ≤ k := by dsimp [k]; omega
  have hsize (i : Fin d) (j : Fin m) : |U i j| ≤ (k:ℤ) := by
    have hm := (Finset.single_le_sum (fun l _ => Nat.zero_le ((U i l).natAbs)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ => Nat.zero_le (∑ l', (U l l').natAbs)) (Finset.mem_univ i))
    rw [←Int.natCast_natAbs]; exact_mod_cast (show (U i j).natAbs ≤ k by dsimp [k]; omega)
  have hlt (i j) : ((U i j + (k:ℤ)).toNat) < 2*k+1 := by
    have := abs_le.mp (hsize i j); omega
  let V (i : Fin d) (j : Fin m) : Fin (2*k+1) := ⟨_,hlt i j⟩
  have he : lowerMatrix k V = U := by
    ext i j
    change ((U i j + (k:ℤ)).toNat:ℤ) - k = _
    have := abs_le.mp (hsize i j); omega
  refine ⟨k,?_⟩
  simp only [goodBound,goodScalar,decide_eq_true_eq]
  exact ⟨⟨B,Nat.lt_succ_of_le hb⟩,hB,V,he ▸ hU⟩

private def clearanceBound {d m : ℕ} (D : IMat m d) : ℕ := Nat.find (bound_exists D)
private theorem scalar_exists {d m : ℕ} (D : IMat m d) : ∃ b, goodScalar D (clearanceBound D) b = true := by
  have h := Nat.find_spec (bound_exists D)
  obtain ⟨b,hb⟩ := (of_decide_eq_true h : ∃ b : Fin (clearanceBound D+1), goodScalar D (clearanceBound D) b.val=true)
  exact ⟨b.val,hb⟩

/-- First successful scalar of a terminating search for a denominator and an integer generalized inverse. -/
def clearScalar {d m : ℕ} (D : IMat m d) : ℕ := Nat.find (scalar_exists D)

theorem clearScalar_spec {d m : ℕ} (D : IMat m d) :
    0<clearScalar D ∧ ∃ U : IMat d m,D*U*D=(clearScalar D:ℤ) • D := by
  have h := Nat.find_spec (scalar_exists D)
  change goodScalar D (clearanceBound D) (clearScalar D) = true at h
  unfold goodScalar at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hb,V,hV⟩ := h
  exact ⟨hb,_,hV⟩

end SinSum.Fiber
