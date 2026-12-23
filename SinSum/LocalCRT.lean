module

public import SinSum.Torsion
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

/-! Gluing local residue vectors in a strict homogeneous integer cone. -/
namespace SinSum.Torsion
open scoped BigOperators

/-- Any choice of vectors modulo finitely many pairwise coprime positive moduli
can be realized by one integer point of the given strict cone. -/
theorem cone_has_local_residues {ι : Type*} {n d : ℕ} (s : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ s, 0 < q i) (hcop : Set.Pairwise (↑s : Set ι) (fun i j => (q i).Coprime (q j)))
    (r : ι → Fin d → ℤ) (A : Fin n → Fin d → ℤ) (w : Fin d → ℤ)
    (hcone : ∀ j, 0 < ∑ k, A j k*w k) :
    ∃ z : Fin d → ℤ, (∀ i ∈ s, ∀ k, (z k : ZMod (q i)) = (r i k : ZMod (q i))) ∧
      ∀ j, 0 < ∑ k, A j k*z k := by
  classical
  let Q := ∏ i ∈ s, q i
  have hQ : 0 < Q := Finset.prod_pos hq
  let y (k : Fin d) := Nat.chineseRemainderOfFinset
    (fun i => (r i k : ZMod (q i)).val) q s (fun i hi => (hq i hi).ne') hcop
  obtain ⟨z,hz,hpos⟩ := cone_has_residue A w (fun k => ((y k).val:ℤ)) hcone hQ
  refine ⟨z,fun i hi k => ?_,hpos⟩
  letI : NeZero (q i) := ⟨(hq i hi).ne'⟩
  have hd : q i ∣ Q := Finset.dvd_prod_of_mem q hi
  have hx := congrArg (ZMod.castHom hd (ZMod (q i))) (hz k)
  have hy := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((y k).property i hi)
  simp only [map_intCast,Int.cast_natCast,map_natCast] at hx
  exact hx.trans (by simpa only [ZMod.natCast_zmod_val] using hy)

end SinSum.Torsion
