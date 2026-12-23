module

public import SinSum.FourBridge
public import SinSum.FourFinite

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SinSum.FourPlane
open FourCutoff

abbrev V := Fin 4 → ℤ

def zdot (h A : V) : ℤ := ∑ i, h i * A i
def rdot (h : V) (a : Fin 4 → ℝ) : ℝ := ∑ i, (h i : ℝ) * a i
def minor (h g : V) (i j : Fin 4) := h i*g j - h j*g i

theorem rdot_quad (h : FourFinite.Quad) (a : Fin 4 → ℝ) :
    rdot (FourFinite.asVec h) a = FourFinite.dotR a h := by
  simp [rdot, FourFinite.asVec, FourFinite.dotR, Fin.sum_univ_four]

theorem rdot_perm (h : V) (a : Fin 4 → ℝ) (e : Equiv.Perm (Fin 4)) :
    rdot (h ∘ e) (a ∘ e) = rdot h a := Equiv.sum_comp e (fun i => (h i : ℝ) * a i)

theorem zdot_perm (h A : V) (e : Equiv.Perm (Fin 4)) :
    zdot (h ∘ e) (A ∘ e) = zdot h A := Equiv.sum_comp e (fun i => h i * A i)

theorem impossible_of_nonnegative_row {h g : V} {a : Fin 4 → ℝ} (ha : Positive a)
    (hh : rdot h a = 0) (hg : rdot g a = 0) (u v : ℤ)
    (hp : ∀ i, 0 ≤ u*h i + v*g i) (hn : ∃ i, 0 < u*h i + v*g i) : False := by
  have sumpos : 0 < ∑ i, (((u*h i + v*g i : ℤ):ℝ) * a i) := by
    apply Finset.sum_pos'
    · exact fun i _ => mul_nonneg (by exact_mod_cast hp i) (ha i).le
    · obtain ⟨i,hi⟩ := hn
      exact ⟨i,Finset.mem_univ _,mul_pos (by exact_mod_cast hi) (ha i)⟩
  simp only [Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,mul_assoc,
    ← Finset.mul_sum] at sumpos
  change 0 < (u:ℝ)*rdot h a + (v:ℝ)*rdot g a at sumpos
  simp [hh,hg] at sumpos

private theorem cast_zdot (h A : V) : (zdot h A : ℝ) = ∑ i, (h i : ℝ)*(A i:ℝ) := by
  simp [zdot]

/-- Pivot in coordinates 0 and 1 of the trial basis, and in 2 and 3 of the
    relation rows. Both integer minors can be checked directly. -/
private theorem basis_front {h g A B : V} {a : Fin 4 → ℝ}
    (eA : zdot h A = 0) (eB : zdot h B = 0)
    (fA : zdot g A = 0) (fB : zdot g B = 0)
    (mAB : minor A B 0 1 ≠ 0) (mhg : minor h g 2 3 ≠ 0)
    (hh : rdot h a = 0) (hg : rdot g a = 0) :
    ∃ r s : ℝ, a = linearInput A B r s := by
  let D := (A 0:ℝ)*B 1-(A 1:ℝ)*B 0
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast mAB
  let r := (a 0*B 1 - a 1*B 0)/D
  let s := ((A 0:ℝ)*a 1-(A 1:ℝ)*a 0)/D
  let w (i : Fin 4) := a i - (r*A i + s*B i)
  have w0 : w 0 = 0 := by dsimp [w,r,s]; field_simp; dsimp [D]; ring
  have w1 : w 1 = 0 := by dsimp [w,r,s]; field_simp; dsimp [D]; ring
  have wz (k : V) (ka : rdot k a = 0) (kA : zdot k A = 0) (kB : zdot k B = 0) :
      (k 2 : ℝ)*w 2 + (k 3:ℝ)*w 3 = 0 := by
    have e1 := cast_zdot k A
    have e2 := cast_zdot k B
    rw [kA,Int.cast_zero] at e1
    rw [kB,Int.cast_zero] at e2
    have he : ∑ i, (k i : ℝ)*w i = 0 := by
      simp only [rdot, Fin.sum_univ_four] at ka
      simp only [Fin.sum_univ_four] at e1 e2 ⊢
      dsimp only [w]
      linear_combination ka + r*e1 + s*e2
    simpa [Fin.sum_univ_four,w0,w1] using he
  have wh := wz h hh eA eB
  have wg := wz g hg fA fB
  have hminor : (h 2:ℝ)*g 3-(h 3:ℝ)*g 2 ≠ 0 := by exact_mod_cast mhg
  have w2 : w 2 = 0 := by
    apply (mul_eq_zero.mp (show ((h 2:ℝ)*g 3-(h 3:ℝ)*g 2)*w 2 = 0 from ?_)).resolve_left hminor
    linear_combination (g 3:ℝ)*wh - (h 3:ℝ)*wg
  have w3 : w 3 = 0 := by
    apply (mul_eq_zero.mp (show ((h 2:ℝ)*g 3-(h 3:ℝ)*g 2)*w 3 = 0 from ?_)).resolve_left hminor
    linear_combination (h 2:ℝ)*wg - (g 2:ℝ)*wh
  refine ⟨r,s,?_⟩
  funext i
  change a i = r*A i + s*B i
  have : w i = 0 := by fin_cases i <;> assumption
  exact sub_eq_zero.mp this

/-- Semantic check for one reported plane. The table specifies a coordinate
    permutation putting the nonzero minors in the positions used above. -/
theorem basis_of_minors {h g A B : V} {a : Fin 4 → ℝ}
    (eA : zdot h A = 0) (eB : zdot h B = 0)
    (fA : zdot g A = 0) (fB : zdot g B = 0) (e : Equiv.Perm (Fin 4))
    (mAB : minor A B (e 0) (e 1) ≠ 0) (mhg : minor h g (e 2) (e 3) ≠ 0)
    (hh : rdot h a = 0) (hg : rdot g a = 0) : ∃ r s : ℝ, a = linearInput A B r s := by
  obtain ⟨r,s,hr⟩ := basis_front
    ((zdot_perm h A e).trans eA) ((zdot_perm h B e).trans eB)
    ((zdot_perm g A e).trans fA) ((zdot_perm g B e).trans fB) mAB mhg
    ((rdot_perm h a e).trans hh) ((rdot_perm g a e).trans hg)
  refine ⟨r,s,?_⟩
  funext i
  have hv := congrFun hr (e.symm i)
  simpa [linearInput,Function.comp_def] using hv

end SinSum.FourPlane
