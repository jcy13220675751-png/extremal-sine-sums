import SinSum.MannLevels
import SinSum.PositiveTranslate
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! The finite torsion hitting systems for an algebraic level of an actual sine sum. -/
noncomputable section
open scoped BigOperators Polynomial ComplexConjugate Matrix
open Polynomial
namespace SinSum.Mann
open Fiber

abbrev RatLaurent (d : ℕ) := AddMonoidAlgebra ℚ (Fin d → ℤ)

private def evalChar {d : ℕ} (x : UnitAddTorus (Fin d)) : Multiplicative (Fin d → ℤ) →* ℂ where
  toFun u := circleChar (∑ j, u.toAdd j • x j)
  map_one' := by simp
  map_mul' u v := by
    change circleChar (∑ j, (u.toAdd j+v.toAdd j) • x j) = _
    simp only [add_smul,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

def evalLaurent {d : ℕ} (x : UnitAddTorus (Fin d)) : RatLaurent d →ₐ[ℚ] ℂ :=
  AddMonoidAlgebra.lift ℚ _ ℂ (evalChar x)

def sineLaurent {n d : ℕ} (B : IMat n d) : RatLaurent d :=
  ∑ i, (AddMonoidAlgebra.single (B i) 1 - AddMonoidAlgebra.single (-B i) 1)

def imaginaryValue (a : ℝ) : ℂ := 2*Complex.I*(a:ℂ)

private theorem imaginary_injective : Function.Injective imaginaryValue := by
  intro a b he
  exact Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) he)

theorem eval_sine_laurent {n d : ℕ} (B : IMat n d) (x : UnitAddTorus (Fin d)) :
    evalLaurent x (sineLaurent B) = imaginaryValue (torusWave B x) := by
  have negChar (z : UnitAddCircle) : circleChar (-z) = conj (circleChar z) := by
    change ((AddCircle.toCircle_addChar (-z) : Circle):ℂ) = _
    rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
    rfl
  unfold sineLaurent
  rw [map_sum]
  change _ = 2*Complex.I*((∑ i, (terms B x i).im:ℝ):ℂ)
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [evalLaurent,map_sub,AddMonoidAlgebra.lift_single,one_smul]
  change circleChar (∑ j, B i j • x j) - circleChar (∑ j, (-B i j) • x j) =
    2*Complex.I*((terms B x i).im:ℂ)
  simp only [neg_smul,Finset.sum_neg_distrib,negChar,Complex.sub_conj]
  change (((2*(terms B x i).im:ℝ):ℂ)*Complex.I) = _
  push_cast
  ring

def frequencies {d : ℕ} (L : RatLaurent d) : IMat L.support.card d :=
  fun i => (L.support.equivFin.symm i).val

def weights {d : ℕ} (L : RatLaurent d) (i : Fin L.support.card) : ℚ := L (frequencies L i)

theorem eval_catalogue {d : ℕ} (L : RatLaurent d) (x : UnitAddTorus (Fin d)) :
    ∑ i, (weights L i:ℂ)*terms (frequencies L) x i = evalLaurent x L := by
  let g (u : Fin d → ℤ) := (L u:ℂ)*circleChar (∑ j,u j • x j)
  change (∑ i, g (L.support.equivFin.symm i).val) = _
  calc
    _ = ∑ u : L.support,g u.val := L.support.equivFin.symm.sum_comp (fun u => g u.val)
    _ = ∑ u ∈ L.support,g u := Finset.sum_coe_sort _ _
    _ = evalLaurent x L := by rw [evalLaurent,AddMonoidAlgebra.lift_apply']; rfl

def levelLaurent {n d : ℕ} (B : IMat n d) (p : ℚ[X]) : RatLaurent d := aeval (sineLaurent B) p

theorem eval_level_laurent {n d : ℕ} (B : IMat n d) (p : ℚ[X]) (x : UnitAddTorus (Fin d)) :
    evalLaurent x (levelLaurent B p) = aeval (imaginaryValue (torusWave B x)) p := by
  rw [levelLaurent, ← aeval_algHom_apply, eval_sine_laurent]

private theorem finite_sine_values {n d : ℕ} (B : IMat n d) (p : ℚ[X]) (hp : p ≠ 0) :
    let L := levelLaurent B p
    (torusWave B '' {x | ∑ i,(weights L i:ℂ)*terms (frequencies L) x i = 0}).Finite := by
  classical
  dsimp only
  have hfin : (p.rootSet ℂ).Finite := by rw [rootSet_def]; exact Finset.finite_toSet _
  apply (hfin.preimage imaginary_injective.injOn).subset
  rintro _ ⟨x,hx,rfl⟩
  apply (mem_rootSet_of_ne hp).mpr
  simpa only [Set.mem_setOf_eq,eval_catalogue,eval_level_laurent] using hx

/-- A rational annihilator of 2iy gives actual integer hitting systems
for the level y of the sine sum, with no ambient finite-range assumption. -/
theorem sine_level_iff_hits {n d : ℕ} (B : IMat n d) (p : ℚ[X]) (hp : p ≠ 0)
    (y : ℝ) (hy : aeval (imaginaryValue y) p = 0) (v : Fin d → ℤ) :
    let L := levelLaurent B p
    (∃ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t=0) ∧ torusWave B (ray v t)=y) ↔
      ∃ P ∈ patterns (weights L), ∃ u ∈ selectedNumerators (frequencies L) P (torusWave B) y,
        Torsion.Hits (equationRows (frequencies L) P *ᵥ v) (targetDenominator (frequencies L) P) u := by
  let L := levelLaurent B p
  dsimp only
  rw [← circle_torsion_level_iff_hits (weights L) (frequencies L) (torusWave B) y (finite_sine_values B p hp) v]
  constructor
  · rintro ⟨t,ht,hv⟩
    exact ⟨t,ht,by rw [eval_catalogue,eval_level_laurent,hv,hy],hv⟩
  · rintro ⟨t,ht,_,hv⟩
    exact ⟨t,ht,hv⟩

theorem imaginary_algebraic {y : ℝ} (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (imaginaryValue y) := by
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨X^2+1,?_,by simp [Complex.I_sq]⟩
    intro h
    have e := congrArg (fun p : ℚ[X] => p.eval 0) h
    norm_num at e
  have hreal : IsAlgebraic ℚ (y:ℂ) := hy.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  exact ((isAlgebraic_nat (R := ℚ) (A := ℂ) 2).mul hI).mul hreal

/-- This gives a rational annihilator for every specified real algebraic level. -/
def sineMinpoly (y : ℝ) := minpoly ℚ (imaginaryValue y)

theorem sineMinpoly_ne_zero {y : ℝ} (hy : IsAlgebraic ℚ y) : sineMinpoly y ≠ 0 :=
  minpoly.ne_zero (imaginary_algebraic hy).isIntegral

theorem algebraic_sine_level_iff_hits {n d : ℕ} (B : IMat n d) (y : ℝ)
    (hy : IsAlgebraic ℚ y) (v : Fin d → ℤ) :
    let L := levelLaurent B (sineMinpoly y)
    (∃ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t=0) ∧ torusWave B (ray v t)=y) ↔
      ∃ P ∈ patterns (weights L), ∃ u ∈ selectedNumerators (frequencies L) P (torusWave B) y,
        Torsion.Hits (equationRows (frequencies L) P *ᵥ v) (targetDenominator (frequencies L) P) u :=
  sine_level_iff_hits B _ (sineMinpoly_ne_zero hy) y (minpoly.aeval _ _) v

theorem targetDenominator_pos {r d : ℕ} (A : IMat r d) (P : Pattern (Fin r)) :
    0 < targetDenominator A P := Nat.mul_pos (clearing_pos _) (Nat.mul_pos (clearing_pos _) (primorial_pos _))

theorem wave_scaled {n d : ℕ} (B : IMat n d) (a : ℤ) (x : UnitAddTorus (Fin d)) :
    torusWave (a • B) x = torusWave B (a • x) := by
  change (∑ i,(circleChar (torusMap (a • B) x i)).im) =
    ∑ i,(circleChar (torusMap B (a • x) i)).im
  rw [torusMap_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  change (∑ j,(a*B i j) • x j)=a • ∑ j,B i j • x j
  simp only [Finset.smul_sum,mul_smul]

/-- A screened nonzero level has nonzero image direction for every
integer ray with nonzero sine frequencies. This discharges the condition
needed for the local avoidance tests. -/
theorem selected_sine_image_ne_zero {n d : ℕ} (B : IMat n d) (p : ℚ[X]) (hp : p≠0)
    (y : ℝ) (hy0 : y≠0) (v : Fin d → ℤ) (hv : ∀ i, (B *ᵥ v) i ≠ 0)
    (P : Pattern (Fin (levelLaurent B p).support.card)) (hP : P ∈ patterns (weights (levelLaurent B p)))
    (u : Fin ((levelLaurent B p).support.card * (levelLaurent B p).support.card) → ℤ)
    (hu : u ∈ selectedNumerators (frequencies (levelLaurent B p)) P (torusWave B) y) :
    equationRows (frequencies (levelLaurent B p)) P *ᵥ v ≠ 0 := by
  classical
  let L := levelLaurent B p
  let D := equationRows (frequencies L) P
  let K := clearing D
  obtain ⟨r,hr,_⟩ := Finset.mem_image.mp hu
  let x := gridPoint r
  have ht : torusMap D x ∈ selectedTargets (frequencies L) P (torusWave B) y :=
    Finset.mem_image.mpr ⟨r,hr,rfl⟩
  have hv' (i : Fin n) : (((K:ℤ) • B) *ᵥ v) i ≠ 0 := by
    rw [Matrix.smul_mulVec]
    exact mul_ne_zero (by exact_mod_cast (clearing_pos D).ne') (hv i)
  refine nonzero_image_of_constant_fiber ((K:ℤ) • B) D v hv' x hy0 ?_
  intro z hz
  rw [wave_scaled]
  exact ((selectedTarget_iff (weights L) (frequencies L) P hP (torusWave B) y
    (finite_sine_values B p hp) z).mp (hz ▸ ht)).2

end SinSum.Mann
