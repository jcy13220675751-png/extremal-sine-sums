module

public import SinSum.FinitePatterns
public import SinSum.HornerTerms

@[expose] public section

/-! Executable catalogue assembly from rational coefficient lists and certified finite grid tests. -/
open scoped BigOperators Polynomial Matrix
open Polynomial
namespace SinSum.Mann
open Fiber LocalDigits

theorem raw_finite_image {n d : ℕ} (B : IMat n d) (cs : List ℚ) (hp : coefficientPolynomial cs ≠ 0) :
    let L := rawHorner B cs
    (torusWave B '' {x | ∑ i, (rawWeights L i:ℂ)*terms (rawFrequencies L) x i=0}).Finite := by
  classical
  dsimp only
  have hfin : ((coefficientPolynomial cs).rootSet ℂ).Finite := by rw [rootSet_def]; exact Finset.finite_toSet _
  have hin : Function.Injective imaginaryValue := by
    intro a b he
    exact Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) he)
  apply (hfin.preimage hin.injOn).subset
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_rootSet_of_ne hp).mpr ((rational_row_evaluation B cs x).symm.trans hx)

theorem raw_grid_root {n d : ℕ} (B : IMat n d) (cs : List ℚ) :
    let L := rawHorner B cs
    let c := rawWeights L
    let A := rawFrequencies L
    ∀ (P : Pattern (Fin L.length)), P ∈ patterns c →
      ∀ v : Fin d → Fin (targetDenominator A P),
      gridInFiber (equationRows A P) (labelOrder (Fin L.length)) (equationNumerators P) (clearing (equationRows A P)) v=true →
      aeval (imaginaryValue (torusWave B ((clearing (equationRows A P):ℤ) • gridPoint v))) (coefficientPolynomial cs)=0 := by
  intro L c A P hP v hv
  rw [←rational_row_evaluation B cs]
  apply zero_of_equation c A P hP
  exact (gridInFiber_correct (equationRows A P) (primorial_pos _) _ (clearing_pos _) v).mp hv

/-- A numerical test of a fixed finite catalogue is sufficient when its pattern and grid decisions
match the rational block relations and the specified algebraic root. -/
theorem rawCatalogue_correct {n d : ℕ} (B : IMat n d) (cs : List ℚ) (hp : coefficientPolynomial cs ≠ 0)
    (y : ℝ) (hy0 : y≠0) (hy : aeval (imaginaryValue y) (coefficientPolynomial cs) = 0) :
    let L := rawHorner B cs
    let c := rawWeights L
    let A := rawFrequencies L
    ∀ (valid : Pattern (Fin L.length) → Bool) (hvalid : ∀ P, valid P=true ↔ P ∈ patterns c)
      (test : (P : Pattern (Fin L.length)) → valid P=true → (v : Fin d → Fin (targetDenominator A P)) →
        gridInFiber (equationRows A P) (labelOrder (Fin L.length)) (equationNumerators P) (clearing (equationRows A P)) v=true → Bool),
      (∀ P hv v he, test P hv v he=true ↔ torusWave B ((clearing (equationRows A P):ℤ) • gridPoint v)=y) →
      (coneListCheck B (buildCatalogue A valid test) = true ↔
        ∃ z : Fin d → ℤ, (∀ i,0<(B *ᵥ z) i) ∧ NoTorsionLevel B y z) := by
  intro L c A valid hvalid test htest
  have mem := mem_buildCatalogue c A (torusWave B) y valid hvalid test htest
  have hp' a (ha : a ∈ buildCatalogue A valid test) : 0<a.order := by
    obtain ⟨P,_,u,_,rfl⟩ := (mem a).mp ha
    exact targetDenominator_pos A P
  have hit (z : Fin d → ℤ) : (∃ t : UnitAddCircle, (∃ q : ℕ,0<q ∧ (q:ℤ) • t=0) ∧ torusWave B (ray z t)=y) ↔
      ∃ P ∈ patterns c, ∃ u ∈ selectedNumerators A P (torusWave B) y,
        Torsion.Hits (equationRows A P *ᵥ z) (targetDenominator A P) u := by
    rw [←circle_torsion_level_iff_hits c A (torusWave B) y (raw_finite_image B cs hp) z]
    constructor
    · rintro ⟨t,ht,hv⟩
      exact ⟨t,ht,(rational_row_evaluation B cs _).trans (hv ▸ hy),hv⟩
    · rintro ⟨t,ht,_,hv⟩; exact ⟨t,ht,hv⟩
  have nz (z : Fin d → ℤ) (hz : ∀ i,0<(B *ᵥ z) i) (P) (hP : P ∈ patterns c)
      (u) (hu : u ∈ selectedNumerators A P (torusWave B) y) : equationRows A P *ᵥ z ≠ 0 := by
    let D := equationRows A P
    let K := clearing D
    obtain ⟨r,hr,_⟩ := Finset.mem_image.mp hu
    let x := gridPoint r
    have hm : torusMap D x ∈ selectedTargets A P (torusWave B) y := Finset.mem_image.mpr ⟨r,hr,rfl⟩
    have hdir (i : Fin n) : (((K:ℤ) • B) *ᵥ z) i ≠ 0 := by
      rw [Matrix.smul_mulVec]
      exact mul_ne_zero (by exact_mod_cast (clearing_pos D).ne') (hz i).ne'
    refine nonzero_image_of_constant_fiber ((K:ℤ) • B) D z hdir x hy0 ?_
    intro w he; rw [wave_scaled]
    exact ((selectedTarget_iff c A P hP (torusWave B) y (raw_finite_image B cs hp) w).mp (he ▸ hm)).2
  refine (coneListCheck_correct (fun i j => B i j) _ hp').trans ?_
  constructor
  · rintro ⟨z,hz,h⟩; refine ⟨z,hz,fun he => ?_⟩
    obtain ⟨P,hP,u,hu,hh⟩ := (hit z).mp he
    exact (h _ ((mem _).mpr ⟨P,hP,u,hu,rfl⟩)).2 hh
  · rintro ⟨z,hz,h⟩; refine ⟨z,hz,fun a ha => ?_⟩
    obtain ⟨P,hP,u,hu,rfl⟩ := (mem a).mp ha
    exact ⟨nz z hz P hP u hu,fun hh => h ((hit z).mpr ⟨P,hP,u,hu,hh⟩)⟩

end SinSum.Mann
