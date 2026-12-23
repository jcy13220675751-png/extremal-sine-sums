import SinSum.HornerGrid
import SinSum.PatternArithmetic

/-! Rational data and one root-isolation certificate determine the universal torsion alternative. -/
open scoped Polynomial Matrix
open Polynomial
namespace SinSum.Mann

/-- Input data certify a nonzero real root of the rational polynomial evaluated at 2 i y. -/
def CertifiedRoot (cs : List ℚ) (l u : ℚ) : Prop :=
  ∃ y : ℝ, Grid.Isolates (coefficientPolynomial cs) y l u ∧
    y ≠ 0 ∧ aeval (imaginaryValue y) (coefficientPolynomial cs)=0

private theorem valid_block {r : ℕ} (c : Fin r → ℚ) (P : Pattern (Fin r)) :
    patternCheck c P=true ↔ P ∈ patterns c := by
  classical
  simp only [patternCheck_spec,patterns,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Root isolation enters only in the proposition certifying the termination of rational bisection. -/
private def isolatedGridTest {n d : ℕ} (B : IMat n d) (cs : List ℚ) (l u : ℚ)
    (h : CertifiedRoot cs l u) :
    let L := rawHorner B cs
    let A := rawFrequencies L
    (P : Pattern (Fin L.length)) → patternCheck (rawWeights L) P=true →
    (v : Fin d → Fin (targetDenominator A P)) → gridInFiber (equationRows A P) (labelOrder (Fin L.length))
      (equationNumerators P) (clearing (equationRows A P)) v=true → Bool := by
  intro L A P hP v he
  let k := Mann.clearing (equationRows A P)
  let w (i : Fin n) := (k:ℤ)*(B *ᵥ (fun j => ((v j).val:ℤ))) i
  exact Grid.compare (targetDenominator A P) w l u (by
    obtain ⟨y,sep,_,_⟩ := h
    apply Grid.root_comparison_terminates (targetDenominator_pos A P) w sep
    change aeval (imaginaryValue (Grid.exactValue _ (fun i => (k:ℤ)*(B *ᵥ (fun j => ((v j).val:ℤ))) i))) _ = 0
    rw [Grid.grid_torusWave]
    exact raw_grid_root B cs P ((valid_block _ P).mp hP) v he)

/-- The only runtime inputs are the integer frequency matrix, rational coefficient list,
and rational interval endpoints. The proof of root isolation is erased. -/
def torsionAvoidanceCheck {n d : ℕ} (B : IMat n d) (cs : List ℚ) (l u : ℚ)
    (h : CertifiedRoot cs l u) : Bool :=
  let L := rawHorner B cs
  LocalDigits.coneListCheck B (buildCatalogue (rawFrequencies L) (patternCheck (rawWeights L))
    (isolatedGridTest B cs l u h))

/-- A certified positive-cone direction misses all torsion points of the chosen level exactly
when the finite rational and integer decision returns true. -/
theorem torsionAvoidanceCheck_correct {n d : ℕ} (B : IMat n d) (cs : List ℚ) (l u : ℚ)
    (h : CertifiedRoot cs l u) {y : ℝ} (sep : Grid.Isolates (coefficientPolynomial cs) y l u)
    (hy : aeval (imaginaryValue y) (coefficientPolynomial cs)=0) :
    torsionAvoidanceCheck B cs l u h = true ↔ ∃ z : Fin d → ℤ,
      (∀ i,0<(B *ᵥ z) i) ∧ NoTorsionLevel B y z := by
  have hEq : h.choose=y := ((h.choose_spec.1.separates _ hy).mp ((sep.separates _ hy).mpr rfl)).symm
  rw [←hEq]
  exact hornerCheckWith_correct B cs l u h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2 _ (valid_block _)

theorem torsionAvoidanceCheck_all {n d : ℕ} (B : IMat n d) (cs : List ℚ) (l u : ℚ)
    (h : CertifiedRoot cs l u) {y : ℝ} (sep : Grid.Isolates (coefficientPolynomial cs) y l u)
    (hy : aeval (imaginaryValue y) (coefficientPolynomial cs)=0) :
    torsionAvoidanceCheck B cs l u h = false ↔ ∀ z : Fin d → ℤ, (∀ i,0<(B *ᵥ z) i) →
      ∃ t : UnitAddCircle, (∃ q : ℕ,0<q ∧ (q:ℤ) • t=0) ∧ torusWave B (ray z t)=y := by
  rw [←Bool.not_eq_true,torsionAvoidanceCheck_correct B cs l u h sep hy]
  constructor
  · intro hh z hz; by_contra hn; exact hh ⟨z,hz,hn⟩
  · rintro hh ⟨z,hz,hn⟩; exact hn (hh z hz)

end SinSum.Mann
