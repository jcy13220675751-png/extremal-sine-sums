import SinSum.HornerDecision
import SinSum.GridNumerics

/-! Numeric real-root selection on the finite character catalogue. -/
open scoped BigOperators Polynomial Matrix
open Polynomial
namespace SinSum.Mann
open Fiber LocalDigits

private def gridDir {n d r N : ℕ} (B : IMat n d) (A : IMat r d) (P : Pattern (Fin r)) (v : Fin d → Fin N) :
    Fin n → ℤ := fun i => (clearing (equationRows A P):ℤ)*(B *ᵥ (fun j => ((v j).val:ℤ))) i

private theorem gridRoot {n d : ℕ} (B : IMat n d) (cs : List ℚ) :
    let L := rawHorner B cs
    let c := rawWeights L
    let A := rawFrequencies L
    ∀ (P : Pattern (Fin L.length)), P ∈ patterns c → ∀ v : Fin d → Fin (targetDenominator A P),
      gridInFiber (equationRows A P) (labelOrder (Fin L.length)) (equationNumerators P) (clearing (equationRows A P)) v=true →
      aeval (imaginaryValue (Grid.exactValue (targetDenominator A P) (gridDir B A P v))) (coefficientPolynomial cs)=0 := by
  intro L c A P hP v hv
  unfold gridDir
  rw [Grid.grid_torusWave]
  exact raw_grid_root B cs P hP v hv

/-- A comparison at a valid, congruent point in a certified isolating interval. -/
def gridRootTest {n d : ℕ} (B : IMat n d) (cs : List ℚ) (l u : ℚ) {y : ℝ}
    (sep : Grid.Isolates (coefficientPolynomial cs) y l u)
    (valid : Pattern (Fin (rawHorner B cs).length) → Bool)
    (hvalid : ∀ P,valid P=true ↔ P ∈ patterns (rawWeights (rawHorner B cs))) :
    let L := rawHorner B cs
    let A := rawFrequencies L
    (P : Pattern (Fin L.length)) → valid P=true → (v : Fin d → Fin (targetDenominator A P)) →
      gridInFiber (equationRows A P) (labelOrder (Fin L.length)) (equationNumerators P) (clearing (equationRows A P)) v=true → Bool := by
  intro L A P hP v hv
  let N := targetDenominator A P
  let w := gridDir B A P v
  exact Grid.compare N w l u (Grid.root_comparison_terminates (targetDenominator_pos A P) w sep
    (gridRoot B cs P ((hvalid P).mp hP) v hv))

/-- Executable arithmetic checker with a supplied finite test for the rational character blocks. -/
def hornerCheckWith {n d : ℕ} (B : IMat n d) (cs : List ℚ) (l u : ℚ) {y : ℝ}
    (sep : Grid.Isolates (coefficientPolynomial cs) y l u)
    (valid : Pattern (Fin (rawHorner B cs).length) → Bool)
    (hvalid : ∀ P,valid P=true ↔ P ∈ patterns (rawWeights (rawHorner B cs))) : Bool :=
  coneListCheck B (buildCatalogue (rawFrequencies (rawHorner B cs)) valid (gridRootTest B cs l u sep valid hvalid))

theorem hornerCheckWith_correct {n d : ℕ} (B : IMat n d) (cs : List ℚ) (l u : ℚ) {y : ℝ}
    (sep : Grid.Isolates (coefficientPolynomial cs) y l u) (hy0 : y≠0)
    (hy : aeval (imaginaryValue y) (coefficientPolynomial cs)=0)
    (valid : Pattern (Fin (rawHorner B cs).length) → Bool)
    (hvalid : ∀ P,valid P=true ↔ P ∈ patterns (rawWeights (rawHorner B cs))) :
    hornerCheckWith B cs l u sep valid hvalid = true ↔ ∃ z : Fin d → ℤ,
      (∀ i,0<(B *ᵥ z) i) ∧ NoTorsionLevel B y z := by
  have hn : coefficientPolynomial cs≠0 := by intro h; exact sep.left_ne (by rw [h,map_zero])
  apply rawCatalogue_correct B cs hn y hy0 hy valid hvalid
  intro P hP v hv
  let A := rawFrequencies (rawHorner B cs)
  rw [gridRootTest]
  change Grid.compare (targetDenominator A P) (gridDir B A P v) l u _=true ↔ _
  rw [Grid.compare_root_spec (targetDenominator_pos A P) (gridDir B A P v) sep
    (gridRoot B cs P ((hvalid P).mp hP) v hv)]
  unfold gridDir
  rw [Grid.grid_torusWave]

end SinSum.Mann
