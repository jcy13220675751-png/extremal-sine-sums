module

public import SinSum.OptimizerSearch
public import SinSum.ReducedRootArithmetic
public import SinSum.DepthOne
public import SinSum.TuplePolynomial

@[expose] public section

/-! The terminating, oracle-free positive-integer optimizer search. Its only
runtime input is n. The answer includes one minimizing tuple and a rational
polynomial and interval defining its exact real peak. -/
open Polynomial
namespace SinSum.FiniteOptimizer
open Moments TorusGrid RootInterval RawLower TuplePolynomial OptimizerSearch

theorem positive_at {n : ℕ} (hn : 0<n) (k : ℕ) : peak (ofNat (decodeTuple n k))≠0 := by
  apply (Descent.peak_strictly_positive hn ?_).ne'
  intro i
  change (0:ℝ)<(decodeTuple n k i:ℝ)
  exact_mod_cast decodeTuple_pos n k i

theorem root_at {n : ℕ} (a : Fin n→ℕ) :
    aeval (peak (ofNat a)) (Mann.coefficientPolynomial (peakPolynomial a))=0 := by
  simpa only [←maximum_column a] using (peakPolynomial_spec a).2

def arithmetic {n : ℕ} (a : Fin n→ℕ) : Arithmetic (rawDegree (peakPolynomial a)-1) :=
  arithmeticOfRoot (peakPolynomial a) (windows (column a)) (peakPolynomial_spec a).1
    ⟨peak (ofNat a),windows_fixed a,root_at a⟩

private theorem arithmetic_valid {n : ℕ} (a : Fin n→ℕ) : Valid (arithmetic a) (peak (ofNat a)) :=
  arithmeticOfRoot_valid (peakPolynomial a) (windows (column a)) (peakPolynomial_spec a).1
    (windows_fixed a) (root_at a)

/-- Check the candidate with tuple index k and finite certificate bound cap. -/
def test {n : ℕ} (hn : 0<n) (k cap : ℕ) : Bool :=
  let a := decodeTuple n k
  let D := peakCode a
  lowerCheckDepth n (arithmetic a) D.coeffs D.lower D.upper
    (LevelCode.certified (peakCode_spec a) (positive_at hn k)) cap

theorem test_complete {n : ℕ} (hn : 0<n) (k : ℕ) :
    (∃ cap,test hn k cap=true) ↔ peak (ofNat (decodeTuple n k))≤M n := by
  let a := decodeTuple n k
  let D := peakCode a
  have rep := peakCode_spec a
  exact lowerCheckDepth_iff hn (arithmetic_valid a) (positive_at hn k) D.coeffs D.lower D.upper
    (LevelCode.certified rep (positive_at hn k)) rep.1 rep.2

/-- An exact minimizing frequency tuple and an isolated real algebraic value,
computed using rational and integer arithmetic. -/
def solve (n : ℕ) (hn : 0<n) : Result n :=
  run peakPolynomial peakPolynomial_spec (test hn) (test_complete hn)

theorem solve_correct (n : ℕ) (hn : 0<n) : (solve n hn).correct :=
  run_correct peakPolynomial peakPolynomial_spec (test hn) (test_complete hn)

end SinSum.FiniteOptimizer
