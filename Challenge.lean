module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi

public section

/-!
# Extremal sine sums with positive frequencies

For a positive real tuple, take the supremum over the entire real line of
the sum of its sine waves. The infimum over tuples is denoted by m. The
two claims concern attainment, algebraic isolation, the exact set of
minimizers, and finite moment bounds converging to the infimum.

All mathematical objects in the statements are defined locally or drawn
from Mathlib. The first statement specifies the existence of finite data.
The second gives the bounds at each positive order.
-/

open scoped BigOperators

/-- The optimum over all positive real frequencies, with repetitions allowed, is
attained by positive integers. It is the unique real root in a rational closed
interval of a nonzero polynomial over the rationals, and lies in the interior.
The entire set of minimizers in the positive orthant is a finite union of
solution spaces of homogeneous systems with integer coefficients. -/
theorem SinSum.exact_minimum (n : ℕ) (hn : 0 < n) :
    let peak (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m := sInf (peak '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    ∃ (b : Fin n → ℕ) (p : Polynomial ℚ) (l u : ℚ) (systems : List (List (Fin n → ℤ))),
      (∀ i, 0 < b i) ∧ peak (fun i => (b i : ℝ)) = m ∧
      p ≠ 0 ∧ (l : ℝ) < m ∧ m < (u : ℝ) ∧ Polynomial.aeval m p = 0 ∧
      (∀ z : ℝ, (l : ℝ) ≤ z → z ≤ (u : ℝ) → Polynomial.aeval z p = 0 → z = m) ∧
      ∀ a : Fin n → ℝ, (∀ i, 0 < a i) →
        (peak a = m ↔ ∃ rows ∈ systems, ∀ h ∈ rows, ∑ i, (h i : ℝ) * a i = 0) := by
  sorry

/-- At order r we minimize a signed constant coefficient over the finite box
of positive integer tuples with entries at most n times (2r) to the power
n − 1. An index of value j represents frequency j + 1. The normalized
roots converge to the infimum and enclose it with an explicit error factor
at every positive order. -/
theorem SinSum.moment_enclosure (n : ℕ) (hn : 0 < n) :
    let peak (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m := sInf (peak '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let height (r : ℕ) := n * (2 * r) ^ (n - 1)
    let score (r : ℕ) (b : Fin n → Fin (height r - 1 + 1)) :=
      let k (i : Fin n) : ℤ := ((b i).val + 1 : ℕ)
      let p : LaurentPolynomial ℤ := ∑ i, (LaurentPolynomial.T (k i) - LaurentPolynomial.T (-k i))
      (-1 : ℤ) ^ r * (p ^ (2 * r)).coeff 0
    let least (r : ℕ) := Finset.univ.inf' Finset.univ_nonempty (score r)
    let lower (r : ℕ) := (1 / 2 : ℝ) * (least r : ℝ) ^ (((2 * r : ℕ) : ℝ)⁻¹)
    Filter.Tendsto lower Filter.atTop (nhds m) ∧
    ∀ r : ℕ, 0 < r →
      lower r ≤ m ∧ m ≤ ((2 * r + 1 : ℕ) : ℝ) ^ ((n : ℝ) / ((2 * r : ℕ) : ℝ)) * lower r := by
  sorry
