import SinSum.TuplePolynomial
import SinSum.GridIdentity

/-! Reproduce with `lake env lean Examples.lean` from the Lean project.
The four output lines should be `true`, `(true, true)`, `true`, `false`. -/
open SinSum

-- The stationary-value annihilator for (1,3) is X² (X² − 64/27)².
#eval Coeffs.equal (TuplePolynomial.peakPolynomial (![1,3] : Fin 2 → ℕ))
  [0,0,4096/729,0,-128/27,0,1]

-- The one-frequency code uses (1+X²/4)² evaluated at 2 i M, together with a rational interval.
#eval let code := TuplePolynomial.peakCode (fun _ : Fin 1 => 1)
      (Coeffs.equal code.coeffs [1,0,1/2,0,1/16], decide (code.lower < 1 ∧ 1 < code.upper))

-- The identity holds everywhere. Changing its constant term makes the checker reject it.
#eval let x : IdentityGrid.Term (Fin 1) := .x 0
      (IdentityGrid.Term.sub (.mul (.add x (.c 1)) (.sub x (.c 1))) (.sub (.mul x x) (.c 1))).zeroCheck
#eval let x : IdentityGrid.Term (Fin 1) := .x 0
      (IdentityGrid.Term.sub (.mul (.add x (.c 1)) (.sub x (.c 1))) (.sub (.mul x x) (.c 2))).zeroCheck
