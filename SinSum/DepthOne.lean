module

public import SinSum.LowerSearch

@[expose] public section

/-! A depth budget for the arithmetic lower-bound search. The dimension-zero
children of a line have no admissible directions when the frequency tuple is
nonempty. Consequently the line check can evaluate its local evidence and return
without making another recursive call. -/
open scoped BigOperators Matrix Polynomial
open Polynomial
namespace SinSum.RawLower
open Mann Descent
variable {m n d : ℕ}

private theorem bounded_zero (hn : 0<n) (a : Arithmetic m) (cs : List ℚ)
    (l u : ℚ) (cert : CertifiedRoot cs l u) (cap : ℕ) (B : IMat n 0) :
    bounded a cs l u cert cap 0 B=true := by
  have noDirection : torsionAvoidanceCheck B cs l u cert=false := by
    apply (torsionAvoidanceCheck_all B cs l u cert cert.choose_spec.1 cert.choose_spec.2.2).mpr
    intro z hz
    have h := hz ⟨0,hn⟩
    simp [Matrix.mulVec,dotProduct] at h
  simp [bounded,noDirection]

/-- Inspect the local certificate, using `child` for its finite list of cuts. -/
def depthStep (a : Arithmetic m) (cs : List ℚ) (l u : ℚ)
    (cert : CertifiedRoot cs l u) (cap : ℕ) (B : IMat n (d+1)) (child : Cut d → Bool) : Bool :=
  if torsionAvoidanceCheck B cs l u cert=false then true else
    (List.range cap).any fun code => match checkedCode a B code with
      | none => false
      | some cuts => cuts.all child

/-- Each recursive child consumes one unit of `fuel`. A line evaluates its
local evidence immediately. If a higher-dimensional node runs out of fuel,
the caller's chosen flag is returned. -/
def checkWithDepth (a : Arithmetic m) (cs : List ℚ) (l u : ℚ)
    (cert : CertifiedRoot cs l u) (cap : ℕ) (exhausted : Bool) :
    (fuel d : ℕ) → IMat n d → Bool
  | _,0,_ => true
  | _,1,B => depthStep a cs l u cert cap B (fun _ => true)
  | 0,_+2,_ => exhausted
  | fuel+1,d+2,B => depthStep a cs l u cert cap B (fun k =>
      checkWithDepth a cs l u cert cap exhausted fuel (d+1) (B*cutMatrix k.row k.pivot))

/-- With `d-1` available recursive edges, the depth-limited checker gives
exactly the same Boolean as the original at every node and certificate cap,
for either choice of the exhaustion flag. This covers unsuccessful checks too. -/
theorem checkWithDepth_eq_bounded (hn : 0<n) (a : Arithmetic m) (cs : List ℚ)
    (l u : ℚ) (cert : CertifiedRoot cs l u) (cap : ℕ) (exhausted : Bool)
    (fuel d : ℕ) (hf : d-1≤fuel) (B : IMat n d) :
    checkWithDepth a cs l u cert cap exhausted fuel d B = bounded a cs l u cert cap d B := by
  have line (f : ℕ) (A : IMat n 1) :
      checkWithDepth a cs l u cert cap exhausted f 1 A = bounded a cs l u cert cap 1 A := by
    have heq := congrArg (depthStep a cs l u cert cap A)
      (funext fun (k : Cut 0) => (bounded_zero hn a cs l u cert cap (A*cutMatrix k.row k.pivot)).symm)
    cases f <;> exact heq
  induction fuel generalizing d with
  | zero =>
    cases d with
    | zero => exact (bounded_zero hn a cs l u cert cap B).symm
    | succ d => cases d with
      | zero => exact line 0 B
      | succ d => omega
  | succ f ih =>
    cases d with
    | zero => exact (bounded_zero hn a cs l u cert cap B).symm
    | succ d => cases d with
      | zero => exact line _ B
      | succ d =>
        change depthStep a cs l u cert cap B _ = depthStep a cs l u cert cap B _
        apply congrArg (depthStep a cs l u cert cap B)
        exact funext fun k => ih (d+1) (by omega) (B*cutMatrix k.row k.pivot)

/-- The root check starts at dimension `n` with at most `n-1` recursive edges. -/
def lowerCheckDepth (n : ℕ) (a : Arithmetic m) (cs : List ℚ) (l u : ℚ)
    (cert : CertifiedRoot cs l u) (cap : ℕ) : Bool :=
  checkWithDepth a cs l u cert cap false (n-1) n (1 : IMat n n)

theorem lowerCheckDepth_eq {n : ℕ} (hn : 0<n) (a : Arithmetic m) (cs : List ℚ)
    (l u : ℚ) (cert : CertifiedRoot cs l u) (cap : ℕ) :
    lowerCheckDepth n a cs l u cert cap = lowerCheck n a cs l u cert cap :=
  checkWithDepth_eq_bounded hn a cs l u cert cap false (n-1) n le_rfl _

theorem lowerCheckDepth_iff {n : ℕ} (hn : 0<n) {a : Arithmetic m} {x : ℝ}
    (valid : Valid a x) (hx : x≠0) (cs : List ℚ) (l u : ℚ)
    (cert : CertifiedRoot cs l u) (sep : Grid.Isolates (coefficientPolynomial cs) x l u)
    (root : aeval (imaginaryValue x) (coefficientPolynomial cs)=0) :
    (∃ cap,lowerCheckDepth n a cs l u cert cap=true) ↔ x≤M n := by
  simpa only [lowerCheckDepth_eq hn] using lowerCheck_iff hn valid hx cs l u cert sep root

end SinSum.RawLower
