import SinSum.SineMann

/-! Rational Laurent term lists for evaluating an input polynomial at the sine character sum. -/
open scoped BigOperators Polynomial ComplexConjugate
open Polynomial
namespace SinSum.Mann
abbrev RawTerm (d : ℕ) := ℚ × (Fin d → ℤ)

/-- Increasing-order rational coefficients are the input polynomial format. -/
noncomputable def coefficientPolynomial : List ℚ → ℚ[X]
  | [] => 0
  | c::cs => C c + X*coefficientPolynomial cs

private def multTerm {d : ℕ} (a b : RawTerm d) : RawTerm d := (a.1*b.1,a.2+b.2)

private def termsMul {d : ℕ} (a b : List (RawTerm d)) := a.flatMap (fun t => b.map (multTerm t))

private def rawSine {n d : ℕ} (B : IMat n d) : List (RawTerm d) :=
  (List.ofFn B).flatMap (fun h => [(1,h),(-1,-h)])

def rawHorner {n d : ℕ} (B : IMat n d) : List ℚ → List (RawTerm d)
  | [] => []
  | c::cs => (c,0) :: termsMul (rawSine B) (rawHorner B cs)

private noncomputable def evalTerm {d : ℕ} (x : UnitAddTorus (Fin d)) (a : RawTerm d) :=
  (a.1:ℂ)*circleChar (∑ j, a.2 j • x j)

private noncomputable def rawEval {d : ℕ} (x : UnitAddTorus (Fin d)) (L : List (RawTerm d)) :=
  (L.map (evalTerm x)).sum

private theorem eval_multTerm {d : ℕ} (x : UnitAddTorus (Fin d)) (a b : RawTerm d) :
    evalTerm x (multTerm a b) = evalTerm x a*evalTerm x b := by
  simp [evalTerm,multTerm,add_smul,Finset.sum_add_distrib,AddChar.map_add_eq_mul]; ring

private theorem rawEval_mul {d : ℕ} (x : UnitAddTorus (Fin d)) (L M : List (RawTerm d)) :
    rawEval x (termsMul L M) = rawEval x L * rawEval x M := by
  induction L with
  | nil => simp [rawEval,termsMul]
  | cons a L ih =>
    change rawEval x (M.map (multTerm a) ++ termsMul L M) = (evalTerm x a+rawEval x L)*rawEval x M
    have h (A C : List (RawTerm d)) : rawEval x (A++C) = rawEval x A+rawEval x C := by simp [rawEval]
    rw [h,ih,add_mul]
    congr 1
    clear ih
    induction M with
    | nil => simp [rawEval]
    | cons b M im =>
      change evalTerm x (multTerm a b)+rawEval x (M.map (multTerm a)) = evalTerm x a*(evalTerm x b+rawEval x M)
      rw [eval_multTerm,im,mul_add]

private theorem rawEval_sine {n d : ℕ} (B : IMat n d) (x : UnitAddTorus (Fin d)) :
    rawEval x (rawSine B) = imaginaryValue (torusWave B x) := by
  let val (h : Fin d → ℤ) := circleChar (∑ j, h j • x j)
  have negChar (z : UnitAddCircle) : circleChar (-z) = conj (circleChar z) := by
    change ((AddCircle.toCircle_addChar (-z) : Circle):ℂ) = _
    rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]; rfl
  have eh (h : Fin d → ℤ) : evalTerm x (1,h) + evalTerm x (-1,-h) = 2*Complex.I*((val h).im:ℂ) := by
    simp only [evalTerm,val,Rat.cast_one,one_mul,Rat.cast_neg,neg_mul,Pi.neg_apply,neg_smul,
      Finset.sum_neg_distrib,negChar,←sub_eq_add_neg,Complex.sub_conj]
    push_cast; ring
  have eqsum (L : List (Fin d → ℤ)) :
      rawEval x (L.flatMap (fun h => [(1,h),(-1,-h)])) = (L.map (fun h => 2*Complex.I*((val h).im:ℂ))).sum := by
    induction L with
    | nil => simp [rawEval]
    | cons h L ih =>
      change evalTerm x (1,h)+(evalTerm x (-1,-h)+_) = _ + _
      rw [←add_assoc,eh]
      exact congrArg (fun v => 2*Complex.I*((val h).im:ℂ)+v) ih
  rw [rawSine,eqsum,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,←Finset.mul_sum]
  change 2*Complex.I*(∑ i, ((val (B i)).im:ℂ)) = 2*Complex.I*↑(∑ i, (val (B i)).im)
  push_cast; rfl

theorem rawHorner_eval {n d : ℕ} (B : IMat n d) (cs : List ℚ) (x : UnitAddTorus (Fin d)) :
    rawEval x (rawHorner B cs) = aeval (imaginaryValue (torusWave B x)) (coefficientPolynomial cs) := by
  induction cs with
  | nil => simp [rawEval,rawHorner,coefficientPolynomial]
  | cons c cs ih =>
    change evalTerm x (c,0) + rawEval x (termsMul (rawSine B) (rawHorner B cs)) = _
    rw [rawEval_mul,rawEval_sine,ih]
    simp [evalTerm,coefficientPolynomial]

def rawWeights {d : ℕ} (L : List (RawTerm d)) (j : Fin L.length) : ℚ := (L.get j).1
def rawFrequencies {d : ℕ} (L : List (RawTerm d)) (j : Fin L.length) := (L.get j).2

theorem rational_row_evaluation {n d : ℕ} (B : IMat n d) (cs : List ℚ) (x : UnitAddTorus (Fin d)) :
    let L := rawHorner B cs
    ∑ j, (rawWeights L j : ℂ)*terms (rawFrequencies L) x j =
      aeval (imaginaryValue (torusWave B x)) (coefficientPolynomial cs) := by
  let L := rawHorner B cs
  dsimp only
  rw [←rawHorner_eval]
  change (∑ i, evalTerm x (L.get i)) = (L.map (evalTerm x)).sum
  rw [←List.sum_ofFn]
  change (List.ofFn (evalTerm x ∘ L.get)).sum = _
  rw [←List.map_ofFn,List.ofFn_get]

end SinSum.Mann
