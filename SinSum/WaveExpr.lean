import SinSum.PolynomialUpper
import SinSum.MannTorus

/-! Integer polynomial expressions for quantifier elimination. This translation
from an integer matrix is executable and does not use real arithmetic. -/
open scoped BigOperators ComplexConjugate
namespace SinSum.Symbolic

inductive Expr (d : ℕ) where
  | constant (a : ℤ)
  | realPart (i : Fin d)
  | imagPart (i : Fin d)
  | add (a b : Expr d)
  | sub (a b : Expr d)
  | mul (a b : Expr d)
  deriving Repr

def Expr.eval {d : ℕ} (x y : Fin d → ℝ) : Expr d → ℝ
  | .constant a => a
  | .realPart i => x i
  | .imagPart i => y i
  | .add a b => a.eval x y + b.eval x y
  | .sub a b => a.eval x y - b.eval x y
  | .mul a b => a.eval x y * b.eval x y

private abbrev Pair (d : ℕ) := Expr d × Expr d
private def oneP {d : ℕ} : Pair d := (.constant 1,.constant 0)
private def multiply {d : ℕ} (a b : Pair d) : Pair d :=
  (.sub (.mul a.1 b.1) (.mul a.2 b.2),.add (.mul a.1 b.2) (.mul a.2 b.1))
private def power {d : ℕ} (a : Pair d) : ℕ → Pair d
  | 0 => oneP
  | k+1 => multiply (power a k) a

private def factor {d : ℕ} (i : Fin d) : ℤ → Pair d
  | .ofNat k => power (.realPart i,.imagPart i) k
  | .negSucc k => power (.realPart i,.sub (.constant 0) (.imagPart i)) (k+1)

private def product {d : ℕ} (h : Fin d → ℤ) : Pair d :=
  (List.ofFn (fun i => factor i (h i))).foldr multiply oneP

def waveExpression {n d : ℕ} (B : IMat n d) : Expr d :=
  (List.ofFn (fun i => (product (B i)).2)).foldr Expr.add (.constant 0)

private def value {d : ℕ} (x y : Fin d → ℝ) (a : Pair d) : ℂ := ⟨a.1.eval x y,a.2.eval x y⟩
private theorem val_one {d : ℕ} (x y : Fin d → ℝ) : value x y oneP = 1 := by
  apply Complex.ext <;> simp [value,oneP,Expr.eval]
private theorem val_mul {d : ℕ} (x y : Fin d → ℝ) (a b : Pair d) :
    value x y (multiply a b) = value x y a * value x y b := by
  apply Complex.ext <;> simp [value,multiply,Expr.eval,Complex.mul_re,Complex.mul_im,add_comm]
private theorem val_pow {d : ℕ} (x y : Fin d → ℝ) (a : Pair d) (k : ℕ) :
    value x y (power a k) = (value x y a)^k := by
  induction k with
  | zero => simp [power,val_one]
  | succ k ih => rw [power,val_mul,ih,pow_succ]

private theorem val_factor {d : ℕ} (t : Chart.Tor d) (i : Fin d) (k : ℤ) :
    value (Chart.cr t) (Chart.sn t) (factor i k) = (Mann.circleChar (t i))^k := by
  cases k with
  | ofNat k =>
    rw [factor,val_pow]
    rfl
  | negSucc k =>
    rw [factor,val_pow,zpow_negSucc,← inv_pow]
    congr 1
    have he := Circle.coe_inv_eq_conj (AddCircle.toCircle (t i))
    rw [Circle.coe_inv] at he
    change _ = ((AddCircle.toCircle (t i):Circle):ℂ)⁻¹
    rw [he]
    apply Complex.ext <;> simp [value,Expr.eval,Chart.sn,Chart.cr]

private theorem val_fold {d : ℕ} (x y : Fin d → ℝ) (L : List (Pair d)) :
    value x y (L.foldr multiply oneP) = (L.map (value x y)).prod := by
  induction L with
  | nil => simp [val_one]
  | cons a L ih => simp only [List.foldr_cons,val_mul,ih,List.map_cons,List.prod_cons]

private theorem val_row {d : ℕ} (t : Chart.Tor d) (h : Fin d → ℤ) :
    value (Chart.cr t) (Chart.sn t) (product h) = Mann.circleChar (∑ i, h i • t i) := by
  rw [product,val_fold,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,val_factor]
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Mann.circleChar.map_add_eq_mul,
      Mann.circleChar.map_zsmul_eq_zpow,ih]

private theorem eval_sum {d : ℕ} (x y : Fin d → ℝ) (L : List (Expr d)) :
    (L.foldr Expr.add (.constant 0)).eval x y = (L.map (Expr.eval x y)).sum := by
  induction L with
  | nil => simp [Expr.eval]
  | cons a L ih => simp [Expr.eval,ih]

theorem waveExpression_eval {n d : ℕ} (B : IMat n d) (t : Chart.Tor d) :
    (waveExpression B).eval (Chart.cr t) (Chart.sn t) = torusWave B t := by
  rw [waveExpression,eval_sum,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Complex.im (val_row t (B i))

/-- Fully executable translation of upper bounds to one universal formula in
the language of ordered rings, with integer coefficients and cutoff c. -/
theorem waveExpression_spec {n d : ℕ} (B : IMat n d) (c : ℝ) :
    (∀ t, torusWave B t ≤ c) ↔ ∀ x y : Fin d → ℝ, (∀ i, x i^2+y i^2=1) →
      (waveExpression B).eval x y ≤ c := by
  constructor
  · intro h x y hu
    obtain ⟨t,rfl,rfl⟩ := Chart.param_pairs y x (fun i => by linarith only [hu i])
    rw [waveExpression_eval]; exact h _
  · intro h t
    rw [← waveExpression_eval]
    apply h
    intro i
    have hn := Circle.normSq_coe (AddCircle.toCircle (t i))
    rw [Complex.normSq_apply] at hn
    dsimp [Chart.cr,Chart.sn]; nlinarith only [hn]

end SinSum.Symbolic
