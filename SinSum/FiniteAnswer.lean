import SinSum.General
import SinSum.DescentComplete
import SinSum.UpperTest
import SinSum.WaveExpr

/-! A single finite specification of the exact value and all minimizers.
The arithmetic-tree existence theorem and the eventual upper test cover
minimizing spaces of every dimension. -/
open Filter
namespace SinSum
open Moments Descent Symbolic

def PolynomialUpper {n : ℕ} (P : Expr n) (c : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, x i^2+y i^2=1) → P.eval x y ≤ c

/-- A finite list of universal ordered-ring formulas. Its coefficients and
syntax are generated from n and r using integer arithmetic. -/
def upperFormulas (n r : ℕ) : List (Expr n) :=
  (spaceCandidates n r).map (fun A => waveExpression (Fiber.kernelMatrix (Fiber.rowsMatrix A)))

theorem upperFormulas_spec {n r : ℕ} (c : ℝ) :
    (∀ P ∈ upperFormulas n r, PolynomialUpper P c) ↔ upperTest (n := n) r c := by
  unfold upperFormulas upperTest
  constructor
  · intro h A hA
    apply (waveExpression_spec _ c).mpr
    exact h _ (List.mem_map.mpr ⟨A,hA,rfl⟩)
  · intro h P hP
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hP
    exact (waveExpression_spec _ c).mp (h A hA)

/-- Positive integer candidate, univariate algebraic value, finite lower-bound
tree, and one finite list of equation systems for every real equality case. -/
theorem finite_answer_exists {n : ℕ} (hn : 0<n) :
    ∃ (b : Fin n → ℕ) (r : ℕ), (∀ i, 0<b i) ∧ 0<r ∧
      ArithmeticTree (rootFormula b) (1 : IMat n n) ∧
      (∀ P ∈ upperFormulas n r, PolynomialUpper P (rootFormula b)) ∧
      M n = rootFormula b ∧ ∀ a : Fin n → ℝ, Positive a →
        (peak a = M n ↔ accepted (spaceCandidates n r) a) := by
  obtain ⟨b,hb,he,tree⟩ := exact_tree_exists hn
  obtain ⟨r,ht,hr⟩ := ((upperTest_eventually hn).and (eventually_gt_atTop 0)).exists
  refine ⟨b,r,hb,hr,tree,?_,he,fun _ ha => full_classification_at hr ht ha⟩
  rw [← he]
  exact (upperFormulas_spec _).mpr ht

/-- Soundness in the reverse direction: for any proposed tuple and any order,
the two finite certificates imply both outputs of the problem. -/
theorem finite_answer_sound {n r : ℕ} (hn : 0<n) (hr : 0<r) (b : Fin n → ℕ)
    (hb : ∀ i, 0<b i) (tree : ArithmeticTree (rootFormula b) (1 : IMat n n))
    (upper : ∀ P ∈ upperFormulas n r, PolynomialUpper P (rootFormula b)) :
    M n = rootFormula b ∧ ∀ a : Fin n → ℝ, Positive a →
      (peak a = M n ↔ accepted (spaceCandidates n r) a) := by
  have e := (optimizer_iff_tree hn b hb).mpr tree
  have hrb := rootFormula_eq_peak (a := b) ⟨⟨0,hn⟩,hb _⟩
  have eq := e.symm.trans hrb.symm
  exact ⟨eq,fun _ ha => full_classification_at hr (eq ▸ (upperFormulas_spec _).mp upper) ha⟩

/-- Given a correct decision procedure for the displayed universal polynomial
inequalities at the optimal value, the upper-certificate search is executable. -/
def classifiedOrder {n : ℕ} (hn : 0<n) (decider : Expr n → Bool)
    (spec : ∀ P, decider P = true ↔ PolynomialUpper P (M n)) : ℕ :=
  classificationOrder hn (fun K => decider (waveExpression K))
    (fun K => (spec _).trans (waveExpression_spec K (M n)).symm)

theorem classifiedOrder_correct {n : ℕ} (hn : 0<n) (decider : Expr n → Bool)
    (spec : ∀ P, decider P = true ↔ PolynomialUpper P (M n))
    {a : Fin n → ℝ} (ha : Positive a) :
    peak a = M n ↔ accepted (spaceCandidates n (classifiedOrder hn decider spec)) a :=
  classificationOrder_spec hn _ _ ha

end SinSum
