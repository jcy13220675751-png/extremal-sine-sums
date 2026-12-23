module

public import SinSum.FiniteOptimizer
public import SinSum.UpperTest

@[expose] public section

/-! Recover all real extremizers from exact comparisons of compact-torus maxima. -/
namespace SinSum.SymbolicSolution
open Moments TorusGrid TuplePolynomial RootInterval

structure Answer (n : ℕ) where
  optimum : OptimizerSearch.Result n
  equations : List (List (Fin n → ℤ))

def Answer.correct {n : ℕ} (s : Answer n) : Prop :=
  s.optimum.correct ∧ ∀ a : Fin n→ℝ, Positive a → (peak a=M n ↔ accepted s.equations a)

def upperCheck {n : ℕ} (u : IMat n n → List ℚ) (hu : ∀ K,Annihilates K (u K))
    (a : Fin n→ℕ) (K : IMat n n) : Bool :=
  compareMaxima K (column a) (u K) (peakPolynomial a) (hu K) (peakPolynomial_spec a) != .gt

theorem upperCheck_correct {n : ℕ} (u : IMat n n→List ℚ) (hu : ∀ K,Annihilates K (u K))
    (a : Fin n→ℕ) (hm : peak (ofNat a)=M n) (K : IMat n n) :
    upperCheck u hu a K=true ↔ ∀ θ,torusWave K θ≤M n := by
  unfold upperCheck
  rw [compareMaxima_spec,maximum_column,hm]
  have heq : (orderValue (maximum K) (M n) != .gt)=true ↔ maximum K≤M n := by
    unfold orderValue
    rcases lt_trichotomy (maximum K) (M n) with h | h | h <;> simp [h,h.le] 
  rw [heq]
  constructor
  · intro h θ
    exact ((greatest K).2 (Set.mem_range_self θ)).trans h
  · intro h
    obtain ⟨θ,hθ⟩ := (greatest K).1
    exact hθ ▸ h θ

/-- For each set of valid annihilators, compute both the value and a complete
finite disjunction of homogeneous integer linear equation systems. -/
def classify {n : ℕ} (hn : 0<n) (u : IMat n n→List ℚ) (hu : ∀ K,Annihilates K (u K)) : Answer n :=
  let r := FiniteOptimizer.solve n hn
  let k := classificationOrder hn (upperCheck u hu r.frequencies)
    (upperCheck_correct u hu r.frequencies (FiniteOptimizer.solve_correct n hn).2.1)
  ⟨r,spaceCandidates n k⟩

theorem classify_correct {n : ℕ} (hn : 0<n) (u : IMat n n→List ℚ) (hu : ∀ K,Annihilates K (u K)) :
    (classify hn u hu).correct := by
  let r := FiniteOptimizer.solve n hn
  have hr := FiniteOptimizer.solve_correct n hn
  exact ⟨hr,fun a ha => classificationOrder_spec hn (upperCheck u hu r.frequencies)
    (upperCheck_correct u hu r.frequencies hr.2.1) ha⟩

end SinSum.SymbolicSolution
