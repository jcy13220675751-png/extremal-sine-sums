module

public import SinSum.WaveExpr
public import SinSum.CompactPenalty

@[expose] public section

/-! The Cartesian polynomial obtained directly from the integer sine-wave
expression, with exactly the same values on the real product of circles. -/
open MvPolynomial
namespace SinSum.Symbolic

noncomputable def Expr.polynomial {d : ℕ} : Expr d → MvPolynomial (Fin d ⊕ Fin d) ℚ
  | .constant a => C (a:ℚ)
  | .realPart i => X (.inl i)
  | .imagPart i => X (.inr i)
  | .add a b => a.polynomial+b.polynomial
  | .sub a b => a.polynomial-b.polynomial
  | .mul a b => a.polynomial*b.polynomial

theorem Expr.polynomial_eval {d : ℕ} (E : Expr d) (x : Fin d⊕Fin d→ℝ) :
    aeval x E.polynomial = E.eval (fun i => x (.inl i)) (fun i => x (.inr i)) := by
  induction E <;> simp_all [Expr.polynomial,Expr.eval]

noncomputable def wavePolynomial {n d : ℕ} (B : IMat n d) := (waveExpression B).polynomial

theorem wavePolynomial_range {n d : ℕ} (B : IMat n d) :
    (fun x : Fin d⊕Fin d→ℝ => aeval x (wavePolynomial B)) '' {x | Penalty.onCircles x} =
      Set.range (torusWave B) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hc⟩ := Chart.param_pairs (fun i => x (.inr i)) (fun i => x (.inl i))
      (fun i => by rw [add_comm]; exact hx i)
    refine ⟨t,?_⟩
    change torusWave B t = aeval x (waveExpression B).polynomial
    rw [Expr.polynomial_eval,←ht,←hc,waveExpression_eval]
  · rintro ⟨t,rfl⟩
    let x := Sum.elim (Chart.cr t) (Chart.sn t)
    refine ⟨x,fun i => ?_,?_⟩
    · have he := Circle.normSq_coe (AddCircle.toCircle (t i))
      rw [Complex.normSq_apply] at he
      change (Chart.cr t i)^2+(Chart.sn t i)^2=1
      dsimp [Chart.cr,Chart.sn]; nlinarith only [he]
    · change aeval x (waveExpression B).polynomial = torusWave B t
      rw [Expr.polynomial_eval]
      exact waveExpression_eval B t

theorem wavePolynomial_upper {n d : ℕ} (B : IMat n d) (c : ℝ) :
    (∀ t, torusWave B t ≤ c) ↔
      ∀ x, Penalty.onCircles x → aeval x (wavePolynomial B) ≤ c := by
  have he := wavePolynomial_range B
  constructor
  · intro h x hx
    obtain ⟨t,ht⟩ : aeval x (wavePolynomial B)∈Set.range (torusWave B) := he ▸ ⟨x,hx,rfl⟩
    exact ht ▸ h t
  · intro h t
    obtain ⟨x,hx,ht⟩ : torusWave B t ∈ _ := he.symm ▸ Set.mem_range_self t
    exact ht ▸ h x hx

end SinSum.Symbolic
