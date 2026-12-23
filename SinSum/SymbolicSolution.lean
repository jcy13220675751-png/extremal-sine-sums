module

public import SinSum.OptimizerClassification
public import SinSum.FindEliminant
public import SinSum.SmallAnswers

@[expose] public section

/-! A terminating answer using the single input n. Each member of equations
is a list of integer row vectors whose dot products with the frequencies must vanish. -/
open Polynomial
namespace SinSum.SymbolicSolution

def oneAnswer : Answer 1 where
  optimum := ⟨fun _ => 1,[-1,1],0,2⟩
  equations := [[]]

private theorem oneAnswer_correct : oneAnswer.correct := by
  constructor
  · simp only [oneAnswer,OptimizerSearch.Result.correct,Rat.cast_zero,Rat.cast_ofNat,M_one]
    rw [peak_one (a:=ofNat (fun _ : Fin 1 => 1)) (by intro i; change (0:ℝ)<((1:ℕ):ℝ); norm_num)]
    have nz : Mann.coefficientPolynomial [-1,1]≠0 := by
      intro he
      have hh := congrArg (fun p : Polynomial ℚ => p.eval 0) he
      norm_num [Mann.coefficientPolynomial] at hh
    refine ⟨fun _ => by decide,rfl,nz,by norm_num,by norm_num,by norm_num [Mann.coefficientPolynomial],?_⟩
    intro z _ _ hz
    norm_num [oneAnswer,Mann.coefficientPolynomial] at hz
    linarith
  · intro a ha
    rw [peak_one ha,M_one]
    simp [Moments.accepted,oneAnswer]

/-- Return an optimal integer tuple, its exact peak as an isolated real
algebraic number, and a finite list describing every positive real optimizer. -/
def solve (n : ℕ) (hn : 0<n) : Answer n :=
  if h : n=1 then h ▸ oneAnswer
  else if h : n=2 then h ▸ answerTwo
  else if h : n=3 then h ▸ answerThree
  else if h : n=4 then h ▸ answerFour
  else classify hn Eliminant.annihilator Eliminant.annihilator_spec

theorem solve_correct (n : ℕ) (hn : 0<n) : (solve n hn).correct := by
  unfold solve
  split
  · rename_i h; subst n; exact oneAnswer_correct
  split
  · rename_i h; subst n; exact answerTwo_correct
  split
  · rename_i h; subst n; exact answerThree_correct
  split
  · rename_i h; subst n; exact answerFour_correct
  · exact classify_correct hn Eliminant.annihilator Eliminant.annihilator_spec

end SinSum.SymbolicSolution
