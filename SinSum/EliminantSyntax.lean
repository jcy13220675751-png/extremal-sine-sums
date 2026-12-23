module

public import SinSum.MaxEliminant
public import SinSum.TermComposition
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

/-! Finite rational syntax for polynomial identities certifying a torus maximum. -/
open scoped Polynomial Polynomial.Bivariate BigOperators
namespace SinSum.Eliminant
open IdentityGrid IdentityGrid.Term Stationary
variable {σ : Type}

def assign (t : ℝ) (z : σ→ℝ) : Option σ→ℝ
  | none => t
  | some i => z i

def param : Term (Option σ) := .x none
def liftTerm (a : Term σ) : Term (Option σ) := a.bind (fun i => .x (some i))

theorem eval_liftTerm (a : Term σ) (t : ℝ) (z : σ→ℝ) :
    (liftTerm a).eval (assign t z)=a.eval z := by rw [liftTerm,eval_bind]; rfl

theorem represent_lifted (U : Lifted σ) :
    ∃ u : Term (Option σ), ∀ t z, u.eval (assign t z)=liftedEval t z U := by
  induction U using MvPolynomial.induction_on with
  | C v =>
    obtain ⟨cs,hcs⟩ := Mann.exists_coefficients v
    refine ⟨horner param cs,fun t z => ?_⟩
    simp [eval_horner,hcs,param,eval,assign,liftedEval]
  | add u v hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨.add a b,fun t z => by simp [eval,ha,hb]⟩
  | mul_X u i hu =>
    obtain ⟨a,ha⟩ := hu
    exact ⟨.mul a (.x (some i)),fun t z => by simp [eval,ha,assign,liftedEval]⟩

theorem represent_remainder (V : ℚ[X][Y]) (p : Term σ) :
    ∃ w : Term (Option σ), ∀ t z, w.eval (assign t z)=biv (p.eval z) t V := by
  induction V using Polynomial.induction_on' with
  | add v w hv hw =>
    obtain ⟨a,ha⟩ := hv
    obtain ⟨b,hb⟩ := hw
    exact ⟨.add a b,fun t z => by simp [eval,ha,hb]⟩
  | monomial k v =>
    obtain ⟨cs,hcs⟩ := Mann.exists_coefficients v
    exact ⟨.mul (horner (liftTerm p) cs) (power param k),fun t z => by
      simp [eval,eval_horner,eval_liftTerm,hcs,eval_power,param,assign,biv]⟩

structure Data (d : ℕ) where
  N : ℕ
  exponent : ℕ
  q : List ℚ
  w : Term (Option (Coord d))
  uLeft : List (Term (Option (Coord d)))
  uRight : List (Term (Option (Coord d)))

/-- Encode a certificate by its six fields in declaration order. -/
instance {d : ℕ} : Encodable (Data d) :=
  Encodable.ofLeftInjection
    (fun D : Data d => (D.N, D.exponent, D.q, D.w, D.uLeft, D.uRight))
    (fun ⟨n, e, cs, p, u, v⟩ => some ⟨n, e, cs, p, u, v⟩)
    (by rintro ⟨n, e, cs, p, u, v⟩; rfl)

def Data.u {d : ℕ} (D : Data d) : Coord d → Term (Option (Coord d))
  | .inl i => (D.uLeft[i.val]?).getD (.c 0)
  | .inr i => (D.uRight[i.val]?).getD (.c 0)

def residual [DecidableEq σ] (N : ℕ) (p q : Term σ) (i : σ) : Term (Option σ) :=
  .sub (.mul (.mul (.c (2*N:ℕ)) (power param 2)) (power (.x (some i)) (2*N-1)))
    (.sub (.mul param (liftTerm (deriv i p))) (liftTerm (deriv i q)))

def equation {d : ℕ} (D : Data d) (p q : Term (Coord d)) : Term (Option (Coord d)) :=
  let part (i : Coord d) := Term.mul (D.u i) (residual D.N p q i)
  .sub (.mul (power param D.exponent) (.add (horner (liftTerm p) D.q) (.mul param D.w)))
    (.add (finSum (fun i => part (.inl i))) (finSum (fun i => part (.inr i))))

noncomputable def actualResidual [DecidableEq σ] (N : ℕ) (p q : Term σ) (t : ℝ) (z : σ→ℝ) (i : σ) : ℝ :=
  ((2*N:ℕ):ℝ)*t^2*z i^(2*N-1) -
    (t*MvPolynomial.aeval z (MvPolynomial.pderiv i p.polyQ) -
      MvPolynomial.aeval z (MvPolynomial.pderiv i q.polyQ))

theorem eval_residual [DecidableEq σ] (N : ℕ) (p q : Term σ) (i : σ) (t : ℝ) (z : σ→ℝ) :
    (residual N p q i).eval (assign t z)=actualResidual N p q t z i := by
  simp [residual,actualResidual,eval,eval_power,eval_liftTerm,param,assign,
    ←deriv_polyQ,aeval_polyQ]

theorem equation_at {d : ℕ} (D : Data d) (p q : Term (Coord d)) (t : ℝ) (z : Coord d→ℝ) :
    (equation D p q).eval (assign t z)=0 ↔
    t^D.exponent*(Polynomial.aeval (p.eval z) (Mann.coefficientPolynomial D.q)+t*D.w.eval (assign t z)) =
      ∑ i, (D.u i).eval (assign t z)*actualResidual D.N p q t z i := by
  simp [equation,eval,eval_power,eval_liftTerm,eval_horner,eval_finSum,eval_residual,
    param,assign,Fintype.sum_sum_type,sub_eq_zero]

end SinSum.Eliminant
