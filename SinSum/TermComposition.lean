import SinSum.GridIdentity
import SinSum.WavePolynomial
import SinSum.CoeffCode

/-! Rational arithmetic circuits for a wave, its partial derivatives and the
circle equations. These operations are all on finite syntax. -/
namespace SinSum.IdentityGrid
open MvPolynomial
open scoped BigOperators
namespace Term
variable {σ τ : Type}

def bind (f : σ → Term τ) : Term σ → Term τ
  | .c q => .c q
  | .x i => f i
  | .add a b => .add (bind f a) (bind f b)
  | .sub a b => .sub (bind f a) (bind f b)
  | .mul a b => .mul (bind f a) (bind f b)

theorem eval_bind {R : Type*} [CommRing R] [Algebra ℚ R] (v : τ → R) (f : σ→Term τ) (a : Term σ) :
    (bind f a).eval v=a.eval (fun i => (f i).eval v) := by induction a <;> simp_all [bind,eval]

def power (a : Term σ) : ℕ → Term σ
  | 0 => .c 1
  | k+1 => .mul (power a k) a

theorem eval_power {R : Type*} [CommRing R] [Algebra ℚ R] (v : σ → R) (a : Term σ) (k : ℕ) :
    (power a k).eval v=(a.eval v)^k := by induction k <;> simp_all [power,eval,pow_succ]

def listSum (L : List (Term σ)) : Term σ := L.foldr .add (.c 0)

theorem eval_listSum {R : Type*} [CommRing R] [Algebra ℚ R] (v : σ → R) (L : List (Term σ)) :
    (listSum L).eval v=(L.map (eval v)).sum := by
  induction L with
  | nil => simp [listSum,eval]
  | cons a l ih => simpa [listSum,eval] using congrArg (a.eval v + ·) ih

def finSum {d : ℕ} (f : Fin d → Term σ) := listSum (List.ofFn f)

theorem eval_finSum {R : Type*} [CommRing R] [Algebra ℚ R] (v : σ → R) {d : ℕ} (f : Fin d → Term σ) :
    (finSum f).eval v=∑ i,(f i).eval v := by
  simp [finSum,eval_listSum,List.map_ofFn,List.sum_ofFn]

def horner (x : Term σ) : List ℚ → Term σ
  | [] => .c 0
  | coeff::cs => .add (.c coeff) (.mul x (horner x cs))

theorem eval_horner {R : Type*} [CommRing R] [Algebra ℚ R] (v : σ → R) (a : Term σ) (cs : List ℚ) :
    (horner a cs).eval v=Polynomial.aeval (a.eval v) (Mann.coefficientPolynomial cs) := by
  induction cs <;> simp_all [horner,eval,Mann.coefficientPolynomial]

noncomputable def polyQ (a : Term σ) : MvPolynomial σ ℚ := a.eval X

theorem aeval_polyQ (a : Term σ) (v : σ→ℝ) : aeval v a.polyQ = a.eval v := by
  induction a <;> simp_all [polyQ,eval,MvPolynomial.algebraMap_eq]

def deriv [DecidableEq σ] (i : σ) : Term σ → Term σ
  | .c _ => .c 0
  | .x j => .c (if j=i then 1 else 0)
  | .add a b => .add (deriv i a) (deriv i b)
  | .sub a b => .sub (deriv i a) (deriv i b)
  | .mul a b => .add (.mul a (deriv i b)) (.mul b (deriv i a))

theorem deriv_polyQ [DecidableEq σ] (i : σ) (a : Term σ) :
    (deriv i a).polyQ = pderiv i a.polyQ := by
  induction a with
  | c q => simp [deriv,polyQ,eval,MvPolynomial.algebraMap_eq]
  | x j => by_cases h : j=i <;> simp [deriv,polyQ,eval,h,pderiv_X,MvPolynomial.algebraMap_eq]
  | add a b ha hb => change (deriv i a).polyQ+(deriv i b).polyQ=_; rw [ha,hb]; exact (map_add _ _ _).symm
  | sub a b ha hb => change (deriv i a).polyQ-(deriv i b).polyQ=_; rw [ha,hb]; exact (map_sub _ _ _).symm
  | mul a b ha hb =>
    change a.polyQ*(deriv i b).polyQ+b.polyQ*(deriv i a).polyQ=pderiv i (a.polyQ*b.polyQ)
    rw [ha,hb,Derivation.leibniz]; rfl

theorem continuous_eval [Fintype σ] (a : Term σ) : Continuous (fun v : σ→ℝ => a.eval v) := by
  classical
  simpa only [aeval_polyQ] using Penalty.eval_continuous a.polyQ

abbrev Coord (d : ℕ) := Fin d ⊕ Fin d

def fromWave {d : ℕ} : Symbolic.Expr d → Term (Coord d)
  | .constant q => .c q
  | .realPart i => .x (.inl i)
  | .imagPart i => .x (.inr i)
  | .add a b => .add (fromWave a) (fromWave b)
  | .sub a b => .sub (fromWave a) (fromWave b)
  | .mul a b => .mul (fromWave a) (fromWave b)

theorem fromWave_polyQ {d : ℕ} (E : Symbolic.Expr d) : (fromWave E).polyQ=E.polynomial := by
  induction E <;> simp_all [fromWave,polyQ,eval,Symbolic.Expr.polynomial,MvPolynomial.algebraMap_eq]

def constraint (d : ℕ) : Term (Coord d) := finSum (fun i =>
  power (.sub (.add (power (.x (.inl i)) 2) (power (.x (.inr i)) 2)) (.c 1)) 2)

theorem constraint_polyQ (d : ℕ) : (constraint d).polyQ=Penalty.circleConstraint := by
  simp [constraint,polyQ,eval_finSum,eval_power,eval,Penalty.circleConstraint]

end Term
end SinSum.IdentityGrid
