module

public import SinSum.PowerSigns
public import SinSum.SlicedCircle
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

open scoped BigOperators
open UnitAddTorus
namespace SinSum
open MomentCuts Elimination
variable {d : ℕ}
namespace LaurentSingular
noncomputable section

/-- The canonical inclusion sends the exponent of each variable from ℕ to ℤ. -/
def exponent : (Fin d →₀ ℕ) →+ (Fin d → ℤ) where
  toFun e i := (e i:ℤ)
  map_zero' := by ext; simp
  map_add' e f := by ext; simp

def inc : MvPolynomial (Fin d) ℂ →+* Laurent ℂ d :=
  AddMonoidAlgebra.mapDomainRingHom ℂ exponent

theorem inc_monomial (e : Fin d →₀ ℕ) (s : ℂ) :
    inc (MvPolynomial.monomial e s) = AddMonoidAlgebra.single (exponent e) s := by
  rw [← MvPolynomial.single_eq_monomial]
  exact AddMonoidAlgebra.mapDomain_single

theorem inc_C (s : ℂ) : inc (MvPolynomial.C s) =
    (AddMonoidAlgebra.single 0 s : Laurent ℂ d) := by
  simpa using inc_monomial (0 : Fin d →₀ ℕ) s

theorem inc_X (i : Fin d) :
    inc (MvPolynomial.X i) = (AddMonoidAlgebra.single (Pi.single i 1) 1 : Laurent ℂ d) := by
  have he : exponent (Finsupp.single i 1) = Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · simp [h, exponent]
    · simp [h, exponent, Finsupp.single_eq_of_ne h]
  rw [MvPolynomial.X, inc_monomial, he]

/-- Clear all negative exponents with a single character. -/
theorem clear_denominators (D : Laurent ℂ d) :
    ∃ (Q : MvPolynomial (Fin d) ℂ) (w : Fin d → ℤ),
      inc Q = D * AddMonoidAlgebra.single w 1 := by
  classical
  let w (i : Fin d) := ∑ a ∈ D.coeff.support, |a i|
  let e (a : Fin d → ℤ) := Finsupp.equivFunOnFinite.symm (fun i => (a i + w i).toNat)
  have he (a : Fin d → ℤ) (ha : a ∈ D.coeff.support) : exponent (e a) = a + w := by
    funext i
    have hb : |a i| ≤ w i := Finset.single_le_sum (f := fun k : Fin d → ℤ => |k i|)
      (fun _ _ => abs_nonneg _) ha
    have h : 0 ≤ a i + w i := by linarith [neg_le_abs (a i)]
    simp [e, exponent, Int.toNat_of_nonneg h]
  refine ⟨∑ a ∈ D.coeff.support, MvPolynomial.monomial (e a) (D.coeff a),w,?_⟩
  calc
    _ = (∑ a ∈ D.coeff.support, AddMonoidAlgebra.single a (D.coeff a)) *
          AddMonoidAlgebra.single w 1 := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a ha => by
        rw [inc_monomial, he a ha, AddMonoidAlgebra.single_mul_single, mul_one]
    _ = _ := congrArg (· * AddMonoidAlgebra.single w 1) (AddMonoidAlgebra.sum_coeff_single D)

/-- The evaluation of the logarithmic partial with respect to coordinate i. -/
def euler (i : Fin d) (θ : UnitAddTorus (Fin d)) (D : Laurent ℂ d) : ℂ :=
  D.coeff.sum fun k s => (k i : ℂ) * s * mFourier k θ

theorem euler_add (i : Fin d) (θ : UnitAddTorus (Fin d)) (D F : Laurent ℂ d) :
    euler i θ (D+F) = euler i θ D + euler i θ F := by
  unfold euler
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by intros; simp) (by intros; ring)

theorem euler_single (i : Fin d) (θ : UnitAddTorus (Fin d)) (k : Fin d → ℤ) (s : ℂ) :
    euler i θ (AddMonoidAlgebra.single k s) = (k i : ℂ) * s * mFourier k θ := by
  rw [euler, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem euler_mul (i : Fin d) (θ : UnitAddTorus (Fin d)) (D F : Laurent ℂ d) :
    euler i θ (D * F) =
      euler i θ D * ev (RingHom.id ℂ) θ F + ev (RingHom.id ℂ) θ D * euler i θ F := by
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp [euler]
  | add D G hD hG => rw [add_mul, euler_add, hD, hG, euler_add, map_add]; ring
  | single a s =>
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp [euler]
    | add F G hF hG => rw [mul_add, euler_add, hF, hG, euler_add, map_add]; ring
    | single b t =>
      rw [AddMonoidAlgebra.single_mul_single, euler_single, euler_single, euler_single,
        ev_single, ev_single, mFourier_add, Pi.add_apply, Int.cast_add]
      simp only [RingHom.id_apply]
      ring

theorem eval_inc (θ : UnitAddTorus (Fin d)) (P : MvPolynomial (Fin d) ℂ) :
    ev (RingHom.id ℂ) θ (inc P) = MvPolynomial.eval (fun j => complexPhase (θ j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [inc_C, ev_single, mFourier_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P j hP =>
    rw [map_mul, map_mul, hP, inc_X, ev_single, map_mul, MvPolynomial.eval_X]
    simp [mFourier_single, AddCircle.fourier_apply, complexPhase]

theorem euler_inc (i : Fin d) (θ : UnitAddTorus (Fin d)) (P : MvPolynomial (Fin d) ℂ) :
    euler i θ (inc P) = complexPhase (θ i) *
      MvPolynomial.eval (fun j => complexPhase (θ j)) (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [inc_C, euler_single]
  | add P Q hP hQ => rw [map_add, euler_add, hP, hQ, map_add, map_add, mul_add]
  | mul_X P j hP =>
    rw [map_mul, euler_mul, hP, eval_inc, eval_inc, inc_X, euler_single,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul,
      MvPolynomial.eval_X]
    by_cases he : i = j
    · subst j
      simp [mFourier_single, AddCircle.fourier_apply, complexPhase]
      ring
    · simp [Pi.single_eq_of_ne he, Pi.single_eq_of_ne (Ne.symm he)]
      ring

end
end LaurentSingular
open LaurentSingular

/-- A single squarefree ordinary equation captures every singular torus
point of a nonzero radical Laurent polynomial. -/
theorem laurent_singular_polynomial {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (hr : IsRadical D) (hne : D ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℂ, Squarefree P ∧
      ∀ θ : UnitAddTorus (Fin d), ev (RingHom.id ℂ) θ D = 0 →
      (∀ i, (∑ k ∈ D.coeff.support, (k i : ℂ) * D.coeff k * mFourier k θ) = 0) →
      let y := fun i => SinSum.Elimination.complexPhase (θ i)
      MvPolynomial.eval y P = 0 ∧ ∀ i, MvPolynomial.eval y (MvPolynomial.pderiv i P) = 0 := by
  obtain ⟨Q,w,hQ⟩ := clear_denominators D
  have hn : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact mul_ne_zero hne (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero) hQ.symm
  obtain ⟨P,k,hp,_,hd⟩ := exists_squarefree_dvd_pow_of_ne_zero hn
  have hi := map_dvd inc hd
  rw [hQ, map_pow] at hi
  obtain ⟨R,hR⟩ := hr k (inc P) ((dvd_mul_right D _).trans hi)
  refine ⟨P,hp,fun θ hz hs => ?_⟩
  constructor
  · rw [← eval_inc, hR, map_mul, hz, zero_mul]
  · intro i
    have hn : complexPhase (θ i) ≠ 0 := Circle.coe_ne_zero _
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    rw [← euler_inc,hR,euler_mul,hz,zero_mul,add_zero]
    exact mul_eq_zero_of_left (hs i) _

end SinSum
