module

public import SinSum.HornerTerms

@[expose] public section

open scoped Polynomial
open Polynomial
namespace SinSum.Mann
theorem coefficientPolynomial_coeff (cs : List ℚ) (i : ℕ) :
    (coefficientPolynomial cs).coeff i = (cs[i]?).getD 0 := by
  induction cs generalizing i with
  | nil => simp [coefficientPolynomial]
  | cons c cs ih =>
    cases i with
    | zero => simp [coefficientPolynomial]
    | succ i => simp [coefficientPolynomial, coeff_X_mul, ih]

theorem exists_coefficients (p : ℚ[X]) : ∃ cs : List ℚ, coefficientPolynomial cs=p := by
  let L := List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i)
  refine ⟨L,?_⟩
  ext i
  rw [coefficientPolynomial_coeff]
  by_cases h : i<p.natDegree+1
  · have hi : i<L.length := by simpa [L] using h
    rw [List.getElem?_eq_getElem hi]; simp only [L,Option.getD_some,List.getElem_ofFn]
  · have he : L.length ≤ i := by simpa [L] using Nat.le_of_not_lt h
    rw [List.getElem?_eq_none he]
    simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

end SinSum.Mann
namespace SinSum.Coeffs
open Mann Polynomial

def add : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs,y::ys => (x+y)::(add xs ys)

def scale (t : ℚ) (xs : List ℚ) := xs.map (fun c => t*c)

def mul : List ℚ → List ℚ → List ℚ
  | [],_ => []
  | x::xs,ys => add (scale x ys) (0 :: mul xs ys)

def pow (xs : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k+1 => mul (pow xs k) xs

def derivative : List ℚ → List ℚ
  | [] => []
  | _::xs => add xs (0::derivative xs)

def equal (xs ys : List ℚ) : Bool := (List.range (xs.length+ys.length)).all
  (fun i => decide ((xs[i]?).getD 0=(ys[i]?).getD 0))

theorem add_spec (xs ys : List ℚ) : coefficientPolynomial (add xs ys) = coefficientPolynomial xs+coefficientPolynomial ys := by
  induction xs generalizing ys with
  | nil => simp [add,coefficientPolynomial]
  | cons c xs ih =>
    cases ys with
    | nil => simp [add,coefficientPolynomial]
    | cons e ys => simp [add,coefficientPolynomial,ih]; ring

theorem scale_spec (c : ℚ) (xs : List ℚ) : coefficientPolynomial (scale c xs) = C c * coefficientPolynomial xs := by
  induction xs with
  | nil => simp [scale,coefficientPolynomial]
  | cons e xs ih =>
    change C (c*e) + X*coefficientPolynomial (scale c xs) = _
    rw [ih]; simp [coefficientPolynomial]; ring

theorem mul_spec (xs ys : List ℚ) : coefficientPolynomial (mul xs ys) = coefficientPolynomial xs*coefficientPolynomial ys := by
  induction xs with
  | nil => simp [mul,coefficientPolynomial]
  | cons c xs ih => simp [mul,add_spec,scale_spec,coefficientPolynomial,ih]; ring

theorem pow_spec (xs : List ℚ) (k : ℕ) : coefficientPolynomial (pow xs k) = coefficientPolynomial xs^k := by
  induction k with
  | zero => simp [pow,coefficientPolynomial]
  | succ k ih => rw [pow,mul_spec,ih,pow_succ]

theorem derivative_spec (xs : List ℚ) : coefficientPolynomial (derivative xs) = (coefficientPolynomial xs).derivative := by
  induction xs with
  | nil => simp [derivative,coefficientPolynomial]
  | cons c xs ih => simp [derivative,coefficientPolynomial,add_spec,ih]

theorem equal_spec (xs ys : List ℚ) : equal xs ys=true ↔ coefficientPolynomial xs=coefficientPolynomial ys := by
  simp only [equal,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h; ext i
    simp only [coefficientPolynomial_coeff]
    by_cases hi : i<xs.length+ys.length
    · exact h i hi
    · rw [List.getElem?_eq_none (by omega : xs.length ≤ i),List.getElem?_eq_none (by omega : ys.length ≤ i)]
  · intro h i _; simpa only [coefficientPolynomial_coeff] using congrArg (fun p : ℚ[X] => p.coeff i) h

end SinSum.Coeffs
