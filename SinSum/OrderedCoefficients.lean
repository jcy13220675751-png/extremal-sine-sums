module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic

@[expose] public section

/-! Rational power-basis arithmetic for a specified monic minimal polynomial.
Lists give rational polynomials in increasing order of their exponents. -/
open scoped BigOperators Polynomial
open Polynomial
namespace SinSum.OrderedRoot

def value {m : ℕ} {K : Type*} [Field K] [CharZero K] (a : Fin m → ℚ) (x : K) : K :=
  ∑ i, (a i:K)*x^i.val

def defining {d : ℕ} {K : Type*} [Field K] [CharZero K] (g : Fin (d+1) → ℚ) (x : K) : K :=
  x^(d+1)+value g x

def horner {K : Type*} [Field K] [CharZero K] (x : K) : List ℚ → K
  | [] => 0
  | c::l => (c:K)+x*horner x l

def step {d : ℕ} (g a : Fin (d+1) → ℚ) (c : ℚ) (i : Fin (d+1)) : ℚ :=
  Fin.cases c (fun j => a j.castSucc) i - a (Fin.last d)*g i

def reduce {d : ℕ} (g : Fin (d+1) → ℚ) : List ℚ → (Fin (d+1)→ℚ)
  | [] => 0
  | c::l => step g (reduce g l) c

theorem value_step {d : ℕ} (g a : Fin (d+1) → ℚ) (c : ℚ) (x : ℝ) (hx : defining g x=0) :
    value (step g a c) x = (c:ℝ)+x*value a x := by
  have hshift : (∑ i : Fin (d+1), ((Fin.cases c (fun j => a j.castSucc) i:ℚ):ℝ)*x^i.val) =
      (c:ℝ)+x*value a x-(a (Fin.last d):ℝ)*x^(d+1) := by
    rw [Fin.sum_univ_succ,value,Fin.sum_univ_castSucc]
    simp only [Fin.cases_zero,Fin.val_zero,pow_zero,mul_one,Fin.cases_succ,Fin.val_succ,
      Fin.coe_castSucc,Fin.val_last,pow_succ,Finset.mul_sum,mul_add]
    have hh : ∑ i : Fin d,(a i.castSucc:ℝ)*(x^i.val*x) =
        ∑ i : Fin d,x*((a i.castSucc:ℝ)*x^i.val) := by
      apply Finset.sum_congr rfl
      intro _ _
      ring
    rw [hh]
    ring
  unfold defining at hx
  simp only [value,step,Rat.cast_sub,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,
    ← Finset.mul_sum,hshift]
  change (c:ℝ)+x*value a x-(a (Fin.last d):ℝ)*x^(d+1)-(a (Fin.last d):ℝ)*value g x =
    (c:ℝ)+x*value a x
  linear_combination -(a (Fin.last d):ℝ)*hx

theorem value_reduce {d : ℕ} (g : Fin (d+1) → ℚ) (x : ℝ) (hx : defining g x=0) (l : List ℚ) :
    value (reduce g l) x = horner x l := by
  induction l with
  | nil => simp [reduce,horner,value]
  | cons c l ih => rw [reduce,horner,value_step g _ c x hx,ih]

theorem value_eq_aeval {m : ℕ} (a : Fin m → ℚ) (x : ℝ) :
    value a x = aeval x (ofFn m a) := by
  rw [ofFn_eq_sum_monomial]
  simp [value,← C_mul_X_pow_eq_monomial]

theorem value_eq_zero_iff {d : ℕ} (x : ℝ) (hd : (minpoly ℚ x).natDegree = d+1)
    (a : Fin (d+1) → ℚ) : value a x=0 ↔ a=0 := by
  constructor
  · intro h
    have hdiv := minpoly.dvd_iff.mpr ((value_eq_aeval a x).symm.trans h)
    have hzero := eq_zero_of_dvd_of_natDegree_lt hdiv
      (show (ofFn (d+1) a).natDegree < (minpoly ℚ x).natDegree by
        rw [hd]; exact ofFn_natDegree_lt (by omega) a)
    funext i
    have hh := congrArg (fun p : ℚ[X] => p.coeff i.val) hzero
    change a i = 0
    rw [ofFn_coeff_eq_val_of_lt a i.isLt, coeff_zero] at hh
    exact hh
  · rintro rfl
    simp [value]

end SinSum.OrderedRoot
