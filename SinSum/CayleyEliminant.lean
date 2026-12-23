module

public import Mathlib.Algebra.CharZero.Infinite

public import SinSum.EliminationSlice
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! Transporting affine real-chart eliminants to multiplicative torus coordinates. -/
open scoped BigOperators
noncomputable section
namespace SinSum.Elimination
variable {d : ℕ} {K : Type*} [Field K] [CharZero K]

def exponentBound (R : MvPolynomial (Fin d) K) (i : Fin d) : ℕ :=
  R.support.sup (fun m => m i)

def numerator (k : K) (R : MvPolynomial (Fin d) K) : MvPolynomial (Fin d) K :=
  ∑ m ∈ R.support, MvPolynomial.C (R.coeff m) * ∏ i,
    ((MvPolynomial.C k*(MvPolynomial.X i-1))^(m i) *
      (MvPolynomial.X i+1)^(exponentBound R i-m i))

private theorem numerator_eval (k : K) (R : MvPolynomial (Fin d) K) (y : Fin d → K)
    (hy : ∀ i, y i+1 ≠ 0) :
    MvPolynomial.eval y (numerator k R) =
      (∏ i, (y i+1)^(exponentBound R i)) *
        MvPolynomial.eval (fun i => k*(y i-1)/(y i+1)) R := by
  rw [MvPolynomial.eval_eq' _ R]
  simp only [numerator,map_sum,map_mul,MvPolynomial.eval_C,map_prod,map_pow,map_sub,
    MvPolynomial.eval_X,map_one,map_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_left_comm,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hb : m i ≤ exponentBound R i := Finset.le_sup (f := fun h => h i) hm
  have hpow : (y i+1)^(exponentBound R i) = (y i+1)^(exponentBound R i-m i) * (y i+1)^(m i) := by
    rw [← pow_add,Nat.sub_add_cancel hb]
  rw [hpow,div_pow]
  field_simp [hy i]

/-- The Cayley transformation s=k(y−1)/(y+1) carries a nonzero affine chart
eliminant to a nonzero ordinary polynomial in the multiplicative coordinates.
The exceptional y=−1 hyperplanes can be included in the final eliminant. -/
theorem cayley_eliminant (k : K) (hk : k≠0) {R : MvPolynomial (Fin d) K} (hR : R≠0) :
    ∃ Q : MvPolynomial (Fin d) K, Q≠0 ∧ ∀ y : Fin d → K, (∀ i, y i+1 ≠ 0) →
      (MvPolynomial.eval y Q=0 ↔ MvPolynomial.eval (fun i => k*(y i-1)/(y i+1)) R=0) := by
  classical
  have hiff (y : Fin d → K) (hy : ∀ i,y i+1 ≠ 0) :
      MvPolynomial.eval y (numerator k R)=0 ↔
        MvPolynomial.eval (fun i => k*(y i-1)/(y i+1)) R=0 := by
    rw [numerator_eval _ _ _ hy]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hy i)))
  refine ⟨numerator k R,?_,hiff⟩
  intro he
  have hX (i : Fin d) : MvPolynomial.X i-MvPolynomial.C k ≠ (0 : MvPolynomial (Fin d) K) := by
    intro h
    have hval := congrArg (MvPolynomial.eval (fun _ : Fin d => (0:K))) h
    simpa [hk] using hval
  have hU : R * ∏ i, (MvPolynomial.X i-MvPolynomial.C k) ≠ 0 :=
    mul_ne_zero hR (Finset.prod_ne_zero_iff.mpr (fun i _ => hX i))
  have hw : ∃ z : Fin d → K, MvPolynomial.eval z (R * ∏ i, (MvPolynomial.X i-MvPolynomial.C k)) ≠ 0 := by
    by_contra! h
    exact hU (MvPolynomial.funext (fun z => by rw [h z,map_zero]))
  obtain ⟨z,hz⟩ := hw
  simp only [map_mul,map_prod,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] at hz
  let y (i : Fin d) := (k+z i)/(k-z i)
  have hden (i : Fin d) : k-z i ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hz.2 i)).symm
  have hy (i : Fin d) : y i+1 ≠ 0 := by
    have e : y i+1=(2*k)/(k-z i) := by dsimp [y]; field_simp [hden i]; ring
    rw [e]; exact div_ne_zero (mul_ne_zero (by norm_num) hk) (hden _)
  have hinv : (fun i => k*(y i-1)/(y i+1)) = z := by
    funext i
    apply (div_eq_iff (hy i)).mpr
    dsimp [y]; field_simp [hden i]; ring
  apply hz.1
  rw [← hinv]
  exact (hiff _ hy).mp (by rw [he,map_zero])

/-- The pullback of finitely many chart exclusions remains nonzero on one
primitive monomial curve, with s(t) undefined at only finitely many additional t. -/
theorem cayley_monomial_slice (k : K) (hk : k≠0) {R : MvPolynomial (Fin d) K} (hR : R≠0) :
    ∃ B : ℕ, 2 ≤ B ∧ {t : K | (∃ i : Fin d, t^(B^i.val)+1=0) ∨
      MvPolynomial.eval (fun i => k*(t^(B^i.val)-1)/(t^(B^i.val)+1)) R=0}.Finite := by
  classical
  obtain ⟨Q,hQ,he⟩ := cayley_eliminant k hk hR
  let P := Q * ∏ i : Fin d, (MvPolynomial.X i+1)
  have hP : P≠0 := by
    apply mul_ne_zero hQ
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ h
    have e := congrArg (MvPolynomial.eval (fun _ : Fin d => (0:K))) h
    simpa using e
  obtain ⟨B,hB,q,hq,eval⟩ := monomial_substitution hP
  refine ⟨B,hB,(q.rootSet_finite K).subset ?_⟩
  intro t ht
  apply (Polynomial.mem_rootSet_of_ne hq).mpr
  change q.eval t=0
  rw [eval]
  simp only [P,map_mul,map_prod,map_add,MvPolynomial.eval_X,map_one,mul_eq_zero,
    Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]
  by_cases h : ∃ i : Fin d, t^(B^i.val)+1=0
  · exact Or.inr h
  · push_neg at h
    exact Or.inl ((he _ h).mpr (ht.resolve_left (by push_neg; exact h)))

end SinSum.Elimination
