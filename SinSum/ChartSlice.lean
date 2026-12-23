module

public import SinSum.SineSlice
public import SinSum.CayleyEliminant

@[expose] public section

noncomputable section
open scoped BigOperators Polynomial
open Polynomial
namespace SinSum.Elimination
variable {n d : ℕ} {K : Type*} [Field K] [CharZero K]

private theorem eval_pole (H : (MvPolynomial (Fin d) K)[X]) (z : Fin d → K) :
    MvPolynomial.eval z (H.eval (-1)) = H.eval₂ (MvPolynomial.eval z) (-1) := by
  simpa using (Polynomial.eval₂_at_apply (p := H) (MvPolynomial.eval z) (-1)).symm

/-- One nonzero eliminant for the affine chart suffices. Base and vertical
chart poles are included algebraically; the vertical pole X=−1 is not an
identical level because all sine summands vanish when the other phases are 1. -/
theorem finite_chart_sine_slice (p : Fin n → ℕ) (hp : ∀ i,0<p i)
    (v : Fin n → Fin d → ℤ) {c k : K} (hc : c≠0) (hk : k≠0)
    (Z : K → (Fin d → K) → Prop)
    (hz : ∀ x z, Z x z → x≠0 ∧ (∀ i,z i≠0) ∧ sineLevel p v c x z=0)
    (R : MvPolynomial (Fin d) K) (hR : R ≠ 0)
    (hproj : ∀ x z, Z x z → x≠ -1 → (∀ i,z i+1≠0) →
      MvPolynomial.eval (fun i => k*(z i-1)/(z i+1)) R=0) :
    ∃ B : ℕ, 2 ≤ B ∧ {s : K×K | s.2≠0 ∧ Z s.1 (fun i => s.2^(B^i.val))}.Finite := by
  classical
  let H := clearedSine p v c
  have hH (x z) (h : Z x z) : H.eval₂ (MvPolynomial.eval z) x=0 := by
    obtain ⟨hx,hz,hzero⟩ := hz _ _ h
    dsimp [H]
    rw [clearedSine_eval _ _ _ _ _ hx hz,hzero,mul_zero]
  have hpole : H.eval (-1) ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval (fun _ : Fin d => (1:K))) h
    rw [eval_pole,show H=clearedSine p v c from rfl,
      clearedSine_eval _ _ _ _ _ (by simp) (fun _ => one_ne_zero),map_zero] at e
    simpa [sineLevel,zpow_neg,← inv_pow,hc] using e
  have hlin (i : Fin d) : MvPolynomial.X i+1 ≠ (0 : MvPolynomial (Fin d) K) := by
    intro h
    have e := congrArg (MvPolynomial.eval (fun _ : Fin d => (0:K))) h
    simpa using e
  obtain ⟨Q,hQ,he⟩ := cayley_eliminant k hk hR
  let P := (H.eval (-1)*Q)*∏ i : Fin d, (MvPolynomial.X i+1)
  have hP : P≠0 := mul_ne_zero (mul_ne_zero hpole hQ)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hlin i))
  refine finite_monomial_slice Z P hP ?_ (fun z => H.map (MvPolynomial.eval z)) ?_ ?_
  · intro x z hx
    simp only [P,map_mul,map_prod,map_add,MvPolynomial.eval_X,map_one,mul_eq_zero,
      Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]
    by_cases hv : x= -1
    · exact Or.inl (Or.inl (by rw [eval_pole,← hv]; exact hH _ _ hx))
    by_cases hf : ∃ i,z i+1=0
    · exact Or.inr hf
    · push_neg at hf
      exact Or.inl (Or.inr ((he _ hf).mpr (hproj _ _ hx hv hf)))
  · intro z hj heq
    have e := congrArg (fun q : K[X] => q.coeff (∑ i,p i)) heq
    simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at e
    exact central_coefficient_nonzero p hp v hc z hj e
  · intro x z h
    rw [Polynomial.eval_map]; exact hH _ _ h

end SinSum.Elimination
