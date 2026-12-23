module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Tactic

@[expose] public section

/-! Elimination and a monomial slice through a fixed coordinate circle. -/
open scoped BigOperators Polynomial nonZeroDivisors
open Polynomial Set
noncomputable section
namespace SinSum.Elimination

/-- Clear the denominators in a univariate Bézout identity over the fraction field.
The resulting nonzero constant is a polynomial in the other variables when A is a
multivariate polynomial ring. -/
theorem clear_bezout {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (P Q : A[X])
    (h : IsCoprime (P.map (algebraMap A K)) (Q.map (algebraMap A K))) :
    ∃ (R : A) (U V : A[X]), R ≠ 0 ∧ U*P+V*Q = C R := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨c,hc,hu⟩ := IsLocalization.integerNormalization_spec A⁰ u
  obtain ⟨d,hd,hv⟩ := IsLocalization.integerNormalization_spec A⁰ v
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hu hv
  refine ⟨c*d,C d*IsLocalization.integerNormalization A⁰ u,
    C c*IsLocalization.integerNormalization A⁰ v,
    mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hc) (mem_nonZeroDivisors_iff_ne_zero.mp hd),?_⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective _ _)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hu,hv,map_mul]
  linear_combination C (algebraMap A K c) * C (algebraMap A K d) * h

def code {d : ℕ} (B : ℕ) (m : Fin d → ℕ) : ℕ := ∑ i, m i*B^i.val

private theorem code_cons {d : ℕ} (B : ℕ) (m : Fin (d+1) → ℕ) :
    code B m = m 0 + B*code B (Fin.tail m) := by
  rw [code,Fin.sum_univ_succ,code,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem code_injective {d B : ℕ} (hB : 0 < B) (m l : Fin d → ℕ)
    (hm : ∀ i, m i < B) (hl : ∀ i, l i < B) (he : code B m = code B l) : m=l := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [code_cons,code_cons] at he
    have h0 := congrArg (· % B) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hm 0),Nat.mod_eq_of_lt (hl 0)] at h0
    rw [h0,add_right_inj,mul_right_inj' hB.ne'] at he
    have ht := ih (Fin.tail m) (Fin.tail l) (fun i => hm i.succ) (fun i => hl i.succ) he
    exact (Fin.cons_self_tail m).symm.trans ((congrArg₂ Fin.cons h0 ht).trans (Fin.cons_self_tail l))

variable {K : Type*} [Field K]

def substitute {d : ℕ} (B : ℕ) (R : MvPolynomial (Fin d) K) : K[X] :=
  ∑ m ∈ R.support, Polynomial.monomial (code B m) (R.coeff m)

private theorem eval_substitute {d : ℕ} (B : ℕ) (R : MvPolynomial (Fin d) K) (t : K) :
    (substitute B R).eval t = MvPolynomial.eval (fun i => t^(B^i.val)) R := by
  simp only [substitute,Polynomial.eval_finsetSum,Polynomial.eval_monomial,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  simp [code,Finset.prod_pow_eq_pow_sum,← pow_mul,mul_comm]

/-- A nonzero eliminant stays nonzero on a monomial curve with weights
1,B,B²,…. In particular the curve is primitive whenever d is positive. -/
theorem monomial_substitution {d : ℕ} {R : MvPolynomial (Fin d) K} (hR : R ≠ 0) :
    ∃ B : ℕ, 2 ≤ B ∧ ∃ q : K[X], q ≠ 0 ∧ ∀ t : K,
      q.eval t = MvPolynomial.eval (fun i => t^(B^i.val)) R := by
  classical
  let bound (m : Fin d →₀ ℕ) := Finset.univ.sup (fun i => m i)
  let B := R.support.sup bound+2
  have hB : 2 ≤ B := by dsimp [B]; omega
  have small (m) (hm : m∈R.support) (i : Fin d) : m i < B := by
    have h1 : m i ≤ bound m := Finset.le_sup (f := fun j => m j) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := bound) hm
    dsimp [B]; omega
  have distinct {m l : Fin d →₀ ℕ} (hm : m∈R.support) (hl : l∈R.support)
      (h : code B m = code B l) : m=l :=
    DFunLike.coe_injective (code_injective (by omega) _ _ (small _ hm) (small _ hl) h)
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hR
  refine ⟨B,hB,substitute B R,?_,eval_substitute B R⟩
  intro he
  have hh := congrArg (fun p : K[X] => p.coeff (code B m)) he
  simp only [substitute,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply,coeff_zero] at hh
  rw [Finset.sum_eq_single m] at hh
  · exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hh)
  · intro l hl hne
    exact if_neg (fun h => hne (distinct hl hm h.symm))
  · exact fun h => (h hm).elim

/-- Suppose the projection of Z is annihilated by a nonzero eliminant and every
nonzero-coordinate fiber is annihilated by a nonzero univariate polynomial.
Then a two-dimensional monomial slice above the reference coordinate has
only finitely many points in Z. The statement includes nonunit complex points. -/
theorem finite_monomial_slice {d : ℕ} (Z : K → (Fin d → K) → Prop)
    (R : MvPolynomial (Fin d) K) (hR : R ≠ 0)
    (hproj : ∀ x z, Z x z → MvPolynomial.eval z R=0)
    (Q : (Fin d → K) → K[X]) (hne : ∀ z, (∀ i,z i≠0) → Q z≠0)
    (hfib : ∀ x z, Z x z → (Q z).eval x=0) :
    ∃ B : ℕ, 2 ≤ B ∧ {s : K×K | s.2 ≠ 0 ∧ Z s.1 (fun i => s.2^(B^i.val))}.Finite := by
  obtain ⟨B,hB,q,hq,eval⟩ := monomial_substitution hR
  let T := q.rootSet K ∩ {t : K | t ≠ 0}
  have ht : T.Finite := (q.rootSet_finite K).inter_of_left _
  let f (t : K) := (fun x : K => (x,t)) '' ((Q (fun i => t^(B^i.val))).rootSet K)
  have hf (t : K) : (f t).Finite := ((Q _).rootSet_finite K).image _
  refine ⟨B,hB,(ht.biUnion (fun t _ => hf t)).subset ?_⟩
  rintro ⟨x,t⟩ ⟨ht0,hxt⟩
  refine Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨⟨?_,ht0⟩,x,?_,rfl⟩⟩
  · apply (mem_rootSet_of_ne hq).mpr
    change q.eval t = 0
    rw [eval]; exact hproj _ _ hxt
  · apply (mem_rootSet_of_ne (hne _ (fun _ => pow_ne_zero _ ht0))).mpr
    simpa using hfib _ _ hxt

/-- Apply the elimination argument directly to the reduced equation D and
its first-coordinate derivative. A coefficient of the original equation H
staying nonzero on the torus excludes entire vertical fibers. -/
theorem finite_singular_slice {d : ℕ} [CharZero K] (Z : K → (Fin d → K) → Prop)
    (D H : (MvPolynomial (Fin d) K)[X])
    (hsq : Squarefree (D.map (algebraMap _ (FractionRing (MvPolynomial (Fin d) K)))))
    (hD : ∀ x z, Z x z → D.eval₂ (MvPolynomial.eval z) x=0)
    (hdD : ∀ x z, Z x z → D.derivative.eval₂ (MvPolynomial.eval z) x=0)
    (hH : ∀ x z, Z x z → H.eval₂ (MvPolynomial.eval z) x=0)
    (j : ℕ) (hc : ∀ z : Fin d → K, (∀ i, z i ≠ 0) → MvPolynomial.eval z (H.coeff j) ≠ 0) :
    ∃ B : ℕ, 2 ≤ B ∧ {s : K×K | s.2 ≠ 0 ∧ Z s.1 (fun i => s.2^(B^i.val))}.Finite := by
  have hcop := (PerfectField.separable_iff_squarefree.mpr hsq)
  rw [Polynomial.separable_def,Polynomial.derivative_map] at hcop
  obtain ⟨R,U,V,hR,he⟩ := clear_bezout D D.derivative hcop
  refine finite_monomial_slice Z R hR ?_ (fun z => H.map (MvPolynomial.eval z)) ?_ ?_
  · intro x z hx
    have e := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval z) x) he
    simp only [map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      hD _ _ hx,hdD _ _ hx,mul_zero,add_zero] at e
    exact e.symm
  · intro z hz hzero
    apply hc z hz
    have e := congrArg (fun p : K[X] => p.coeff j) hzero
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using e
  · intro x z h
    rw [Polynomial.eval_map]; exact hH _ _ h

end SinSum.Elimination
