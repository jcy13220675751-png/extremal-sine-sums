module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Compact penalization of a polynomial maximization problem. A prescribed
positive sequence is retained up to subsequence, allowing transcendental scales. -/
open Set Filter Topology
open scoped BigOperators
noncomputable section
namespace SinSum.Penalty

def score {X : Type*} (P Q R : X → ℝ) (t : ℝ) (x : X) := t*P x-Q x-t^2*R x

theorem compact_penalty {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} (hS : IsCompact S) {P Q R : X → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (hR : Continuous R) (hn : ∀ x∈S,0≤Q x) (hne : ∃ x∈S,Q x=0)
    (inside : ∀ x∈S,Q x=0 → x∈interior S) {t : ℕ → ℝ} (ht : ∀ k,0<t k) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∃ z : ℕ → X, ∃ x∈S,
      Tendsto z atTop (𝓝 x) ∧ Q x=0 ∧ (∀ a∈S,Q a=0 → P a≤P x) ∧
      (∀ k,z k∈S ∧ IsMaxOn (score P Q R (t (e k))) S (z k)) ∧
      ∀ᶠ k in atTop, IsLocalMax (score P Q R (t (e k))) (z k) := by
  obtain ⟨v,hv,hQv⟩ := hne
  have max (k : ℕ) := hS.exists_isMaxOn ⟨v,hv⟩
    (((continuous_const.mul hP).sub hQ).sub (continuous_const.mul hR)).continuousOn (f:=score P Q R (t k))
  choose w hw hmax using max
  obtain ⟨x,hx,e,he,hz⟩ := hS.tendsto_subseq hw
  let z := w ∘ e
  have lim : Tendsto (t ∘ e) atTop (𝓝 0) := ht0.comp he.tendsto_atTop
  have limP : Tendsto (P ∘ z) atTop (𝓝 (P x)) := hP.continuousAt.tendsto.comp hz
  have limQ : Tendsto (Q ∘ z) atTop (𝓝 (Q x)) := hQ.continuousAt.tendsto.comp hz
  have limR : Tendsto (R ∘ z) atTop (𝓝 (R x)) := hR.continuousAt.tendsto.comp hz
  have right : Tendsto (fun k => score P Q R (t (e k)) (z k)) atTop (𝓝 (-Q x)) := by
    simpa only [Function.comp_apply,score,zero_mul,zero_sub,zero_pow (by decide : 2≠0),sub_zero]
      using ((lim.mul limP).sub limQ).sub ((lim.pow 2).mul limR)
  have left : Tendsto (fun k => score P Q R (t (e k)) v) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,score,zero_mul,hQv,sub_self,zero_pow (by decide : 2≠0),sub_zero]
      using ((lim.mul (tendsto_const_nhds (x:=P v))).sub (tendsto_const_nhds (x:=Q v))).sub
        ((lim.pow 2).mul (tendsto_const_nhds (x:=R v)))
  have dom := le_of_tendsto_of_tendsto' left right (fun k => (isMaxOn_iff.mp (hmax (e k))) v hv)
  have zero : Q x=0 := le_antisymm (by linarith) (hn x hx)
  refine ⟨e,he,z,x,hx,hz,zero,?_,fun k => ⟨hw _,hmax _⟩,?_⟩
  · intro a ha hqa
    have bigger (k : ℕ) : P a - t (e k) * R a ≤ P (z k)-t (e k)*R (z k) := by
      have h := isMaxOn_iff.mp (hmax (e k)) a ha
      apply (mul_le_mul_iff_right₀ (ht (e k))).mp
      change score P Q R (t (e k)) a ≤ score P Q R (t (e k)) (z k) at h
      dsimp [score] at h
      rw [hqa] at h
      nlinarith only [h,hn (z k) (hw (e k))]
    have first : Tendsto (fun k => P a-t (e k)*R a) atTop (𝓝 (P a)) := by
      simpa using (tendsto_const_nhds (x:=P a)).sub (lim.mul (tendsto_const_nhds (x:=R a)))
    have second : Tendsto (fun k => P (z k)-t (e k)*R (z k)) atTop (𝓝 (P x)) := by
      simpa using limP.sub (lim.mul limR)
    exact le_of_tendsto_of_tendsto' first second bigger
  · have hi : ∀ᶠ k in atTop,z k∈interior S := hz.eventually (isOpen_interior.mem_nhds (inside _ hx zero))
    exact hi.mono (fun k hk => (hmax (e k)).isLocalMax (mem_interior_iff_mem_nhds.mp hk))

open MvPolynomial
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinatePower (N : ℕ) : MvPolynomial ι ℚ := ∑ i,(X i)^(2*N)

theorem eval_continuous (P : MvPolynomial ι ℚ) : Continuous (fun z : ι→ℝ => aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const (X:=ι→ℝ) (y:=(a:ℝ)))
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (continuous_apply i)

theorem axis_deriv (P : MvPolynomial ι ℚ) (z : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => aeval (Function.update z i s) P) (aeval z (pderiv i P)) (z i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const (z i) (a:ℝ)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p k ih =>
    by_cases he : k=i
    · subst k
      simpa [pderiv_mul,Function.update_self,add_comm,mul_comm] using ih.fun_mul (hasDerivAt_id' (z i))
    · simpa [pderiv_mul,he,Function.update_of_ne,mul_comm] using ih.fun_mul (hasDerivAt_const (z i) (z k))

theorem eval_coordinatePower_deriv (N : ℕ) (z : ι→ℝ) (i : ι) :
    aeval z (pderiv i (coordinatePower N))=(2*N:ℕ)*z i^(2*N-1) := by
  classical
  simp only [coordinatePower,map_sum,pderiv_pow,map_mul,map_natCast,map_pow,aeval_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · simp

theorem local_stationary (P Q : MvPolynomial ι ℚ) (N : ℕ) (t : ℝ) (z : ι → ℝ)
    (mx : IsLocalMax (score (fun y => aeval y P) (fun y => aeval y Q)
      (fun y => aeval y (coordinatePower N)) t) z) (i : ι) :
    (2*N:ℕ)*t^2*z i^(2*N-1) = t*aeval z (pderiv i P)-aeval z (pderiv i Q) := by
  let path (s : ℝ) := Function.update z i s
  have eq : path (z i)=z := Function.update_eq_self i z
  have cp : Continuous path := by
    apply continuous_pi; intro k
    by_cases hk : k=i
    · subst k; simpa [path] using (continuous_id' : Continuous (fun t : ℝ => t))
    · simp [path,Function.update_of_ne,hk,continuous_const]
  have high := (eq ▸ mx : IsLocalMax _ (path (z i))).comp_continuous cp.continuousAt
  have deriv := (((axis_deriv P z i).const_mul t).sub (axis_deriv Q z i)).sub
    ((axis_deriv (coordinatePower N) z i).const_mul (t^2))
  have hzero := high.hasDerivAt_eq_zero deriv
  rw [eval_coordinatePower_deriv] at hzero
  linear_combination -hzero

theorem polynomial_penalty {S : Set (ι → ℝ)} (hS : IsCompact S)
    (P Q : MvPolynomial ι ℚ) (N : ℕ) (hn : ∀ x∈S,0≤aeval x Q)
    (hne : ∃ x∈S,aeval x Q=0) (inside : ∀ x∈S,aeval x Q=0 → x∈interior S)
    {t : ℕ → ℝ} (ht : ∀ k,0<t k) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ e : ℕ→ℕ, StrictMono e ∧ ∃ z : ℕ→(ι→ℝ), ∃ x∈S,
      Tendsto z atTop (𝓝 x) ∧ aeval x Q=0 ∧ (∀ a∈S,aeval a Q=0 → aeval a P≤aeval x P) ∧
      ∀ᶠ k in atTop, ∀ i, (2*N:ℕ)*(t (e k))^2*z k i^(2*N-1)=
        t (e k)*aeval (z k) (pderiv i P)-aeval (z k) (pderiv i Q) := by
  obtain ⟨e,he,z,x,hx,hz,hQ,hm,_,hl⟩ := compact_penalty hS (eval_continuous P) (eval_continuous Q)
    (eval_continuous (coordinatePower N)) hn hne inside ht ht0
  exact ⟨e,he,z,x,hx,hz,hQ,hm,hl.mono (fun _ hh i => local_stationary P Q N _ _ hh i)⟩

def circleConstraint : MvPolynomial (ι⊕ι) ℚ :=
  ∑ i : ι, ((X (Sum.inl i) : MvPolynomial (ι⊕ι) ℚ)^2 + X (Sum.inr i)^2 - 1)^2

def onCircles (z : (ι⊕ι)→ℝ) : Prop := ∀ i,z (.inl i)^2+z (.inr i)^2=1

theorem circleConstraint_eval (z : (ι⊕ι)→ℝ) :
    aeval z circleConstraint = ∑ i,(z (.inl i)^2+z (.inr i)^2-1)^2 := by
  simp [circleConstraint]

theorem circleConstraint_zero (z : (ι⊕ι)→ℝ) : aeval z circleConstraint=0 ↔ onCircles z := by
  rw [circleConstraint_eval,Fintype.sum_eq_zero_iff_of_nonneg (fun i => sq_nonneg _)]
  constructor
  · intro e i
    have hi := congrFun e i
    change (z (.inl i)^2+z (.inr i)^2-1)^2=0 at hi
    nlinarith
  · intro h
    funext i
    change (z (.inl i)^2+z (.inr i)^2-1)^2=0
    rw [h i]; norm_num

def cube (ι : Type*) := Icc (fun _ : ι => (-2:ℝ)) (fun _ => 2)

theorem circles_interior {z : (ι⊕ι)→ℝ} (hz : onCircles z) : z∈interior (cube (ι⊕ι)) := by
  have bounds (a : ι⊕ι) : (-2:ℝ)<z a ∧ z a<2 := by
    cases a with
    | inl i => constructor <;> nlinarith [hz i,sq_nonneg (z (.inr i))]
    | inr i => constructor <;> nlinarith [hz i,sq_nonneg (z (.inl i))]
  exact mem_interior_iff_mem_nhds.mpr (pi_Icc_mem_nhds (fun i => (bounds i).1) (fun i => (bounds i).2))

/-- The specific compact cube and the polynomial defining the product of unit circles
give the interior stationary sequence with no regularity assumptions on the objective. -/
theorem circle_penalty (P : MvPolynomial (ι⊕ι) ℚ) (N : ℕ)
    {t : ℕ→ℝ} (ht : ∀ k,0<t k) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ e : ℕ→ℕ, StrictMono e ∧ ∃ z : ℕ→((ι⊕ι)→ℝ), ∃ x,
      Tendsto z atTop (𝓝 x) ∧ onCircles x ∧ (∀ a,onCircles a → aeval a P≤aeval x P) ∧
      ∀ᶠ k in atTop, ∀ i, (2*N:ℕ)*(t (e k))^2*z k i^(2*N-1)=
        t (e k)*aeval (z k) (pderiv i P)-aeval (z k) (pderiv i circleConstraint) := by
  let v : ι⊕ι→ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hzero : onCircles v := by intro i; simp [v]
  obtain ⟨e,he,z,x,_,hz,hQ,hm,hl⟩ := polynomial_penalty (S:=cube (ι⊕ι)) isCompact_Icc P
    circleConstraint N (fun a _ => by rw [circleConstraint_eval]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _))
    ⟨v,interior_subset (circles_interior hzero),(circleConstraint_zero v).mpr hzero⟩
    (fun a _ h => circles_interior ((circleConstraint_zero _).mp h)) ht ht0
  exact ⟨e,he,z,x,hz,(circleConstraint_zero _).mp hQ,fun a ha =>
    hm a (interior_subset (circles_interior ha)) ((circleConstraint_zero _).mpr ha),hl⟩

end SinSum.Penalty
