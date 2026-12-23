module

public import SinSum.MomentCuts

@[expose] public section

/-! An executable list implementation of the open-level constant-term test. -/
open scoped BigOperators
open UnitAddTorus
namespace SinSum.MomentCuts

abbrev ScalarRows (K : Type*) (d : ℕ) := List ((Fin d → ℤ) × K)

namespace ScalarRows
variable {K : Type*} [CommRing K] {d : ℕ}

/-- A coefficient-only lower bound suffices for the positive shift. -/
theorem coefficient_bound (φ : K →+* ℂ) (P : Laurent K d) (x : UnitAddTorus (Fin d)) :
    ‖ev φ x P‖ ≤ ∑ h∈P.coeff.support, ‖φ (P.coeff h)‖ := by
  rw [ev_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (((mFourier h).norm_coe_le_norm x).trans_eq mFourier_norm)

def mul (p q : ScalarRows K d) : ScalarRows K d :=
  p.flatMap (fun a => q.map (fun b => (a.1+b.1,a.2*b.2)))

def power (p : ScalarRows K d) : ℕ → ScalarRows K d
  | 0 => [(0,1)]
  | n+1 => mul (power p n) p

def coefficient (q : ScalarRows K d) (h : Fin d → ℤ) : K :=
  (q.map (fun a => if a.1=h then a.2 else 0)).sum

def cutRows (p : ScalarRows K d) (k : ℕ) : List (Fin d → ℤ) :=
  ((power p k).map Prod.fst).filter (· != 0)

noncomputable def polynomial (p : ScalarRows K d) : Laurent K d :=
  (p.map (fun a => AddMonoidAlgebra.single a.1 a.2)).sum

theorem polynomial_cons (a : (Fin d → ℤ) × K) (p : ScalarRows K d) :
    polynomial (a::p) = AddMonoidAlgebra.single a.1 a.2 + polynomial p := by
  simp [polynomial]

theorem polynomial_mul (p q : ScalarRows K d) : polynomial (mul p q) = polynomial p * polynomial q := by
  induction p with
  | nil => simp [mul,polynomial]
  | cons a p ih =>
    have he : polynomial (q.map (fun b => (a.1+b.1,a.2*b.2))) =
        AddMonoidAlgebra.single a.1 a.2*polynomial q := by
      clear ih
      induction q with
      | nil => simp [polynomial]
      | cons b q hi =>
        simp only [List.map_cons,polynomial_cons,mul_add,AddMonoidAlgebra.single_mul_single,hi]
    change polynomial (q.map _ ++ mul p q) = _
    have happ (u v : ScalarRows K d) : polynomial (u++v)=polynomial u+polynomial v := by
      simp [polynomial]
    rw [happ,he,ih,polynomial_cons,add_mul]

theorem polynomial_power (p : ScalarRows K d) (n : ℕ) : polynomial (power p n)=polynomial p^n := by
  induction n with
  | zero => simp [power,polynomial,AddMonoidAlgebra.one_def]
  | succ n ih => rw [power,polynomial_mul,ih,pow_succ]

theorem polynomial_coeff (q : ScalarRows K d) (h : Fin d → ℤ) :
    (polynomial q).coeff h = coefficient q h := by
  induction q with
  | nil => simp [polynomial,coefficient]
  | cons a q ih =>
    rw [polynomial_cons,AddMonoidAlgebra.coeff_add,add_apply,ih]
    simp [coefficient,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,eq_comm]

theorem row_mem (q : ScalarRows K d) {h : Fin d → ℤ} (hn : h∈(polynomial q).coeff.support) :
    h∈q.map Prod.fst := by
  by_contra hbad
  have hzero (a : (Fin d → ℤ) × K) (ha : a∈q) : a.1≠h := fun he =>
    hbad (List.mem_map.mpr ⟨a,ha,he⟩)
  have hs : coefficient q h=0 := by
    unfold coefficient
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    rw [if_neg (hzero _ ha)]
  exact (Finsupp.mem_support_iff.mp hn) ((polynomial_coeff q h).trans hs)

/-- For any input coefficient ring with exact arithmetic, this finite list
calculation computes the coefficient used in the decision test. -/
theorem power_coefficient (p : ScalarRows K d) (k : ℕ) :
    coefficient (power p k) 0 = (polynomial p^k).coeff 0 := by
  rw [←polynomial_coeff,polynomial_power]

end ScalarRows

variable {K : Type*} [CommRing K] {d : ℕ}

/-- A supplied finite bound for the absolute value suffices to shift a signed
trigonometric polynomial. Its computable power test eventually finds a cut. -/
theorem signed_rows_search (φ : K →+* ℂ) (p : ScalarRows K d)
    (f : C(UnitAddTorus (Fin d),ℝ)) (rep : ∀ x,ev φ x (ScalarRows.polynomial p)=(f x:ℂ))
    (R : ℕ) (hR : ∀ x, - (R:ℝ)≤f x) (above : ∃ x,0<f x) :
    let q : ScalarRows K d := (0,(R:K))::p
    ∃ k : ℕ, (R:ℝ)^k < (φ (ScalarRows.coefficient (ScalarRows.power q k) 0)).re ∧
      ∀ z : Fin d → ℤ, (∀ t, f (integerCircle z t)≤0) →
        ∃ h ∈ ScalarRows.cutRows q k, (∑ i,h i*z i)=0 := by
  intro q
  let g : C(UnitAddTorus (Fin d),ℝ) := ContinuousMap.const _ (R:ℝ) + f
  have hg (x) : 0 ≤ g x := by change 0≤(R:ℝ)+f x; linarith [hR x]
  have he (x) : ev φ x (ScalarRows.polynomial q) = (g x:ℂ) := by
    rw [show q = _ :: p from rfl,ScalarRows.polynomial_cons,map_add,rep]
    change ev φ x (AddMonoidAlgebra.single 0 (R:K)) + _ = (((R:ℝ)+f x:ℝ):ℂ)
    have hsingle : ev φ x (AddMonoidAlgebra.single 0 (R:K))=(R:ℂ) := by
      rw [ev_eq]
      change (Finsupp.single 0 (R:K)).sum (fun h w => φ w* mFourier h x) = _
      rw [Finsupp.sum_single_index (by simp)]
      simp [mFourier_zero]
    simp [hsingle]
  have high : ∃x,(R:ℝ)<g x := by
    obtain ⟨x,hx⟩ := above
    exact ⟨x,by change (R:ℝ)<R+f x; linarith⟩
  obtain ⟨k,hk⟩ := power_search (Nat.cast_nonneg R) g hg high φ _ he
  refine ⟨k,by rwa [ScalarRows.power_coefficient],?_⟩
  intro z hz
  have hmiss (t) : g (integerCircle z t) ≤ (R:ℝ) := by
    change (R:ℝ)+f _≤R; linarith [hz t]
  obtain ⟨m,hm,hn,hd⟩ := power_forces_cut g hg φ _ he k hk z hmiss
  rw [←ScalarRows.polynomial_power] at hm
  exact ⟨m,List.mem_filter.mpr ⟨ScalarRows.row_mem _ hm,by simpa using hn⟩,hd⟩

theorem signed_rows_nat_shift (φ : K →+* ℂ) (p : ScalarRows K d)
    (f : C(UnitAddTorus (Fin d),ℝ)) (rep : ∀ x,ev φ x (ScalarRows.polynomial p)=(f x:ℂ))
    (above : ∃ x,0<f x) :
    let R : ℕ := ⌈∑ h∈(ScalarRows.polynomial p).coeff.support, ‖φ ((ScalarRows.polynomial p).coeff h)‖⌉₊
    let q : ScalarRows K d := (0,(R:K))::p
    ∃ k : ℕ, (R:ℝ)^k < (φ (ScalarRows.coefficient (ScalarRows.power q k) 0)).re ∧
      ∀ z : Fin d → ℤ, (∀ t, f (integerCircle z t)≤0) →
        ∃ h ∈ ScalarRows.cutRows q k, (∑ i,h i*z i)=0 := by
  intro R
  apply signed_rows_search φ p f rep R _ above
  intro x
  have h := ScalarRows.coefficient_bound φ (ScalarRows.polynomial p) x
  rw [rep,Complex.norm_real,Real.norm_eq_abs] at h
  have ha := (abs_le.mp (h.trans (Nat.le_ceil _))).1
  exact ha

end SinSum.MomentCuts
