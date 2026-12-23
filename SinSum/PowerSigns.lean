module

public import SinSum.TrigRows
public import SinSum.ReferenceBranch

@[expose] public section

/-! The algebraic divisor and finite-power checks at a sign-changing chart node. -/
open scoped BigOperators
open UnitAddTorus
noncomputable section
namespace SinSum.MomentCuts
variable {K F : Type*} [Field K] [Field F] {n d : ℕ}

theorem ev_ext (φ : F →+* ℂ) {P Q : Laurent F d} (he : ∀ θ, ev φ θ P=ev φ θ Q) : P=Q := by
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro h
  apply φ.injective
  let t : Laurent F d := AddMonoidAlgebra.single (-h) 1
  calc
    φ (P.coeff h) = φ ((P*t).coeff 0) := by simp [t,AddMonoidAlgebra.coeff_mul_single_apply]
    _ = φ ((Q*t).coeff 0) := by
      rw [←integral_ev,←integral_ev]
      congr 1; funext x; rw [map_mul,map_mul,he]
    _ = φ (Q.coeff h) := by simp [t,AddMonoidAlgebra.coeff_mul_single_apply]

def doubledLevel (η : K →+* F) (j : F) (B : IMat n d) (c : K) : Laurent F d :=
  wavePoly j (fun i k => 2*B i k) - AddMonoidAlgebra.single 0 (η c)

theorem ev_doubledLevel (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ))
    (j : F) (hj : φ j=Complex.I) (B : IMat n d) (c : K) (x : UnitAddTorus (Fin d)) :
    ev φ x (doubledLevel η j B c) = ((torusWave B ((2:ℤ) • x) - ψ c : ℝ):ℂ) := by
  simp only [doubledLevel,map_sub,ev_wavePoly φ j hj (fun i k => 2*B i k) x,ev_single,mFourier_zero,ContinuousMap.one_apply,
    mul_one,hη,Complex.ofReal_sub]
  congr 2
  change (∑ i, ((AddCircle.toCircle (∑ k,(2*B i k) • x k):ℂ)).im) = _
  apply Finset.sum_congr rfl; intro i _
  congr 3
  apply Finset.sum_congr rfl; intro k _
  simp [mul_comm (2:ℤ),mul_smul]

theorem laurent_factor (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ))
    (j : F) (hj : φ j=Complex.I) (B : IMat n d) (c : K) (D : Chart.Poly d K)
    (fac : ∃ (b : Fin d → ℕ) (P : Chart.Poly d K), D ∣ P ∧
      ∀ t, torusWave B ((2:ℤ) • t) - ψ c = Chart.pad ψ P b (Chart.sn t) (Chart.cr t)) :
    chartPoly η j D ∣ doubledLevel η j B c := by
  obtain ⟨b,P,⟨A,hP⟩,he⟩ := fac
  let Y : Laurent F d := ∏ i, (cosinePoly (Pi.single i 1))^(b i-P.degreeOf i)
  refine ⟨Y*chartPoly η j A,ev_ext φ (fun x => ?_)⟩
  rw [ev_doubledLevel φ ψ η hη j hj,he,Chart.pad,hP,Chart.homValue_mul]
  simp only [Y,map_mul,map_prod,map_pow,ev_cosinePoly,ev_chartPoly φ ψ η hη j hj,
    mFourier_single,AddCircle.fourier_apply,one_zsmul,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow]
  change _ = (Chart.homValue ψ D (Chart.sn x) (Chart.cr x):ℂ) * (_ * (Chart.homValue ψ A (Chart.sn x) (Chart.cr x):ℂ))
  rw [hP]
  simp [Chart.cr]
  ring

/-- The only inequalities here involve finitely many supplied coefficients and integers. -/
structure PowerCheck (φ : F →+* ℂ) (P : Laurent F d) where
  input : ScalarRows F d
  represents : ScalarRows.polynomial input = P
  shift : ℕ
  exponent : ℕ
  bound : (∑ h∈P.coeff.support,‖φ (P.coeff h)‖) ≤ shift
  test : (shift:ℝ)^exponent <
    (φ (ScalarRows.coefficient (ScalarRows.power ((0,(shift:F))::input) exponent) 0)).re

def PowerCheck.rows {φ : F →+* ℂ} {P : Laurent F d} (w : PowerCheck φ P) :=
  ScalarRows.cutRows ((0,(w.shift:F))::w.input) w.exponent

theorem PowerCheck.proper {φ : F →+* ℂ} {P : Laurent F d} (w : PowerCheck φ P)
    {h} (hh : h∈w.rows) : h≠0 := by
  simpa using (List.mem_filter.mp hh).2

theorem PowerCheck.exists_of_positive (φ : F →+* ℂ) (P : Laurent F d)
    (f : C(UnitAddTorus (Fin d),ℝ)) (rep : ∀ x,ev φ x P=(f x:ℂ))
    (above : ∃ x,0<f x) : Nonempty (PowerCheck φ P) := by
  obtain ⟨k,ht,_⟩ := signed_rows_nat_shift φ (rowsOf P) f (by simpa only [polynomial_rowsOf] using rep) above
  simp only [polynomial_rowsOf] at ht
  exact ⟨⟨rowsOf P,polynomial_rowsOf P,_,k,Nat.le_ceil _,ht⟩⟩

theorem PowerCheck.forces {φ : F →+* ℂ} {P : Laurent F d} (w : PowerCheck φ P)
    (f : C(UnitAddTorus (Fin d),ℝ)) (rep : ∀ x,ev φ x P=(f x:ℂ))
    (z : Fin d → ℤ) (miss : ∀t,f (integerCircle z t)≤0) :
    ∃ h∈w.rows, (∑ i,h i*z i)=0 := by
  let q : ScalarRows F d := (0,(w.shift:F))::w.input
  let g : C(UnitAddTorus (Fin d),ℝ) := ContinuousMap.const _ (w.shift:ℝ) + f
  have he (t) : ev φ t (ScalarRows.polynomial q) = (g t:ℂ) := by
    simp [q,g,ScalarRows.polynomial_cons,w.represents,ev_single,mFourier_zero,rep]
  have hn (t) : 0≤g t := by
    have hh := (ScalarRows.coefficient_bound φ P t).trans w.bound
    rw [rep,Complex.norm_real,Real.norm_eq_abs] at hh
    change 0≤(w.shift:ℝ)+f t
    linarith [(abs_le.mp hh).1]
  have hm (t) : g (integerCircle z t)≤(w.shift:ℝ) := by
    change (w.shift:ℝ)+f _ ≤ w.shift; linarith [miss t]
  have ht := w.test
  rw [ScalarRows.power_coefficient] at ht
  obtain ⟨h,hh,hz,hd⟩ := power_forces_cut g hn φ (ScalarRows.polynomial q) he _ ht z hm
  rw [←ScalarRows.polynomial_power] at hh
  have mem : h ∈ (ScalarRows.power q w.exponent).map Prod.fst := ScalarRows.row_mem _ hh
  exact ⟨h,List.mem_filter.mpr ⟨mem,by simpa using hz⟩,hd⟩

end SinSum.MomentCuts
