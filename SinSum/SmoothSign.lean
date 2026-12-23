module

public import SinSum.MomentCuts
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open scoped BigOperators
open UnitAddTorus

namespace SinSum
open MomentCuts

private theorem character_point_add {d : ℕ} (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  change (∏ j, AddCircle.fourier (k j) (x j + y j)) =
    (∏ j, AddCircle.fourier (k j) (x j)) * (∏ j, AddCircle.fourier (k j) (y j))
  simp only [AddCircle.fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,
    Finset.prod_mul_distrib]

private theorem character_twice {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    mFourier k ((2:ℤ) • x) = mFourier (k+k) x := by
  rw [two_zsmul,character_point_add,mFourier_add]

private theorem character_derivative {d : ℕ} (k : Fin d → ℤ) (p : UnitAddTorus (Fin d))
    (i : Fin d) :
    HasDerivAt (fun u : ℝ => mFourier k (p + Pi.single i (u:UnitAddCircle)))
      (mFourier k p * (2 * (Real.pi:ℂ) * Complex.I * (k i:ℂ))) 0 := by
  let a : ℂ := 2 * (Real.pi:ℂ) * Complex.I * (k i:ℂ)
  have he (u : ℝ) : mFourier k (p + Pi.single i (u:UnitAddCircle)) =
      mFourier k p * Complex.exp (a * (u:ℂ)) := by
    rw [character_point_add]
    congr 1
    change (∏ j, AddCircle.fourier (k j) ((Pi.single i (u:UnitAddCircle) : UnitAddTorus (Fin d)) j)) = _
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, AddCircle.fourier_eval_zero]
    · simp
  simp_rw [he]
  have hid : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  simpa only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,mul_one] using
    ((hid.const_mul a).cexp.const_mul (mFourier k p))

private theorem doubled_derivative {d : ℕ} (D : Laurent ℂ d) (x p : UnitAddTorus (Fin d))
    (hp : (2:ℤ) • p = x) (i : Fin d) :
    HasDerivAt (fun u : ℝ => ev (RingHom.id ℂ) ((2:ℤ) • (p + Pi.single i (u:UnitAddCircle))) D)
      ((4 * (Real.pi:ℂ) * Complex.I) *
        (∑ k ∈ D.coeff.support, (k i:ℂ) * D.coeff k * mFourier k x)) 0 := by
  simp only [ev_eq, RingHom.id_apply, character_twice, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro k _
  have e : D.coeff k * (mFourier (k+k) p * (2 * (Real.pi:ℂ) * Complex.I * ((k+k) i:ℂ))) =
      4 * (Real.pi:ℂ) * Complex.I * ((k i:ℂ) * D.coeff k * mFourier k x) := by
    rw [← character_twice,hp,Pi.add_apply,Int.cast_add]
    ring
  rw [← e]
  exact (character_derivative (k+k) p i).const_mul (D.coeff k)

private theorem signs_of_derivative {f : ℝ → ℂ} {a : ℂ}
    (hf : HasDerivAt f a 0) (ha : a ≠ 0) (hzero : f 0 = 0) (hreal : ∀ u, (f u).im = 0) :
    (∃ u, 0 < (f u).re) ∧ (∃ u, (f u).re < 0) := by
  have hre : HasDerivAt (fun u => (f u).re) a.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  have him : HasDerivAt (fun u => (f u).im) a.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  have hz : a.im = 0 := by
    simp_rw [hreal] at him
    exact him.unique (hasDerivAt_const _ _)
  have hne : a.re ≠ 0 := fun h => ha (Complex.ext h hz)
  constructor
  · by_contra! h
    have hm : IsLocalMax (fun u => (f u).re) 0 :=
      Filter.Eventually.of_forall fun u => by simpa only [hzero, Complex.zero_re] using h u
    exact hne (hm.hasDerivAt_eq_zero hre)
  · by_contra! h
    have hm : IsLocalMin (fun u => (f u).re) 0 :=
      Filter.Eventually.of_forall fun u => by simpa only [hzero, Complex.zero_re] using h u
    exact hne (hm.hasDerivAt_eq_zero hre)

/-- A real-valued doubled Laurent factor changes sign at a torus zero where one
logarithmic partial derivative is nonzero. The derivative calculation uses a real
coordinate path through a half of the given phase. -/
theorem smooth_sign {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (b : Fin d → ℤ) (s : ℂ) (hs : s ≠ 0)
    (hreal : ∀ t : UnitAddTorus (Fin d),
      (s * mFourier b t * ev (RingHom.id ℂ) ((2:ℤ) • t) D).im = 0)
    (x : UnitAddTorus (Fin d)) (hzero : ev (RingHom.id ℂ) x D = 0)
    (i : Fin d) (hn : (∑ k ∈ D.coeff.support, (k i:ℂ) * D.coeff k * mFourier k x) ≠ 0) :
    (∃ t : UnitAddTorus (Fin d), 0 < (s * mFourier b t * ev (RingHom.id ℂ) ((2:ℤ) • t) D).re) ∧
    (∃ t : UnitAddTorus (Fin d), (s * mFourier b t * ev (RingHom.id ℂ) ((2:ℤ) • t) D).re < 0) := by
  have half (z : UnitAddCircle) : ∃ w : UnitAddCircle, (2:ℤ) • w = z := by
    obtain ⟨r,_,rfl⟩ := AddCircle.eq_coe_Ico z
    refine ⟨((r/2:ℝ):UnitAddCircle),?_⟩
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_ofNat]
    congr 1
    ring
  choose p hp using fun j => half (x j)
  have hpx : (2:ℤ) • p = x := funext hp
  let curve (u : ℝ) := p + Pi.single i (u:UnitAddCircle)
  have hbase : curve 0 = p := by simp [curve]
  let f (u : ℝ) := s * mFourier b (curve u) * ev (RingHom.id ℂ) ((2:ℤ) • curve u) D
  let a := s * mFourier b p * ((4 * (Real.pi:ℂ) * Complex.I) *
    (∑ k ∈ D.coeff.support, (k i:ℂ) * D.coeff k * mFourier k x))
  have hchar : mFourier b p ≠ 0 := by
    intro h
    have he : mFourier (b + -b) p = mFourier b p * mFourier (-b) p := mFourier_add
    simp [h,mFourier_zero] at he
  have ha : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs hchar)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
        Real.pi_ne_zero)) Complex.I_ne_zero) hn)
  have h0 : f 0 = 0 := by simp only [f,hbase,hpx,hzero,mul_zero]
  have hf : HasDerivAt f a 0 := by
    have ht := ((character_derivative b p i).const_mul s).mul (doubled_derivative D x p hpx i)
    have he : p + Pi.single i ((0:ℝ):UnitAddCircle) = p := hbase
    simpa only [he,hpx,hzero,mul_zero,zero_add] using! ht
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := signs_of_derivative hf ha h0 (fun u => hreal (curve u))
  exact ⟨⟨curve u,hu⟩,⟨curve v,hv⟩⟩

end SinSum
