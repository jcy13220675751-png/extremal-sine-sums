module

public import SinSum.ComputableCuts
public import SinSum.ProjectiveChart
public import SinSum.MatrixModel

@[expose] public section

/-! Exact Laurent encodings of the sine objective and the two signs of its real chart factor. -/
open scoped BigOperators
open UnitAddTorus
noncomputable section
namespace SinSum.MomentCuts
variable {F K : Type*} [Field F] [Field K] {d n : ℕ}

def rowsOf (P : Laurent F d) : ScalarRows F d :=
  P.coeff.support.toList.map (fun h => (h,P.coeff h))

theorem polynomial_rowsOf (P : Laurent F d) : ScalarRows.polynomial (rowsOf P)=P := by
  simp only [rowsOf,ScalarRows.polynomial,List.map_map,Finset.sum_map_toList]
  exact AddMonoidAlgebra.sum_coeff_single P

theorem ev_single (φ : F →+* ℂ) (x : UnitAddTorus (Fin d)) (h : Fin d → ℤ) (a : F) :
    ev φ x (AddMonoidAlgebra.single h a) = φ a * mFourier h x := by
  rw [ev_eq]
  change (Finsupp.single h a).sum (fun h w => φ w*mFourier h x) = _
  rw [Finsupp.sum_single_index (by simp)]

def sinePoly (j : F) (h : Fin d → ℤ) : Laurent F d :=
  AddMonoidAlgebra.single h (1/(2*j)) - AddMonoidAlgebra.single (-h) (1/(2*j))

def cosinePoly (h : Fin d → ℤ) : Laurent F d :=
  AddMonoidAlgebra.single h (1/2) + AddMonoidAlgebra.single (-h) (1/2)

theorem ev_sinePoly (φ : F →+* ℂ) (j : F) (hj : φ j=Complex.I)
    (x : UnitAddTorus (Fin d)) (h : Fin d → ℤ) :
    ev φ x (sinePoly j h) = ((mFourier h x).im:ℂ) := by
  simp only [sinePoly,map_sub,ev_single,map_div₀,map_one,map_mul,map_ofNat,hj,mFourier_neg]
  rw [←mul_sub,Complex.sub_conj]
  push_cast
  field_simp

theorem ev_cosinePoly (φ : F →+* ℂ) (x : UnitAddTorus (Fin d)) (h : Fin d → ℤ) :
    ev φ x (cosinePoly h) = ((mFourier h x).re:ℂ) := by
  simp only [cosinePoly,map_add,ev_single,map_div₀,map_one,map_ofNat,mFourier_neg]
  rw [←mul_add,Complex.add_conj]
  push_cast
  ring

private theorem phase_row (h : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    mFourier h x = (AddCircle.toCircle (∑ i,h i • x i):ℂ) := by
  change (∏ i,AddCircle.fourier (h i) (x i))=_
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih]; simp [AddCircle.fourier_apply,AddCircle.toCircle_add]

def wavePoly (j : F) (B : IMat n d) : Laurent F d := ∑ i,sinePoly j (B i)

theorem ev_wavePoly (φ : F →+* ℂ) (j : F) (hj : φ j=Complex.I) (B : IMat n d)
    (x : UnitAddTorus (Fin d)) : ev φ x (wavePoly j B)=(torusWave B x:ℂ) := by
  change ev φ x (∑ i,sinePoly j (B i)) = ((∑ i,((AddCircle.toCircle (∑ k,B i k • x k):ℂ)).im:ℝ):ℂ)
  simp only [map_sum,ev_sinePoly φ j hj,phase_row,Complex.ofReal_sum]

def chartPoly (η : K →+* F) (j : F) (D : MvPolynomial (Fin d) K) : Laurent F d :=
  ∑ m∈D.support, (AddMonoidAlgebra.single 0 (η (D.coeff m))) *
    ∏ i,(sinePoly j (Pi.single i 1)) ^ (m i) * (cosinePoly (Pi.single i 1)) ^ (D.degreeOf i - m i)

theorem ev_chartPoly (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ))
    (j : F) (hj : φ j=Complex.I) (D : MvPolynomial (Fin d) K) (x : UnitAddTorus (Fin d)) :
    ev φ x (chartPoly η j D) = (Chart.circleLift ψ D x : ℂ) := by
  change ev φ x _ = ((∑ m∈D.support,ψ (D.coeff m) * ∏ i,
    ((AddCircle.toCircle (x i):ℂ).im)^(m i) * ((AddCircle.toCircle (x i):ℂ).re)^(D.degreeOf i-m i):ℝ):ℂ)
  simp [chartPoly,ev_single,ev_sinePoly φ j hj,ev_cosinePoly,mFourier_zero,
    mFourier_single,AddCircle.fourier_apply,hη]

end SinSum.MomentCuts
