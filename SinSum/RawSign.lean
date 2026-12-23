module

public import SinSum.RawPowers
public import SinSum.NumberFieldTree

@[expose] public section

/-! Finite Hermitian Laurent factorizations certify sign-changing cuts without
requiring the proposed factor to carry a squarefreeness proof. -/
open scoped BigOperators
open UnitAddTorus
noncomputable section
namespace SinSum.RawLower
open OrderedRoot Elimination MomentCuts Descent
variable {m d n : ℕ}

theorem represent_laurent {a : Arithmetic m} {x : ℝ} (valid : Valid a x)
    (P : Laurent (complexLevelField x) d) :
    ∃ r : Rows m d,∀ θ,ev (RingHom.id ℂ) θ (poly x r)=ev (complexLevelField x).val.toRingHom θ P := by
  classical
  choose lift hl using fun c : complexLevelField x => valid.represents c c.property
  let p := rowsOf P
  let toRaw (s : Direction d × complexLevelField x) : Direction d × Pair m := (s.1,lift s.2)
  refine ⟨p.map toRaw,fun θ => ?_⟩
  have eq (q : ScalarRows (complexLevelField x) d) :
      ev (RingHom.id ℂ) θ (poly x (q.map toRaw)) =
        ev (complexLevelField x).val.toRingHom θ (ScalarRows.polynomial q) := by
    induction q with
    | nil => simp [poly,interp,ScalarRows.polynomial]
    | cons s q ih =>
      simp only [List.map_cons,poly_cons,ScalarRows.polynomial_cons,map_add,ev_single,ih,toRaw,RingHom.id_apply,hl]
      rfl
  simpa [p,polynomial_rowsOf] using eq p

theorem eval_doubleObjective {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (B : IMat n d) (θ) :
    ev (RingHom.id ℂ) θ (poly x (doubleObjective a.g B))=((torusWave B ((2:ℤ) • θ)-x:ℝ):ℂ) := by
  rw [doubleObjective,eval_objective a.g x valid.root (fun i k => 2*B i k) θ]
  congr 2
  change (∑ i,((AddCircle.toCircle (∑ k,(2*B i k) • θ k):ℂ)).im) = _
  apply Finset.sum_congr rfl; intro i _
  congr 3; apply Finset.sum_congr rfl; intro k _
  simp [mul_comm (2:ℤ),mul_smul]

/-- Every genuine sign-changing radical yields an exact finite raw factorization
and two successfully verified positive power moments. -/
theorem raw_factor_exists {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (B : IMat n d)
    (rad : SignedRadical (realLevelField x).val.toRingHom B (levelElement x)) :
    ∃ r s : Rows m d, ∃ k₁ k₂ : ℕ,
      samePoly a (doubleObjective a.g B) (mul a.g (hermitian r) s)=true ∧
      powerTest a (hermitian r) k₁=true ∧ powerTest a (neg (hermitian r)) k₂=true := by
  let φ := (complexLevelField x).val.toRingHom
  let ψ := (realLevelField x).val.toRingHom
  let η := levelInclusion x
  let j := imaginaryElement x
  let c := levelElement x
  obtain ⟨D,_,fac,_,hp,hn⟩ := rad
  let H := chartPoly η j D
  have evalH := ev_chartPoly φ ψ η (fun _ => rfl) j rfl D
  obtain ⟨A,hA⟩ := laurent_factor φ ψ η (fun _ => rfl) j rfl B c D fac
  obtain ⟨r,hr⟩ := represent_laurent valid (AddMonoidAlgebra.single 0 (1/2:complexLevelField x) * H)
  obtain ⟨s,hs⟩ := represent_laurent valid A
  have er (θ) : realFactor x r θ = Chart.circleLift ψ D θ := by
    change 2*(ev (RingHom.id ℂ) θ (poly x r)).re=_
    rw [hr,map_mul,ev_single,show H=chartPoly η j D from rfl,evalH]
    have half : (complexLevelField x).val.toRingHom (1/2:complexLevelField x) = (1/2:ℂ) := by
      rw [map_div₀,map_one,map_ofNat]
    rw [half,mFourier_zero,ContinuousMap.one_apply,mul_one]
    norm_num [Complex.mul_re,Complex.inv_re,Complex.normSq_apply]
    ring
  have herm (θ) : ev (RingHom.id ℂ) θ (poly x (hermitian r))=(Chart.circleLift ψ D θ:ℂ) :=
    (eval_hermitian x r θ).trans (congrArg (fun q:ℝ => (q:ℂ)) (er θ))
  obtain ⟨k₁,h₁⟩ := positive_complete a x valid _ _ herm hp
  obtain ⟨k₂,h₂⟩ := positive_complete a x valid (neg (hermitian r)) (-Chart.circleLift ψ D)
    (fun θ => by simp [poly_neg,herm]) (by simpa using! hn)
  refine ⟨r,s,k₁,k₂,(samePoly_spec valid _ _).mpr (ev_ext (RingHom.id ℂ) (fun θ => ?_)),h₁,h₂⟩
  rw [eval_doubleObjective valid,poly_mul a.g x valid.root,map_mul,herm,hs,←evalH]
  rw [←map_mul,←hA,ev_doubledLevel φ ψ η (fun _ => rfl) j rfl]
  rfl

theorem raw_factor_hits {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (B : IMat n d)
    (r s : Rows m d) (k₁ k₂ : ℕ)
    (factor : samePoly a (doubleObjective a.g B) (mul a.g (hermitian r) s)=true)
    (h₁ : powerTest a (hermitian r) k₁=true) (h₂ : powerTest a (neg (hermitian r)) k₂=true)
    (z : Direction d) (avoid : ∀ h∈cutsOf a.g a.l a.u (hermitian r) k₁ ++
      cutsOf a.g a.l a.u (neg (hermitian r)) k₂,(∑ i,h i*z i)≠0) :
    ∃ t, torusWave B (integerCircle z t)=x := by
  let f := realFactor x r
  have rep (θ) : ev (RingHom.id ℂ) θ (poly x (hermitian r))=(f θ:ℂ) := eval_hermitian _ _ _
  obtain ⟨u,hu⟩ := positive_sound a x valid _ f rep k₁ h₁ z (fun h hh => avoid h (List.mem_append_left _ hh))
  obtain ⟨v,hv⟩ := positive_sound a x valid _ (-f) (fun θ => by simp [poly_neg,rep]) k₂ h₂ z
    (fun h hh => avoid h (List.mem_append_right _ hh))
  have hv' : f (integerCircle z v)<0 := by simpa using hv
  obtain ⟨t,ht⟩ := intermediate_value_univ v u (f.continuous.comp (integerCircle z).continuous) ⟨hv'.le,hu.le⟩
  have he := congrArg (ev (RingHom.id ℂ) (integerCircle z t)) ((samePoly_spec valid _ _).mp factor)
  rw [eval_doubleObjective valid,poly_mul a.g x valid.root,map_mul,rep,show f (integerCircle z t)=0 from ht] at he
  have trueLevel : torusWave B ((2:ℤ) • integerCircle z t)=x := by
    apply sub_eq_zero.mp
    exact_mod_cast (show ((torusWave B ((2:ℤ) • integerCircle z t)-x:ℝ):ℂ)=0 by simpa using he)
  refine ⟨(2:ℤ) • t,?_⟩
  convert trueLevel using 2; funext i
  change z i • ((2:ℤ) • t) = (2:ℤ) • (z i • t)
  rw [←mul_smul,←mul_smul,mul_comm]

end SinSum.RawLower
