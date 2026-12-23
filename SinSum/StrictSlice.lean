module

public import SinSum.ClearedLevel
public import SinSum.GenericShear
public import SinSum.GenericIndependence
public import SinSum.SingularProjection
public import SinSum.DescentComplete

@[expose] public section
open scoped BigOperators Matrix
open SinSum SinSum.Elimination SinSum.Descent MvPolynomial
private theorem phase_zsmul (m : ℤ) (x : UnitAddCircle) :
    complexPhase (m • x) = complexPhase x^m := by
  have h := AddCircle.toCircle_addChar.map_zsmul_eq_zpow m x
  change AddCircle.toCircle (m • x) = AddCircle.toCircle x^m at h
  change (↑(AddCircle.toCircle (m • x)) : ℂ) = _
  rw [h]
  cases m <;> rfl

private theorem phase_add (x y : UnitAddCircle) : complexPhase (x+y) = complexPhase x*complexPhase y := by
  simp [complexPhase,AddCircle.toCircle_add]

set_option maxHeartbeats 1400000 in
/-- A strict improvement from vanishing of every partial at maximizers.
The polynomial only needs to contain the maximizing phases in its singular locus. -/
theorem SinSum.singular_improvement {n d : ℕ}
    (B : Matrix (Fin n) (Fin (d+1)) ℤ) {c : ℝ} (hc : c ≠ 0)
    (hmax : ∀ θ, torusWave B θ ≤ c)
    (P : MvPolynomial (Fin (d+1)) ℂ) (hp : Squarefree P)
    (hs : ∀ θ, torusWave B θ = c →
      let y := fun i => complexPhase (θ i)
      eval y P = 0 ∧ ∀ i, eval y (pderiv i P) = 0)
    (v : Fin (d+1) → ℤ) (hv : ∀ i, 0 < ∑ j, B i j * v j)
    (href : ∀ t : UnitAddCircle, (∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) →
      torusWave B (fun i => v i • t) ≠ c) :
    improves B c := by
  let p (j : Fin n) := (∑ i, B j i*v i).toNat
  have hpos (j) : 0<p j := by dsimp [p]; have := hv j; omega
  have hp' (j) : (p j:ℤ)=∑ i,B j i*v i := Int.toNat_of_nonneg (hv j).le
  have hw := wave_tilt B v p hp'
  let A := adaptedMatrix p B
  let f := torusWave A
  have hh (q) : f q ≤ c := (hw q).trans_le (hmax _)
  have havoid (t) (ht : ∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) :
      f (Fin.cons t (fun _ => 0)) ≠ c := by
    have eq : tilt v (Fin.cons t (fun _ => 0)) = fun i => v i • t := by
      funext i; simp [tilt]
    change torusWave (adaptedMatrix p B) _ ≠ c
    rw [hw,eq]; exact href t ht
  let Z (x : ℂ) (z : Fin (d+1) → ℂ) : Prop :=
    ∃ θ, f θ=c ∧ complexPhase (θ 0)=x ∧ ∀ i, complexPhase (θ i.succ)=z i
  have inZ (θ) (he : f θ=c) : Z (complexPhase (θ 0)) (fun i => complexPhase (θ i.succ)) :=
    ⟨θ,he,rfl,fun _ => rfl⟩
  choose R hR hproj using singular_projection P hp
  have hind : ∀ {E : Type} [Field E] [Algebra ℂ E]
      {z y : Fin (d+1) → E} {x : E}, (∀ i, z i = y i * x ^ (-(v i))) →
      AlgebraicIndependent ℂ z → ∃ i : Fin (d+1),
        AlgebraicIndependent ℂ (fun j : Fin d => y (i.succAbove j)) :=
    fun h h' => independent_except_one (v:=v) h h'
  obtain ⟨Q,hQ,hcov⟩ := projection_by_shear v hind Z R hR (by
    rintro x z ⟨θ,he,rfl,ez⟩
    have sy := hs (tilt v θ) ((hw θ).symm.trans he)
    refine ⟨fun i => complexPhase (tilt v θ i), ?_, fun i => hproj i _ sy.1 (sy.2 i)⟩
    intro i
    have nz : complexPhase (θ 0) ≠ 0 := Circle.coe_ne_zero _
    change z i = complexPhase (v i • θ 0 + θ i.succ) * _
    rw [←ez i,phase_add,phase_zsmul,zpow_neg]
    rw [mul_comm (_ ^ (v i)) _,mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ nz),mul_one])
  let C := 2*Complex.I*(c:ℂ)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (by exact_mod_cast hc)
  let H := clearedSine p B C
  have hne (z) (hz : ∀ i,z i ≠ 0) : H.map (eval z) ≠ 0 := by
    intro e
    apply central_coefficient_nonzero p hpos B hC z hz
    have e' := congrArg (fun f : Polynomial ℂ => f.coeff (∑ i, p i)) e
    simpa only [H,Polynomial.coeff_map,Polynomial.coeff_zero] using e'
  have fib : ∀ x z, Z x z → (H.map (eval z)).eval x=0 := by
    rintro x z ⟨θ,he,rfl,ez⟩
    have ez' : z = fun i => complexPhase (θ i.succ) := (funext ez).symm
    subst z
    rw [Polynomial.eval_map,show H = clearedSine p B C from rfl,
      clearedSine_eval p (fun i j => B i j) C (complexPhase (θ 0)) (fun i => complexPhase (θ i.succ)) (Circle.coe_ne_zero _) (fun _ => Circle.coe_ne_zero _)]
    rw [sineLevel_torusWave p (fun i j => B i j) c θ,show torusWave (adaptedMatrix p B) θ=c from he]
    simp
  obtain ⟨L,_,hFin⟩ := finite_monomial_slice Z Q hQ hcov (fun z => H.map (eval z)) hne fib
  let m (i : Fin (d+1)) := L^i.val
  have hfinite := phase_slice_finite m Z hFin f c inZ
  obtain ⟨w,_,hw',b,hb,hwave⟩ := strict_improvement_of_finite_slice m (by simp [m]) A
    (fun i => by change (0:ℤ)<p i; exact_mod_cast hpos i) f c hh hfinite havoid
  let a (i : Fin (d+1)) := v i*w 0+w i.succ
  refine ⟨a,?_,b,hb,?_⟩
  · intro j
    have h := hw' j
    rw [Fin.sum_univ_succ] at h
    simpa only [a,A,adaptedMatrix,Fin.cons_zero,Fin.cons_succ,hp',mul_add,Finset.sum_add_distrib,
      Finset.sum_mul,mul_assoc] using h
  · intro t
    have h := hwave t
    change torusWave (adaptedMatrix p B) _ ≤ b at h
    rw [hw] at h
    simpa only [tilt,a,add_zsmul,mul_smul] using! h
