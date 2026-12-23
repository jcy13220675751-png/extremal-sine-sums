import SinSum.UnitChart
import SinSum.CayleyRepresentation

/-! The sign/singular alternative for the sine wave in primitive reference coordinates. -/
open scoped BigOperators
open MvPolynomial
noncomputable section
namespace SinSum.Elimination
open Torsion
attribute [local instance] Real.fact_zero_lt_one

def cutHits {d : ℕ} (f : C(UnitAddTorus (Fin d),ℝ)) (c : ℝ) : Prop :=
  ∃ S : Finset (Fin d → ℤ), (∀ h∈S,h≠0) ∧ ∀ u : Fin d → ℝ,
    (∀ h∈S,(∑ i,(h i:ℝ)*u i)≠0) → ∃ t : ℝ, f (fun i => ((u i*t:ℝ):UnitAddCircle))=c

def improves {n d : ℕ} (B : IMat n d) (c : ℝ) : Prop :=
  ∃ w : Fin d → ℤ, (∀ j,0<∑ i,B j i*w i) ∧
    ∃ b < c, ∀ t : UnitAddCircle, torusWave B (fun i => w i • t) ≤ b

private theorem half_phase (t : UnitAddCircle) : ∃ s : UnitAddCircle, (2:ℤ) • s=t := by
  obtain ⟨y,_,rfl⟩ := AddCircle.eq_coe_Ico t
  refine ⟨((y/2:ℝ):UnitAddCircle),?_⟩
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
  congr 1; norm_num; ring

private theorem half_chart_point (q : UnitAddCircle) (h : complexPhase ((2:ℤ) • q) ≠ -1) :
    (complexPhase q).re ≠ 0 ∧
      (complexPhase q).im/(complexPhase q).re = halfChart (complexPhase ((2:ℤ) • q)) := by
  let z := complexPhase q
  have hn : z.re*z.re+z.im*z.im=1 := by
    rw [← Complex.normSq_apply]; exact Circle.normSq_coe _
  have e : complexPhase ((2:ℤ) • q)=z*z := by simpa only [sq] using complexPhase_pow 2 q
  rw [e] at h ⊢
  have hr : z.re≠0 := by
    intro he
    apply h
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,he] <;> nlinarith
  have hd : 1+(z*z).re≠0 := by
    rw [Complex.mul_re]; nlinarith [sq_pos_of_ne_zero hr]
  refine ⟨hr,?_⟩
  change z.im/z.re = (z*z).im/(1+(z*z).re)
  apply (div_eq_div_iff hr hd).mpr
  rw [Complex.mul_im,Complex.mul_re]
  linear_combination -z.im*hn

private theorem chart_level {n d : ℕ} {K : Type*} [Field K] (φ : K →+* ℝ)
    (B : IMat n d) {c : K} (D : MvPolynomial (Fin d) K)
    (hchart : ∀ t : Chart.Tor d, (∀ i,Chart.cr t i≠0) →
      (D.eval₂ φ (fun i => Chart.sn t i/Chart.cr t i)=0 ↔ torusWave B ((2:ℤ) • t)=φ c))
    (θ : Fin d → UnitAddCircle) (hθ : torusWave B θ=φ c) (hn : ∀ i, complexPhase (θ i)≠ -1) :
    D.eval₂ φ (fun i => halfChart (complexPhase (θ i)))=0 := by
  choose q hq using fun i => half_phase (θ i)
  have eq : (2:ℤ) • q = θ := funext hq
  have hhalf (i) := half_chart_point (q i) (by rw [hq i]; exact hn i)
  have hz := (hchart q (fun i => (hhalf i).1)).mpr (eq ▸ hθ)
  have he : (fun i => Chart.sn q i/Chart.cr q i) = fun i => halfChart (complexPhase (θ i)) :=
    funext (fun i => (hhalf i).2.trans (by rw [hq i]))
  rwa [he] at hz


/-- A sign-changing squarefree chart factor, with its cofactor and the padded
Cayley identity from which its Laurent factorization can be read. -/
def SignedRadical {n d : ℕ} {K : Type*} [Field K] (φ : K →+* ℝ) (B : IMat n d) (c : K) : Prop :=
  ∃ D : Chart.Poly d K, Squarefree D ∧
    (∃ (b : Fin d → ℕ) (P : Chart.Poly d K), D ∣ P ∧
      ∀ t, torusWave B ((2:ℤ) • t) - φ c = Chart.pad φ P b (Chart.sn t) (Chart.cr t)) ∧
    (∀ t, Chart.circleLift φ D t = 0 → torusWave B ((2:ℤ) • t) = φ c) ∧
    (∃ t, 0 < Chart.circleLift φ D t) ∧ (∃ t, Chart.circleLift φ D t < 0)

/-- A true level at a two-torus or higher-dimensional node (adapted coordinates)
either has a finite sign-splitting relation list or admits a strictly smaller
integer circle, if the reference circle avoids every torsion maximizing phase. -/
theorem normalized_radical_cases {n d : ℕ} {K : Type*} [Field K] [CharZero K]
    (φ : K →+* ℝ) (p : Fin n → ℕ) (hp : ∀ i,0<p i) (v : Fin n → Fin (d+1) → ℤ)
    {c : K} (hc : c≠0) (hmax : ∀ θ,torusWave (adaptedMatrix p v) θ ≤ φ c)
    (href : ∀ t : UnitAddCircle, (∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) →
      torusWave (adaptedMatrix p v) (Fin.cons t (fun _ => 0)) ≠ φ c) :
    SignedRadical φ (adaptedMatrix p v) c ∨ improves (adaptedMatrix p v) (φ c) := by
  let B := adaptedMatrix p v
  let f := torusWave B
  obtain ⟨D,hD,hfac,hzero,hchart⟩ := Chart.radical_sine_level_factor φ B hc
  let g := Chart.circleLift φ D
  by_cases hsign : (∃ t,0<g t) ∧ (∃ t,g t<0)
  · exact Or.inl ⟨D,hD,hfac,hzero,hsign⟩
  · right
    have hs : (∀ t,0≤g t) ∨ (∀ t,g t≤0) := by
      by_cases h : ∃ t,0<g t
      · left; intro t; exact not_lt.mp (fun ht => hsign ⟨h,t,ht⟩)
      · right; simpa using h
    obtain ⟨R,hR,hproj⟩ := complex_projection_of_single_sign φ D hD hs
    let Z (x : ℂ) (z : Fin (d+1) → ℂ) : Prop :=
      ∃ θ, f θ=φ c ∧ complexPhase (θ 0)=x ∧ ∀ i, complexPhase (θ i.succ)=z i
    have inZ (θ) (he : f θ=φ c) : Z (complexPhase (θ 0)) (fun i => complexPhase (θ i.succ)) :=
      ⟨θ,he,rfl,fun _ => rfl⟩
    have hC : (2*Complex.I*(φ c:ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (by exact_mod_cast (map_ne_zero_iff φ φ.injective).mpr hc)
    obtain ⟨L,hL,hFin⟩ := finite_chart_sine_slice p hp v hC (neg_ne_zero.mpr Complex.I_ne_zero)
      Z (by
        rintro x z ⟨θ,he,rfl,eq⟩
        have ez : z = fun i => complexPhase (θ i.succ) := (funext eq).symm
        subst z
        refine ⟨Circle.coe_ne_zero _,fun _ => Circle.coe_ne_zero _,?_⟩
        rw [sineLevel_torusWave,show torusWave (adaptedMatrix p v) θ=φ c from he]
        simp) R hR (by
        rintro x z ⟨θ,he,rfl,eq⟩ hx hz
        have ez : z = fun i => complexPhase (θ i.succ) := (funext eq).symm
        subst z
        have hn (j : Fin (d+2)) : complexPhase (θ j) ≠ -1 := by
          refine Fin.cases hx (fun i hi => hz i (by change complexPhase (θ i.succ)+1=0; rw [hi]; ring)) j
        apply hproj (halfChart (complexPhase (θ 0))) _ (fun _ => Circle.norm_coe _) (fun i => hn i.succ)
        have hp := chart_level φ B D hchart θ he hn
        rw [← Fin.cons_self_tail (fun i => halfChart (complexPhase (θ i)))] at hp
        exact hp)
    let m (i : Fin (d+1)) := L^i.val
    have hfinite := phase_slice_finite m Z hFin f (φ c) inZ
    obtain ⟨w,_,hw,b,hb,hcircle⟩ := strict_improvement_of_finite_slice m (by simp [m]) B
      (fun i => by change (0:ℤ)<p i; exact_mod_cast hp i) f (φ c) hmax hfinite href
    exact ⟨w,hw,b,hb,hcircle⟩

/-- A true level at a two-torus or higher-dimensional node (adapted coordinates)
either has a finite sign-splitting relation list or admits a strictly smaller
integer circle, if the reference circle avoids every torsion maximizing phase. -/
theorem normalized_reference_branch {n d : ℕ} {K : Type*} [Field K] [CharZero K]
    (φ : K →+* ℝ) (p : Fin n → ℕ) (hp : ∀ i,0<p i) (v : Fin n → Fin (d+1) → ℤ)
    {c : K} (hc : c≠0) (hmax : ∀ θ,torusWave (adaptedMatrix p v) θ ≤ φ c)
    (href : ∀ t : UnitAddCircle, (∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) →
      torusWave (adaptedMatrix p v) (Fin.cons t (fun _ => 0)) ≠ φ c) :
    cutHits (torusWave (adaptedMatrix p v)) (φ c) ∨ improves (adaptedMatrix p v) (φ c) := by
  let B := adaptedMatrix p v
  let f := torusWave B
  rcases normalized_radical_cases φ p hp v hc hmax href with hsign | himp
  · obtain ⟨D,_,_,hzero,hp,hn⟩ := hsign
    let g := Chart.circleLift φ D
    left
    let f2 : C(UnitAddTorus (Fin (d+2)),ℝ) := f.comp ⟨fun t => (2:ℤ) • t,continuous_id.const_smul _⟩
    obtain ⟨S,hS,hs⟩ := sign_split g f2 (φ c) hp hn hzero
    refine ⟨S,hS,fun u hu => ?_⟩
    obtain ⟨t,ht⟩ := hs u hu
    refine ⟨2*t,?_⟩
    change f _ = _
    change f ((2:ℤ) • (fun i => ((u i*t:ℝ):UnitAddCircle))) = _ at ht
    convert ht using 1
    congr 1
    funext i
    change (((u i*(2*t):ℝ):UnitAddCircle)) = (2:ℤ) • (((u i*t:ℝ):UnitAddCircle))
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
    congr 1; norm_num; ring
  · exact Or.inr himp

end SinSum.Elimination
