module

public import SinSum.PowerSigns

@[expose] public section

/-! Finite algebraic certificates and their explicit hyperplane lists at a reference node. -/
open scoped BigOperators
open UnitAddTorus
noncomputable section
namespace SinSum.MomentCuts
open Elimination
variable {K F : Type*} [Field K] [Field F] {n d : ℕ}

structure SignCertificate (φ : F →+* ℂ) (η : K →+* F) (j : F) (B : IMat n d) (c : K) where
  factor : Chart.Poly d K
  squarefree : Squarefree factor
  cofactor : Laurent F d
  identity : doubledLevel η j B c = chartPoly η j factor * cofactor
  pos : PowerCheck φ (chartPoly η j factor)
  neg : PowerCheck φ (-chartPoly η j factor)

def SignCertificate.rows {φ : F →+* ℂ} {η : K →+* F} {j : F} {B : IMat n d} {c : K}
    (C : SignCertificate φ η j B c) := C.pos.rows ++ C.neg.rows

theorem SignCertificate.proper {φ : F →+* ℂ} {η : K →+* F} {j : F} {B : IMat n d} {c : K}
    (C : SignCertificate φ η j B c) {h} (hh : h∈C.rows) : h≠0 :=
  (List.mem_append.mp hh).elim C.pos.proper C.neg.proper

theorem certificate_of_radical (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F)
    (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I) (B : IMat n d) (c : K)
    (w : SignedRadical ψ B c) : Nonempty (SignCertificate φ η j B c) := by
  obtain ⟨D,hs,hfac,_,hp,hn⟩ := w
  obtain ⟨A,hA⟩ := laurent_factor φ ψ η hη j hj B c D hfac
  let g := Chart.circleLift ψ D
  have he := ev_chartPoly φ ψ η hη j hj D
  obtain ⟨p⟩ := PowerCheck.exists_of_positive φ _ g he hp
  have hne (x) : ev φ x (-chartPoly η j D) = ((-g) x:ℂ) := by simp [g,he]
  obtain ⟨q⟩ := PowerCheck.exists_of_positive φ _ (-g) hne (by simpa [g] using hn)
  exact ⟨⟨D,hs,A,hA,p,q⟩⟩

theorem SignCertificate.hits (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F)
    (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I) {B : IMat n d} {c : K}
    (C : SignCertificate φ η j B c) (z : Fin d → ℤ)
    (avoid : ∀ h∈C.rows,(∑ i,h i*z i)≠0) :
    ∃ t,torusWave B (integerCircle z t)=ψ c := by
  let g := Chart.circleLift ψ C.factor
  have he := ev_chartPoly φ ψ η hη j hj C.factor
  obtain ⟨a,ha⟩ : ∃ t, g (integerCircle z t)<0 := by
    by_contra! hno
    obtain ⟨h,hh,hd⟩ := C.neg.forces (-g) (fun t => by simp [g,he]) z (fun t => by simpa using hno t)
    exact avoid h (List.mem_append_right _ hh) hd
  obtain ⟨b,hb⟩ : ∃ t, 0<g (integerCircle z t) := by
    by_contra! hno
    obtain ⟨h,hh,hd⟩ := C.pos.forces g he z hno
    exact avoid h (List.mem_append_left _ hh) hd
  obtain ⟨t,ht⟩ := intermediate_value_univ a b (g.continuous.comp (integerCircle z).continuous) ⟨ha.le,hb.le⟩
  let x := integerCircle z t
  have hzero : ev φ x (chartPoly η j C.factor)=0 := by rw [he]; exact_mod_cast ht
  have eq := congrArg (ev φ x) C.identity
  rw [map_mul,hzero,zero_mul,ev_doubledLevel φ ψ η hη j hj] at eq
  have hh : torusWave B ((2:ℤ) • x)=ψ c := sub_eq_zero.mp (by exact_mod_cast eq)
  refine ⟨(2:ℤ) • t,?_⟩
  convert hh using 2; funext i
  change (z i • ((2:ℤ) • t))=(2:ℤ) • (z i • t)
  rw [←mul_smul,←mul_smul,mul_comm]

def projectRows (S : List (Fin (d+1) → ℤ)) : List (Fin d → ℤ) :=
  (S.map (fun h i => h i.succ)).filter (· != 0)

theorem projectRows_proper {S : List (Fin (d+1) → ℤ)} {h} (hh : h∈projectRows S) : h≠0 := by
  simpa using (List.mem_filter.mp hh).2

theorem integer_lift (v z : Fin d → ℤ) (S : List (Fin (d+1) → ℤ)) (hp : ∀ h∈S,h≠0)
    (hz : ∀ h∈projectRows S,(∑ i,h i*z i)≠0) :
    ∃ s : ℤ, ∀ h∈S, (∑ i,h i*(Fin.cons (α := fun _ => ℤ) s (fun i => z i-s*v i)) i) ≠ 0 := by
  classical
  let tail (h : Fin (d+1) → ℤ) (i : Fin d) := h i.succ
  let a (h : Fin (d+1) → ℤ) := h 0 - ∑ i,tail h i*v i
  let b (h : Fin (d+1) → ℤ) := ∑ i,tail h i*z i
  let bad := S.toFinset.image (fun h => -(b h)/(a h))
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset bad
  refine ⟨s,fun h hm hh => ?_⟩
  have term (i) : h i.succ * (z i-s*v i) = tail h i*z i - s*(tail h i*v i) := by dsimp [tail]; ring
  rw [Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero,Fin.cons_succ,term,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
  have eqn : s*(a h) = -(b h) := by dsimp [a,b]; linear_combination hh
  by_cases ha : a h=0
  · have htail : tail h ≠ 0 := by
      intro hzero
      have h0 : h 0=0 := by simpa [a,hzero] using ha
      exact hp h hm (funext (Fin.cases h0 (congrFun hzero)))
    have hmem : tail h∈projectRows S := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨h,hm,rfl⟩,by simpa using htail⟩
    apply hz _ hmem
    simpa [ha,b] using eqn.symm
  · apply hs
    apply Finset.mem_image.mpr
    refine ⟨h,List.mem_toFinset.mpr hm,?_⟩
    rw [←eqn,Int.mul_ediv_cancel _ ha]

def augmented (B : IMat n d) (v : Fin d → ℤ) :=
  adaptedMatrix (fun k => (∑ i,B k i*v i).toNat) B

/-- At a true maximal-level lower-bound node, the sign branch has a finite
algebraic divisor identity and two positive constant-term certificates; the
remaining alternative constructs an admissible circle strictly below the level. -/
theorem reference_power_cases [CharZero K] (hd : 0<d) (φ : F →+* ℂ) (ψ : K →+* ℝ)
    (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I)
    (B : IMat n d) (v : Fin d → ℤ) (hv : ∀ k,0<∑ i,B k i*v i) {c : K} (hc : c≠0)
    (hmax : ∀ θ,torusWave B θ≤ψ c)
    (href : ∀ t : UnitAddCircle,(∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) → torusWave B (fun i => v i • t)≠ψ c) :
    Nonempty (SignCertificate φ η j (augmented B v) c) ∨ improves B (ψ c) :=
  (reference_radical_cases hd ψ B v hv hc hmax href).imp
    (certificate_of_radical φ ψ η hη j hj _ c) id

theorem SignCertificate.projected_hits (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F)
    (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I) (B : IMat n d) (v : Fin d → ℤ)
    (hv : ∀ k,0<∑ i,B k i*v i) {c : K} (C : SignCertificate φ η j (augmented B v) c)
    (z : Fin d → ℤ) (avoid : ∀ h∈projectRows C.rows,(∑ i,h i*z i)≠0) :
    ∃ t,torusWave B (integerCircle z t)=ψ c := by
  obtain ⟨s,hs⟩ := integer_lift v z C.rows (fun _ hh => C.proper hh) avoid
  let l := Fin.cons (α := fun _ => ℤ) s (fun i => z i-s*v i)
  obtain ⟨t,ht⟩ := C.hits φ ψ η hη j hj l hs
  rw [augmented,wave_tilt B v _ (fun k => Int.toNat_of_nonneg (hv k).le)] at ht
  refine ⟨t,?_⟩
  convert ht using 2
  funext i
  change z i • t = v i • (s • t) + (z i-s*v i) • t
  rw [←mul_smul,←add_zsmul]
  congr 1; ring

def waveLevel (η : K →+* F) (j : F) (B : IMat n d) (c : K) : Laurent F d :=
  wavePoly j B - AddMonoidAlgebra.single 0 (η c)

theorem ev_waveLevel (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ))
    (j : F) (hj : φ j=Complex.I) (B : IMat n d) (c : K) (x : UnitAddTorus (Fin d)) :
    ev φ x (waveLevel η j B c) = ((torusWave B x - ψ c : ℝ):ℂ) := by
  simp [waveLevel,ev_wavePoly φ j hj,ev_single,mFourier_zero,hη]

theorem open_power_exists (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ))
    (j : F) (hj : φ j=Complex.I) (B : IMat n d) (c : K) (hi : ∃x,ψ c < torusWave B x) :
    Nonempty (PowerCheck φ (waveLevel η j B c)) := by
  let f := torusWave B - ContinuousMap.const _ (ψ c)
  apply PowerCheck.exists_of_positive φ _ f (ev_waveLevel φ ψ η hη j hj B c)
  obtain ⟨x,hx⟩ := hi
  exact ⟨x,sub_pos.mpr hx⟩

theorem open_power_hits (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ))
    (j : F) (hj : φ j=Complex.I) (B : IMat n d) (c : K) (w : PowerCheck φ (waveLevel η j B c))
    (z : Fin d → ℤ) (avoid : ∀ h∈w.rows,(∑ i,h i*z i)≠0) :
    ∃ t, ψ c<torusWave B (integerCircle z t) := by
  by_contra! no
  obtain ⟨h,hh,hd⟩ := w.forces (torusWave B - ContinuousMap.const _ (ψ c))
    (ev_waveLevel φ ψ η hη j hj B c) z (fun t => sub_nonpos.mpr (no t))
  exact avoid h hh hd

end SinSum.MomentCuts
