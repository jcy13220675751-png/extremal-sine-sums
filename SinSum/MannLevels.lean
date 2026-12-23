import SinSum.MannTorus
import SinSum.IntegerClearing

/-! Selecting one level within a rational Laurent torsion cover and testing integer circles. -/
noncomputable section
open scoped BigOperators Matrix
namespace SinSum.Mann
open Fiber

def clearing {m d : ℕ} (D : IMat m d) : ℕ := clearScalar D

theorem clearing_pos {m d : ℕ} (D : IMat m d) : 0 < clearing D := (clearScalar_spec D).1

private theorem phase_annihilated (N : ℕ) (hN : 0 < N) (u : ℤ) :
    (N:ℤ) • Torsion.phase N u = 0 := by
  have he := (Torsion.phase_eq_iff hN ((N:ℤ)*u) 0).mpr (by simp)
  simpa [Torsion.phase,mul_smul] using he

def selectedTargets {n d : ℕ} {Y : Type*} (A : IMat n d) (P : Pattern (Fin n))
    (f : UnitAddTorus (Fin d) → Y) (c : Y) : Finset (UnitAddTorus (Fin (n*n))) :=
  levelTargets (equationRows A P) (clearing (equationRows A P)) (labelOrder (Fin n)) f c (equationTarget P)

def targetDenominator {n d : ℕ} (A : IMat n d) (P : Pattern (Fin n)) :=
  let B := clearing (equationRows A P)
  B*(B*labelOrder (Fin n))

def selectedNumerators {n d : ℕ} {Y : Type*} (A : IMat n d) (P : Pattern (Fin n))
    (f : UnitAddTorus (Fin d) → Y) (c : Y) : Finset (Fin (n*n) → ℤ) := by
  classical
  let D := equationRows A P
  let B := clearing D
  let G := Fin d → Fin (targetDenominator A P)
  let pt (r : G) := (B:ℤ) • gridPoint r
  exact (Finset.univ.filter (fun r : G => torusMap D (pt r) = equationTarget P ∧ f (pt r)=c)).image
    (fun r => D *ᵥ (fun j => ((r j).val:ℤ)))

private theorem targets_eq_image {n d : ℕ} {Y : Type*} (A : IMat n d) (P : Pattern (Fin n))
    (f : UnitAddTorus (Fin d) → Y) (c : Y) :
    selectedTargets A P f c = (selectedNumerators A P f c).image
      (fun u i => Torsion.phase (targetDenominator A P) (u i)) := by
  classical
  unfold selectedTargets levelTargets selectedNumerators
  rw [Finset.image_image]
  simp only [torusMap_gridPoint,Function.comp_def]
  rfl

theorem selectedTarget_iff {n d : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (c : Fin n → ℚ) (A : IMat n d) (P : Pattern (Fin n)) (hP : P ∈ patterns c)
    (f : C(UnitAddTorus (Fin d),Y)) (y : Y)
    (hf : (f '' {x | ∑ i, (c i:ℂ)*terms A x i = 0}).Finite) (z : UnitAddTorus (Fin d)) :
    torusMap (equationRows A P) z ∈ selectedTargets A P f y ↔
      torusMap (equationRows A P) ((clearing (equationRows A P):ℤ) • z) = equationTarget P ∧
      f ((clearing (equationRows A P):ℤ) • z)=y := by
  let D := equationRows A P
  obtain ⟨U,hu⟩ := (clearScalar_spec D).2
  apply levelTargets_iff D hu (clearing_pos D) (primorial_pos _)
  · funext i
    exact phase_annihilated _ (primorial_pos _) _
  · apply hf.subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,zero_of_equation c A P hP x hx,rfl⟩

private theorem root_exists (B : ℕ) (hB : 0 < B) (t : UnitAddCircle) :
    ∃ s : UnitAddCircle, (B:ℤ) • s = t := by
  obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico t
  refine ⟨((x/(B:ℝ):ℝ) : UnitAddCircle),?_⟩
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast]
  congr 1
  field_simp

/-- A coordinate vector restricted to one integer circle. -/
def ray {d : ℕ} (v : Fin d → ℤ) (t : UnitAddCircle) : UnitAddTorus (Fin d) := fun j => v j • t

private theorem ray_smul {d : ℕ} (v : Fin d → ℤ) (a : ℤ) (t : UnitAddCircle) :
    a • ray v t = ray v (a • t) := funext fun j => smul_comm a (v j) t

private theorem map_ray {s d : ℕ} (D : IMat s d) (v : Fin d → ℤ) (t : UnitAddCircle) :
    torusMap D (ray v t) = ray (D *ᵥ v) t := by
  funext j
  change (∑ k,D j k • v k • t) = (∑ k,D j k*v k) • t
  simp only [Finset.sum_smul,mul_smul]

private theorem rational_hit {s : ℕ} (v : Fin s → ℤ) (a : UnitAddTorus (Fin s))
    {Q : ℕ} (hQ : 0 < Q) (ha : (Q:ℤ) • a=0) {t : UnitAddCircle} (h : ray v t=a) :
    ∃ t' : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t'=0) ∧ ray v t'=a := by
  by_cases h0 : ∀ j, v j=0
  · exact ⟨0,⟨1,by decide,smul_zero _⟩,by rw [← h]; funext j; simp [ray,h0]⟩
  · obtain ⟨j,hj⟩ := not_forall.mp h0
    let k : ℤ := (Q:ℤ)*v j
    have hne : k ≠ 0 := mul_ne_zero (by exact_mod_cast hQ.ne') hj
    have hk : k • t=0 := by
      rw [← h] at ha
      simpa only [k,mul_smul] using congrFun ha j
    refine ⟨t,⟨k.natAbs,Int.natAbs_pos.mpr hne,?_⟩,h⟩
    rw [Int.natCast_natAbs]
    rcases le_total 0 k with hpos | hneg
    · rwa [abs_of_nonneg hpos]
    · rw [abs_of_nonpos hneg,neg_smul,hk,neg_zero]

/-- A torsion point on the integer circle lies on the selected zero level
if and only if that circle meets one of the finitely many screened row systems. -/
theorem circle_torsion_level_iff {n d : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (c : Fin n → ℚ) (A : IMat n d) (f : C(UnitAddTorus (Fin d),Y)) (y : Y)
    (hf : (f '' {x | ∑ i, (c i:ℂ)*terms A x i=0}).Finite) (v : Fin d → ℤ) :
    (∃ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t=0) ∧
      (∑ i, (c i:ℂ)*terms A (ray v t) i=0) ∧ f (ray v t)=y) ↔
      ∃ P ∈ patterns c, ∃ a ∈ selectedTargets A P f y, ∃ s : UnitAddCircle,
        ray (equationRows A P *ᵥ v) s = a := by
  constructor
  · rintro ⟨t,⟨q,hq,hqt⟩,hz,hy⟩
    have htx : (q:ℤ) • ray v t = 0 := by rw [ray_smul,hqt]; funext j; simp [ray]
    obtain ⟨P,hP,he⟩ := (torus_zero_iff c A (ray v t) ⟨q,hq,htx⟩).mp hz
    let D := equationRows A P
    obtain ⟨s,hs⟩ := root_exists (clearing D) (clearing_pos D) t
    refine ⟨P,hP,torusMap D (ray v s),?_,s,(map_ray D v s).symm⟩
    apply (selectedTarget_iff c A P hP f y hf _).mpr
    change torusMap D ((clearing D:ℤ) • ray v s) = equationTarget P ∧ f ((clearing D:ℤ) • ray v s)=y
    rw [ray_smul,hs]
    exact ⟨he,hy⟩
  · rintro ⟨P,hP,a,ha,s,hs⟩
    let D := equationRows A P
    let B := clearing D
    let Q := B*(B*(labelOrder (Fin n)))
    have hQ : 0 < Q := Nat.mul_pos (clearing_pos D) (Nat.mul_pos (clearing_pos D) (primorial_pos _))
    obtain ⟨u,hu⟩ := levelTarget_numerator D B (labelOrder (Fin n)) f y (equationTarget P) a ha
    have hab : (Q:ℤ) • a=0 := by
      rw [hu]
      funext j
      exact phase_annihilated _ hQ _
    obtain ⟨s',⟨q,hq,hqs⟩,hs'⟩ := rational_hit (D *ᵥ v) a hQ hab hs
    have he : torusMap D (ray v s') ∈ selectedTargets A P f y := by rwa [map_ray,hs']
    obtain ⟨h1,h2⟩ := (selectedTarget_iff c A P hP f y hf (ray v s')).mp he
    rw [ray_smul] at h1 h2
    refine ⟨(B:ℤ) • s',⟨q,hq,?_⟩,zero_of_equation c A P hP _ h1,h2⟩
    rw [smul_comm,hqs,smul_zero]

/-- Integer numerator form of the finite level cover, using the same
incidence predicate as the local prime-power decision procedure. -/
theorem circle_torsion_level_iff_hits {n d : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (c : Fin n → ℚ) (A : IMat n d) (f : C(UnitAddTorus (Fin d),Y)) (y : Y)
    (hf : (f '' {x | ∑ i, (c i:ℂ)*terms A x i=0}).Finite) (v : Fin d → ℤ) :
    (∃ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t=0) ∧
      (∑ i, (c i:ℂ)*terms A (ray v t) i=0) ∧ f (ray v t)=y) ↔
      ∃ P ∈ patterns c, ∃ u ∈ selectedNumerators A P f y,
        Torsion.Hits (equationRows A P *ᵥ v) (targetDenominator A P) u := by
  classical
  rw [circle_torsion_level_iff c A f y hf v]
  constructor
  · rintro ⟨P,hP,a,ha,s,he⟩
    rw [targets_eq_image] at ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨P,hP,u,hu,s,congrFun he⟩
  · rintro ⟨P,hP,u,hu,s,he⟩
    refine ⟨P,hP,_,?_,s,funext he⟩
    rw [targets_eq_image]
    exact Finset.mem_image_of_mem _ hu

end SinSum.Mann
