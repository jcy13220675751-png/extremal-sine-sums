module

public import SinSum.FiberClearing
public import SinSum.Torsion

@[expose] public section

/-! A finite grid of representatives for nonempty torsion fibers. -/
noncomputable section
open scoped Matrix BigOperators
namespace SinSum.Fiber

/-- The finite denominator-N grid in the d-dimensional real torus. -/
def gridPoint {d N : ℕ} (r : Fin d → Fin N) : UnitAddTorus (Fin d) :=
  fun j => Torsion.phase N (r j).val

theorem torusMap_gridPoint {m d N : ℕ} (D : IMat m d) (r : Fin d → Fin N) :
    torusMap D (gridPoint r) = fun i => Torsion.phase N ((D *ᵥ (fun j => ((r j).val:ℤ))) i) := by
  funext i
  change (∑ j, D i j • ((r j).val:ℤ) • _) = (∑ j, D i j*((r j).val:ℤ)) • _
  rw [Finset.sum_smul]
  simp only [mul_smul]

/-- If q annihilates the target, every nonempty fiber contains a point of
denominator Bq, where B clears any rational generalized inverse of D. -/
theorem fiber_grid {m d B q : ℕ} (D : IMat m d) {U : IMat d m}
    (hu : D*U*D=(B:ℤ) • D) (hB : 0 < B) (hq : 0 < q) (x : UnitAddTorus (Fin d))
    (ht : (q:ℤ) • torusMap D x = 0) :
    ∃ r : Fin d → Fin (B*q), torusMap D (gridPoint r) = torusMap D x := by
  classical
  letI : NeZero (B*q) := ⟨(Nat.mul_pos hB hq).ne'⟩
  choose t _ ht' using fun j => AddCircle.eq_coe_Ico (x j)
  have hl : modOne t = x := funext ht'
  rw [← hl,torusMap_lift] at ht ⊢
  have hk (i : Fin m) : ∃ k : ℤ, (k:ℝ) = (q:ℝ)*realize D t i := by
    have h : (q:ℤ) • (realize D t i : UnitAddCircle) = 0 := congrFun ht i
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast] at h
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h
  choose k he using hk
  let w : Fin d → ℤ := U *ᵥ k
  have hw (j : Fin d) : (w j:ℝ) = (q:ℝ) * realize U (realize D t) j := by
    change ((∑ i, U j i*k i:ℤ):ℝ) = (q:ℝ)*∑ i,(U j i:ℝ)*realize D t i
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [he]
    ring
  let r (j : Fin d) : Fin (B*q) := ⟨(w j : ZMod (B*q)).val,ZMod.val_lt _⟩
  refine ⟨r,?_⟩
  have lift_grid : gridPoint r = modOne ((B:ℝ)⁻¹ • realize U (realize D t)) := by
    funext j
    have hphase : Torsion.phase (B*q) (r j).val = Torsion.phase (B*q) (w j) := by
      apply (Torsion.phase_eq_iff (Nat.mul_pos hB hq) _ _).mpr
      simp [r]
    change Torsion.phase (B*q) (r j).val = _
    rw [hphase]
    unfold Torsion.phase
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
    change (((w j:ℝ)*(1/(B*q:ℕ):ℝ):ℝ) : UnitAddCircle) = _
    apply congrArg (fun a : ℝ => (a : UnitAddCircle))
    change (w j:ℝ) * (1/((B*q:ℕ):ℝ)) = (B:ℝ)⁻¹*realize U (realize D t) j
    rw [hw,Nat.cast_mul]
    field_simp
  rw [lift_grid,torusMap_lift]
  congr 1
  change _ *ᵥ ((B:ℝ)⁻¹ • _) = _
  rw [Matrix.mulVec_smul]
  change (B:ℝ)⁻¹ • realize D (realize U (realize D t)) = _
  rw [realize_clearing hu,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hB.ne'),one_smul]

/-- A finite search of the Bq grid samples every cleared torsion fiber
with its correct value of the continuous function. -/
theorem scaled_fiber_grid {m d B q : ℕ} (D : IMat m d) {U : IMat d m}
    (hu : D*U*D=(B:ℤ) • D) (hB : 0 < B) (hq : 0 < q) (x : UnitAddTorus (Fin d))
    (ht : (q:ℤ) • torusMap D x = 0) {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (f : C(UnitAddTorus (Fin d),Y))
    (hf : (f '' {z | torusMap D z = torusMap D ((B:ℤ) • x)}).Finite) :
    ∃ r : Fin d → Fin (B*q), torusMap D (gridPoint r) = torusMap D x ∧
      f ((B:ℤ) • gridPoint r) = f ((B:ℤ) • x) := by
  obtain ⟨r,hr⟩ := fiber_grid D hu hB hq x ht
  exact ⟨r,hr,(constant_on_scaled_fiber D hu f x (gridPoint r) hr.symm hf).symm⟩

theorem torusMap_zsmul {m d : ℕ} (D : IMat m d) (a : ℤ) (x : UnitAddTorus (Fin d)) :
    torusMap D (a • x) = a • torusMap D x := by
  funext i
  change (∑ j, D i j • (a • x j)) = a • ∑ j, D i j • x j
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ _ _

/-- A finite set of right-hand sides whose fibers give a specified level
of f after pullback by B. Each candidate is tested at a grid point. -/
def levelTargets {m d : ℕ} (D : IMat m d) (B q : ℕ) {Y : Type*} (f : UnitAddTorus (Fin d) → Y)
    (c : Y) (β : UnitAddTorus (Fin m)) : Finset (UnitAddTorus (Fin m)) := by
  classical
  let G := Fin d → Fin (B*(B*q))
  let pt (r : G) := (B:ℤ) • gridPoint r
  exact (Finset.univ.filter (fun r : G => torusMap D (pt r) = β ∧ f (pt r) = c)).image
    (fun r => torusMap D (gridPoint r))

/-- All right-hand sides in a screened system have explicit integer numerators
over the common denominator B²q. -/
theorem levelTarget_numerator {m d : ℕ} (D : IMat m d) (B q : ℕ) {Y : Type*}
    (f : UnitAddTorus (Fin d) → Y) (c : Y) (β a : UnitAddTorus (Fin m))
    (ha : a ∈ levelTargets D B q f c β) :
    ∃ u : Fin m → ℤ, a = fun i => Torsion.phase (B*(B*q)) (u i) := by
  classical
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨_,torusMap_gridPoint D r⟩

/-- A single torsion fiber supporting finitely many values of f splits
effectively by those values into finite unions of character fibers. -/
theorem levelTargets_iff {m d B q : ℕ} (D : IMat m d) {U : IMat d m}
    (hu : D*U*D=(B:ℤ) • D) (hB : 0 < B) (hq : 0 < q) (β : UnitAddTorus (Fin m))
    (hβ : (q:ℤ) • β = 0) {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (f : C(UnitAddTorus (Fin d),Y)) (hf : (f '' {z | torusMap D z = β}).Finite)
    (c : Y) (x : UnitAddTorus (Fin d)) :
    torusMap D x ∈ levelTargets D B q f c β ↔
      torusMap D ((B:ℤ) • x) = β ∧ f ((B:ℤ) • x) = c := by
  classical
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h
    obtain ⟨hb,hc⟩ := (Finset.mem_filter.mp hr).2
    change torusMap D ((B:ℤ) • gridPoint r) = β at hb
    change f ((B:ℤ) • gridPoint r) = c at hc
    have hx : torusMap D ((B:ℤ) • x) = β := by
      rwa [torusMap_zsmul,he,← torusMap_zsmul] at hb
    refine ⟨hx,(constant_on_scaled_fiber D hu f x (gridPoint r) he.symm ?_).trans hc⟩
    simpa only [hx] using hf
  · rintro ⟨hx,hc⟩
    have ht : ((B*q:ℕ):ℤ) • torusMap D x = 0 := by
      rw [Nat.cast_mul,mul_comm,mul_smul,← torusMap_zsmul,hx,hβ]
    obtain ⟨r,he,hc'⟩ := scaled_fiber_grid D hu hB (Nat.mul_pos hB hq) x ht f (by rwa [hx])
    refine Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hc'.trans hc⟩,he⟩
    change torusMap D ((B:ℤ) • gridPoint r) = β
    rwa [torusMap_zsmul,he,← torusMap_zsmul]

end SinSum.Fiber
