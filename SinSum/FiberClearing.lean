module

public import SinSum.MatrixModel
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Separation.Connected

@[expose] public section

/-! Clearing rational inverses for the connected components of integer torus fibers. -/
noncomputable section
open scoped Matrix BigOperators
namespace SinSum.Fiber

theorem generalized_inverse {m d : ℕ} (R : Matrix (Fin m) (Fin d) ℚ) :
    ∃ V : Matrix (Fin d) (Fin m) ℚ, R * V * R = R := by
  let f := Matrix.toLin' R
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.range f).ker_subtype
  let u := g.comp l
  have eqL : (f.comp u).comp f = f := by
    apply LinearMap.ext
    intro x
    have hlx := LinearMap.congr_fun hl (f.rangeRestrict x)
    have hgx := congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))
    change l (f x) = f.rangeRestrict x at hlx
    change f (g (f.rangeRestrict x)) = f x at hgx
    change f (g (l (f x))) = f x
    rw [hlx,hgx]
  refine ⟨LinearMap.toMatrix' u,?_⟩
  have he := congrArg LinearMap.toMatrix' eqL
  simpa only [LinearMap.toMatrix'_comp, f, LinearMap.toMatrix'_toLin'] using he

/-- All integer matrices, including rectangular and singular ones, admit
a generalized inverse after multiplication by a positive integer. -/
theorem exists_clearing {m d : ℕ} (D : IMat m d) :
    ∃ B : ℕ, 0 < B ∧ ∃ U : IMat d m, D*U*D = (B:ℤ) • D := by
  let R := D.map ((↑) : ℤ → ℚ)
  obtain ⟨V,hV⟩ := generalized_inverse R
  let B := V.den
  let U := V.num
  have hn : 0 < B := Nat.pos_of_ne_zero V.den_ne_zero
  have hB : (B:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hU : U.map ((↑) : ℤ → ℚ) = (B:ℚ) • V := by
    ext i j
    simpa [U,B,Matrix.smul_apply,mul_comm] using (div_eq_iff hB).mp (V.num_div_den i j)
  have he : (D*U*D).map ((↑) : ℤ → ℚ) = (B:ℚ) • R := by
    have emap {n k r : ℕ} (A : IMat n k) (C : IMat k r) :
        (A*C).map ((↑) : ℤ → ℚ) = A.map ((↑) : ℤ → ℚ) * C.map ((↑) : ℤ → ℚ) :=
      Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [emap,emap]
    change R * U.map ((↑) : ℤ → ℚ) * R = _
    rw [hU,Matrix.mul_smul,Matrix.smul_mul,hV]
  refine ⟨B,hn,U,?_⟩
  ext i j
  have hh := congrArg (fun (M : Matrix (Fin m) (Fin d) ℚ) => M i j) he
  change ((D*U*D) i j : ℚ) = (B:ℚ)*(D i j:ℚ) at hh
  exact_mod_cast hh

/-- Coordinatewise projection from real lifts to the torus. -/
def modOne {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun j => (x j : UnitAddCircle)

@[simp] theorem modOne_zero {d : ℕ} : modOne (0 : Fin d → ℝ) = 0 := rfl

/-- The homomorphism on tori defined by the rows of an integer matrix. -/
def torusMap {m d : ℕ} (D : IMat m d) (x : UnitAddTorus (Fin d)) : UnitAddTorus (Fin m) :=
  fun i => ∑ j, D i j • x j

theorem torusMap_lift {m d : ℕ} (D : IMat m d) (x : Fin d → ℝ) :
    torusMap D (modOne x) = modOne (realize D x) := by
  funext i
  let g := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change ∑ j, D i j • g (x j) = g (∑ j, (D i j : ℝ)*x j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_zsmul,zsmul_eq_mul]

private theorem torusMap_add {m d : ℕ} (D : IMat m d) (x y : UnitAddTorus (Fin d)) :
    torusMap D (x+y) = torusMap D x + torusMap D y := by
  funext i
  simp [torusMap,smul_add,Finset.sum_add_distrib]

private theorem torusMap_sub {m d : ℕ} (D : IMat m d) (x y : UnitAddTorus (Fin d)) :
    torusMap D (x-y) = torusMap D x - torusMap D y := by
  funext i
  simp [torusMap,smul_sub,Finset.sum_sub_distrib]

theorem realize_clearing {m d : ℕ} {D : IMat m d} {U : IMat d m} {B : ℕ}
    (hu : D*U*D=(B:ℤ) • D) (x : Fin d → ℝ) :
    realize D (realize U (realize D x)) = (B:ℝ) • realize D x := by
  have hB : ((B:ℤ) • D).map ((↑) : ℤ → ℝ) = (B:ℝ) • D.map ((↑) : ℤ → ℝ) := by
    ext i j
    simp [Matrix.map_apply,Matrix.smul_apply]
  rw [← realize_comp,← realize_comp,hu]
  unfold realize
  rw [hB,Matrix.smul_mulVec]

private theorem scaled_lift {m d : ℕ} {D : IMat m d} {U : IMat d m} {B : ℕ}
    (hu : D*U*D=(B:ℤ) • D) {x : Fin d → ℝ} (hx : modOne (realize D x)=0) :
    ∃ v : Fin d → ℝ, realize D v = 0 ∧ modOne v = (B:ℤ) • modOne x := by
  have hk (i : Fin m) : ∃ k : ℤ, (k:ℝ) = realize D x i := by
    have h := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (show (realize D x i : UnitAddCircle)=0 from congrFun hx i)
    simpa [zsmul_eq_mul] using h
  choose k he using hk
  let v := (B:ℝ) • x - realize U (realize D x)
  have hv : realize D v = 0 := by
    change _ *ᵥ ((B:ℝ) • x - _) = 0
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
    change (B:ℝ) • realize D x - realize D (realize U (realize D x)) = 0
    rw [realize_clearing hu,sub_self]
  have hk' (j : Fin d) : realize U (realize D x) j = ((U *ᵥ k) j : ℝ) := by
    change (∑ i, (U j i:ℝ)*realize D x i) = ((∑ i, U j i*k i : ℤ):ℝ)
    simp [← he]
  refine ⟨v,hv,?_⟩
  funext j
  change (((B:ℝ)*x j - realize U (realize D x) j : ℝ):UnitAddCircle) = (B:ℤ) • (x j : UnitAddCircle)
  rw [hk',AddCircle.coe_sub,← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast]
  have hund : ((((U *ᵥ k) j : ℤ):ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨(U *ᵥ k) j,by simp [zsmul_eq_mul]⟩
  rw [hund, sub_zero]

/-- If a continuous function takes finitely many values on one integer
torus fiber, its pullback under the clearing multiple is constant on each
of the unsplit fibers lying above it. -/
theorem constant_on_scaled_fiber {m d : ℕ} (D : IMat m d) {B : ℕ} {U : IMat d m}
    (hu : D*U*D=(B:ℤ) • D) {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (f : C(UnitAddTorus (Fin d),Y)) (x y : UnitAddTorus (Fin d))
    (hxy : torusMap D x = torusMap D y)
    (hf : (f '' {z | torusMap D z = torusMap D ((B:ℤ) • x)}).Finite) :
    f ((B:ℤ) • x) = f ((B:ℤ) • y) := by
  classical
  choose t _ ht using fun j => AddCircle.eq_coe_Ico ((y-x) j)
  have he : modOne t = y-x := funext ht
  have hker : modOne (realize D t)=0 := by
    rw [← torusMap_lift,he,torusMap_sub,hxy,sub_self]
  obtain ⟨v,hv,hmod⟩ := scaled_lift hu hker
  let path (s : ℝ) : UnitAddTorus (Fin d) := (B:ℤ) • x + modOne (s • v)
  have hp (s : ℝ) : torusMap D (path s) = torusMap D ((B:ℤ) • x) := by
    dsimp only [path]
    rw [torusMap_add,torusMap_lift]
    have he' : realize D (s • v) = s • realize D v := Matrix.mulVec_smul _ _ _
    rw [he',hv,smul_zero]
    simp
  have hc : Continuous (fun s => f (path s)) := by
    apply f.continuous.comp
    apply continuous_pi
    intro j
    change Continuous (fun s : ℝ => (B:ℤ) • x j + ((s*v j : ℝ) : UnitAddCircle))
    fun_prop
  have hfin : (Set.range (fun s => f (path s))).Finite := hf.subset (by
    rintro _ ⟨s,rfl⟩
    exact ⟨path s,hp s,rfl⟩)
  have sub : (Set.range (fun s => f (path s))).Subsingleton := by
    by_contra! hn
    exact ((isPreconnected_range hc).infinite_of_nontrivial hn) hfin
  have eqends := sub (Set.mem_range_self (0:ℝ)) (Set.mem_range_self (1:ℝ))
  have left : path 0 = (B:ℤ) • x := by simp [path]
  have right : path 1 = (B:ℤ) • y := by dsimp only [path]; rw [one_smul,hmod,he,smul_sub]; abel
  simpa only [left,right] using eqends

end SinSum.Fiber
