module

public import Mathlib.Topology.Algebra.Group.ZPow

public import SinSum.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section
open scoped BigOperators Matrix
open Set

namespace SinSum

abbrev IMat (n d : ℕ) := Matrix (Fin n) (Fin d) ℤ
def realize {n d : ℕ} (B : IMat n d) (v : Fin d → ℝ) : Fin n → ℝ :=
  (B.map ((↑) : ℤ → ℝ)) *ᵥ v

theorem realize_comp {n d e : ℕ} (B : IMat n d) (K : IMat d e) (v : Fin e → ℝ) :
    realize (B*K) v = realize B (realize K v) := by
  unfold realize
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem realize_one {n : ℕ} (v : Fin n → ℝ) : realize (1 : IMat n n) v = v := by
  unfold realize
  have he : (1 : IMat n n).map ((↑) : ℤ → ℝ) = 1 := by
    ext i j; by_cases h : i=j <;> simp [Matrix.map_apply, Matrix.one_apply, h]
  rw [he,Matrix.one_mulVec]

/-- Integer columns present a rational real linear subspace. -/
abbrev Flat (n : ℕ) := Σ d : ℕ, IMat n d
def Flat.space {n : ℕ} (W : Flat n) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (W.2.map ((↑) : ℤ → ℝ)).mulVecLin
theorem Flat.mem_space {n : ℕ} (W : Flat n) (a : Fin n → ℝ) :
    a ∈ W.space ↔ ∃ u, realize W.2 u = a := Iff.rfl

/-- An integer-column parametrization of the kernel of one nonzero integer row. -/
def cutMatrix {d : ℕ} (h : Fin (d+1) → ℤ) (j : Fin (d+1)) : IMat (d+1) d :=
  fun i k => if i=j then -(h (j.succAbove k)) else if i=j.succAbove k then h j else 0

theorem cutMatrix_surj {d : ℕ} (h : Fin (d+1) → ℤ) (j : Fin (d+1)) (hj : h j ≠ 0)
    (v : Fin (d+1) → ℝ) (hv : ∑ i, (h i : ℝ) * v i = 0) :
    ∃ u, realize (cutMatrix h j) u = v := by
  have hR : (h j : ℝ) ≠ 0 := by exact_mod_cast hj
  refine ⟨fun k => v (j.succAbove k) / (h j:ℝ), ?_⟩
  funext i
  refine j.succAboveCases ?_ (fun k => ?_) i
  ·
    simp only [realize,Matrix.mulVec, dotProduct, Matrix.map_apply, cutMatrix, if_true,
      Int.cast_neg, neg_mul, mul_div_assoc', ← Finset.sum_div]
    rw [Fin.sum_univ_succAbove (fun i => (h i:ℝ)*v i) j] at hv
    field_simp
    rw [Finset.sum_neg_distrib]
    linarith
  ·
    simp [realize, Matrix.mulVec, dotProduct, Matrix.map_apply, cutMatrix, Fin.succAbove_ne,
      ite_mul]
    field_simp

def phaseForRow {d : ℕ} (h : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : UnitAddCircle :=
  ∑ j, h j • x j

def torusWave {n d : ℕ} (B : IMat n d) : C(UnitAddTorus (Fin d), ℝ) where
  toFun x := ∑ i, ((AddCircle.toCircle (phaseForRow (B i) x) : Circle) : ℂ).im
  continuous_toFun := by
    apply continuous_finsetSum
    intro i _
    refine Complex.continuous_im.comp (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp ?_))
    exact continuous_finsetSum _ (fun j _ => (continuous_zsmul (B i j)).comp (continuous_apply j))

theorem torusWave_line {n d : ℕ} (B : IMat n d) (v : Fin d → ℝ) (t : ℝ) :
    torusWave B (fun i => ((v i*t : ℝ) : UnitAddCircle)) =
      wave (realize B v) (2*Real.pi*t) := by
  unfold torusWave wave
  simp only [ContinuousMap.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  have hs : phaseForRow (B i) (fun k => ((v k*t : ℝ) : UnitAddCircle)) =
      (((∑ k, (B i k : ℝ)*v k*t : ℝ)) : UnitAddCircle) := by
    let g := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
    change ∑ j, B i j • g (v j*t) = g (∑ j, (B i j : ℝ)*v j*t)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_zsmul, zsmul_eq_mul, mul_assoc]
  rw [hs, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  congr 1
  simp only [realize, Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_mul, div_one]
  ring

end SinSum
