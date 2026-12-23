module

public import SinSum.IntegerClearing
public import SinSum.StabilizingData
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

/-! An executable integer-column presentation of the exact kernel of a list of rows. -/
open scoped BigOperators Matrix
namespace SinSum.Fiber

def decodeMatrix (d m k : ℕ) : IMat d m :=
  let a := (Encodable.decode (α := List (List ℤ)) k).getD []
  fun i j => (((a[i.val]?).getD [])[j.val]?).getD 0

private theorem decodeMatrix_surj {d m : ℕ} (U : IMat d m) : ∃ k, decodeMatrix d m k=U := by
  refine ⟨Encodable.encode (List.ofFn (fun i => List.ofFn (U i))),?_⟩
  ext i j
  simp [decodeMatrix]

theorem matrixSearch {d m : ℕ} (D : IMat m d) :
    ∃ k, D*decodeMatrix d m k*D = (clearScalar D:ℤ) • D := by
  obtain ⟨U,hU⟩ := (clearScalar_spec D).2
  obtain ⟨k,rfl⟩ := decodeMatrix_surj U
  exact ⟨k,hU⟩

def clearMatrix {d m : ℕ} (D : IMat m d) : IMat d m :=
  decodeMatrix d m (Nat.find (matrixSearch D))

theorem clearMatrix_spec {d m : ℕ} (D : IMat m d) :
    D * clearMatrix D * D = (clearScalar D:ℤ) • D := Nat.find_spec (matrixSearch D)

def kernelMatrix {d m : ℕ} (D : IMat m d) : IMat d d :=
  (clearScalar D:ℤ) • (1 : IMat d d) - clearMatrix D * D

theorem realize_kernel {d m : ℕ} (D : IMat m d) (v : Fin d → ℝ) :
    realize (kernelMatrix D) v =
      (clearScalar D:ℝ) • v - realize (clearMatrix D) (realize D v) := by
  have hsub (A B : IMat d d) : realize (A-B) v = realize A v-realize B v := by
    funext i; simp [realize,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
  have hsm (s : ℤ) (A : IMat d d) : realize (s • A) v = (s:ℝ) • realize A v := by
    funext i
    change (∑ j, ((s*A i j:ℤ):ℝ)*v j) = (s:ℝ)*(∑ j, (A i j:ℝ)*v j)
    simp only [Int.cast_mul,mul_assoc,Finset.mul_sum]
  rw [kernelMatrix,hsub,hsm,realize_one,realize_comp,Int.cast_natCast]

theorem mem_kernel_space {d m : ℕ} (D : IMat m d) (a : Fin d → ℝ) :
    (∃ v, realize (kernelMatrix D) v=a) ↔ realize D a=0 := by
  have h : (clearScalar D:ℝ) ≠ 0 := by exact_mod_cast (clearScalar_spec D).1.ne'
  constructor
  · rintro ⟨v,rfl⟩
    rw [realize_kernel]
    change _ *ᵥ (_ - _) = _
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
    exact sub_eq_zero.mpr (realize_clearing (clearMatrix_spec D) v).symm
  · intro ha
    refine ⟨(clearScalar D:ℝ)⁻¹ • a,?_⟩
    rw [realize_kernel]
    have hd : realize D ((clearScalar D:ℝ)⁻¹ • a) = 0 := by
      change _ *ᵥ (_ • a) = _
      rw [Matrix.mulVec_smul]; change _ • realize D a = _; rw [ha,smul_zero]
    rw [hd,show realize (clearMatrix D) 0=0 from Matrix.mulVec_zero _,sub_zero,
      smul_smul,mul_inv_cancel₀ h,one_smul]

def rowsMatrix {n : ℕ} (A : List (Fin n → ℤ)) : IMat A.length n := fun i => A.get i

theorem rows_kernel {n : ℕ} (A : List (Fin n → ℤ)) (a : Fin n → ℝ) :
    (∃ v, realize (kernelMatrix (rowsMatrix A)) v = a) ↔ ∀ h ∈ A, Moments.rowAt h a=0 := by
  rw [mem_kernel_space]
  constructor
  · intro he h hh
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
    exact hi ▸ congrFun he i
  · intro he
    exact funext (fun i => he _ (List.get_mem A i))

end SinSum.Fiber
