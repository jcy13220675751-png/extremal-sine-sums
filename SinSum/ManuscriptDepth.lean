module

public import SinSum.FiniteDescent
public import SinSum.TorusWindows
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Geometric depth in Section 2 of the manuscript. A branch counts *edges*,
each of which restricts the current parameter space to a proper hyperplane.
Only nodes with a strictly positive frequency vector are retained. -/
namespace SinSum.ManuscriptDepth

open scoped Matrix BigOperators
open Descent

/-- A cut path in the integer matrix coordinates used for hyperplane descent.
Its last index is the number of parent-to-child restrictions. -/
inductive CutPath {n d : ℕ} (B : IMat n d) : {e : ℕ} → IMat n e → ℕ → Prop where
  | root : CutPath B B 0
  | step {e k : ℕ} {C : IMat n (e+1)} (path : CutPath B C k) (h : Cut e) :
      CutPath B (C * cutMatrix h.row h.pivot) (k+1)

theorem CutPath.dimension_count {n d e k : ℕ} {B : IMat n d} {C : IMat n e}
    (path : CutPath B C k) : e+k=d := by
  induction path with
  | root => omega
  | step _ _ ih => omega

private theorem cut_coordinate {d : ℕ} (h : Cut d) (u : Fin d → ℝ) (j : Fin d) :
    realize (cutMatrix h.row h.pivot) u (h.pivot.succAbove j) =
      (h.row h.pivot:ℝ) * u j := by
  simp [realize,Matrix.mulVec,dotProduct,cutMatrix,Fin.succAbove_ne,ite_mul]

/-- A call to the matrix child represents exactly the kernel of its nonzero
row in the parent's coordinates. -/
theorem cut_range {d : ℕ} (h : Cut d) :
    Set.range (realize (cutMatrix h.row h.pivot)) =
      {v : Fin (d+1) → ℝ | ∑ i, (h.row i:ℝ)*v i = 0} := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    let z := realize (cutMatrix h.row h.pivot) u
    change ∑ i, (h.row i:ℝ)*z i = 0
    have pivot : z h.pivot = -∑ j, (h.row (h.pivot.succAbove j):ℝ)*u j := by
      simp [z,realize,Matrix.mulVec,dotProduct,cutMatrix,Finset.sum_neg_distrib]
    have rest (j) : z (h.pivot.succAbove j)=(h.row h.pivot:ℝ)*u j := cut_coordinate h u j
    rw [Fin.sum_univ_succAbove _ h.pivot,pivot]
    simp_rw [rest]
    have factor : (∑ j, (h.row (h.pivot.succAbove j):ℝ)*((h.row h.pivot:ℝ)*u j)) =
        (h.row h.pivot:ℝ)*∑ j, (h.row (h.pivot.succAbove j):ℝ)*u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [factor]; ring
  · exact cutMatrix_surj h.row h.pivot h.nz v

/-- Away from the pivot, a cut retains every free coordinate multiplied by
the same nonzero integer. Its columns therefore have full real rank. -/
theorem cut_injective {d : ℕ} (h : Cut d) :
    Function.Injective (realize (cutMatrix h.row h.pivot)) := by
  have hn : (h.row h.pivot:ℝ)≠0 := by exact_mod_cast h.nz
  intro u v huv
  funext j
  apply mul_left_cancel₀ hn
  rw [←cut_coordinate,←cut_coordinate,huv]

theorem CutPath.keeps_injectivity {n d e k : ℕ} {B : IMat n d} {C : IMat n e}
    (path : CutPath B C k) (hinj : Function.Injective (realize B)) :
    Function.Injective (realize C) := by
  induction path with
  | root => exact hinj
  | step _ h ih =>
    intro u v huv
    rw [realize_comp,realize_comp] at huv
    exact cut_injective h (ih huv)

/-- The remaining number of columns is the actual dimension of the
represented real subspace, for every sequence of cuts from the identity. -/
theorem CutPath.root_finrank {n e k : ℕ} {C : IMat n e}
    (path : CutPath (1 : IMat n n) C k) :
    Module.finrank ℝ (Flat.space (⟨e,C⟩ : Flat n)) = e := by
  have hi : Function.Injective (realize (1 : IMat n n)) := by
    intro a b h; simpa only [realize_one] using h
  let F := (C.map ((↑) : ℤ → ℝ)).mulVecLin
  have hinj : Function.Injective F := path.keeps_injectivity hi
  have he := (LinearEquiv.ofInjective F hinj).finrank_eq
  simpa [F,Flat.space] using! he.symm

/-- Even if empty candidates were listed, an admissible endpoint has at least
one parameter. This is the strict-positivity step in the off-by-one bound. -/
theorem dimension_pos {n e : ℕ} (hn : 0<n) (C : IMat n e)
    (hadm : ∃ v, Positive (realize C v)) : 0<e := by
  cases e with
  | zero =>
    obtain ⟨v,hv⟩ := hadm
    have hi := hv ⟨0,hn⟩
    simp [realize,Matrix.mulVec,dotProduct] at hi
  | succ => omega

/-- The root has depth zero. If the final cone is nonempty, a branch from
the identity in dimension n has at most n−1 hyperplane edges. -/
theorem root_depth_le {n e k : ℕ} (hn : 0<n) {C : IMat n e}
    (path : CutPath (1 : IMat n n) C k) (hadm : ∃ v, Positive (realize C v)) :
    e+k=n ∧ k≤n-1 := by
  have he := dimension_pos hn C hadm
  exact ⟨path.dimension_count,by have hd := path.dimension_count; omega⟩

/-- A basis-independent version. Any chain of proper linear restrictions in
real n-space obeys the same bound when its final flat meets the positive orthant. -/
theorem strict_subspace_depth_le {n k : ℕ} (hn : 0<n)
    (V : ℕ → Submodule ℝ (Fin n → ℝ)) (step : ∀ j<k, V (j+1) < V j)
    (hadm : ∃ a ∈ V k, Positive a) : k≤n-1 := by
  have dimCount (j : ℕ) (hj : j≤k) :
      Module.finrank ℝ (V j)+j ≤ Module.finrank ℝ (V 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt (step j (by omega))
      have hi := ih (by omega)
      omega
  obtain ⟨a,ha,hpos⟩ := hadm
  have hne : a≠0 := by
    intro h
    have hi := hpos ⟨0,hn⟩
    simp [h] at hi
  have he : 0<Module.finrank ℝ (V k) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨a,ha⟩,fun e => hne (congrArg Subtype.val e)⟩
  have hb : Module.finrank ℝ (V 0) ≤ n := by
    simpa using Submodule.finrank_le (V 0)
  have hc := dimCount k le_rfl
  omega

/-- In one parameter, the phase of a nonzero real direction traverses the
entire circle. In particular its peak is exactly the node's torus maximum. -/
theorem one_dimensional_return {n : ℕ} (B : IMat n 1) (v : Fin 1 → ℝ)
    (hne : v 0≠0) : peak (realize B v)=TorusGrid.maximum B := by
  have range_eq : Set.range (wave (realize B v)) = Set.range (torusWave B) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      let t := x/(2*Real.pi)
      exact ⟨fun i => ((v i*t:ℝ):UnitAddCircle),by
        rw [torusWave_line,show 2*Real.pi*t=x by dsimp [t]; field_simp]⟩
    · rintro ⟨θ,rfl⟩
      obtain ⟨s,_,hs⟩ := AddCircle.eq_coe_Ico (θ 0)
      let t := s/v 0
      have phase : (fun i => ((v i*t:ℝ):UnitAddCircle))=θ := by
        funext i
        fin_cases i
        have he : v 0*t=s := by dsimp [t]; field_simp
        simpa [he] using hs
      exact ⟨2*Real.pi*t,(torusWave_line B v t).symm.trans (congrArg (torusWave B) phase)⟩
  exact congrArg sSup range_eq

/-- Every admissible direction at a one-dimensional node is an optimizer for
that node, justifying the manuscript's rule returning the whole node. -/
theorem admissible_line_return {n : ℕ} (hn : 0<n) (B : IMat n 1) (v : Fin 1 → ℝ)
    (hp : Positive (realize B v)) : peak (realize B v)=TorusGrid.maximum B := by
  apply one_dimensional_return
  intro hz
  have hi := hp ⟨0,hn⟩
  simp [realize,Matrix.mulVec,dotProduct,hz] at hi

end SinSum.ManuscriptDepth
