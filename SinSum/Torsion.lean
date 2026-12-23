import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! Integer directions meeting torsion points of a torus, and representatives in open cones. -/
noncomputable section
open scoped BigOperators

namespace SinSum.Torsion

/-- A Bézout functional expresses primitivity of an integer direction. -/
def Primitive {n : ℕ} (e : Fin n → ℤ) : Prop := ∃ w : Fin n → ℤ, ∑ i, w i * e i = 1

/-- The phase m/q in the unit period circle. -/
def phase (q : ℕ) (m : ℤ) : UnitAddCircle := m • (((1/(q:ℝ)) : ℝ) : UnitAddCircle)

theorem phase_eq_iff {q : ℕ} (hq : 0 < q) (u v : ℤ) :
    phase q u = phase q v ↔ (u : ZMod q) = (v : ZMod q) := by
  have haz (z : ℤ) : phase q z = 0 ↔ (q:ℤ) ∣ z := by
    rw [phase,← AddCircle.coe_zsmul,zsmul_eq_mul,AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul,mul_one,mul_one_div]
    have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,by exact_mod_cast (show (z:ℝ)=(q:ℝ)*(w:ℝ) by
        have he := (eq_div_iff hqr).mp hw
        linarith)⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w,by push_cast; field_simp⟩
  rw [← sub_eq_zero,show phase q u - phase q v = phase q (u-v) by simp [phase,sub_eq_add_neg,add_zsmul],
    haz,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]

/-- A ray hits the torsion point u/q when a single phase agrees in all coordinates. -/
def Hits {n : ℕ} (e : Fin n → ℤ) (q : ℕ) (u : Fin n → ℤ) : Prop :=
  ∃ t : UnitAddCircle, ∀ i, e i • t = phase q (u i)

/-- A Bézout functional computes the only possible parameter modulo q. -/
theorem hits_iff_test {n q : ℕ} (hq : 0 < q) (e u w : Fin n → ℤ) (hw : ∑ i, w i*e i=1) :
    Hits e q u ↔ ∀ i, ((e i : ℤ) : ZMod q) * ∑ j, ((w j:ℤ):ZMod q)*((u j:ℤ):ZMod q) = u i := by
  let k : ℤ := ∑ j, w j*u j
  have hk : (k:ZMod q) = ∑ j, ((w j:ℤ):ZMod q)*((u j:ℤ):ZMod q) := by simp [k]
  constructor
  · rintro ⟨t,ht⟩
    have hp : t = phase q k := by
      calc
        t = (∑ i, w i*e i) • t := by rw [hw,one_zsmul]
        _ = ∑ i, w i • (e i • t) := by simp [Finset.sum_smul,mul_smul]
        _ = ∑ i, w i • phase q (u i) := by simp only [ht]
        _ = phase q k := by simp [k,phase,Finset.sum_smul,mul_smul]
    intro i
    rw [← hk,← Int.cast_mul,← phase_eq_iff hq]
    have ht' := ht i
    rw [hp] at ht'
    simpa only [phase,mul_smul] using ht'
  · intro h
    refine ⟨phase q k,fun i => ?_⟩
    change e i • (k • _) = _
    rw [← mul_smul]
    apply (phase_eq_iff hq _ _).mpr
    simpa [Int.cast_mul,hk] using h i

theorem hits_iff_residue {n q : ℕ} (hq : 0 < q) {e u : Fin n → ℤ} (he : Primitive e) :
    Hits e q u ↔ ∃ k : ZMod q, ∀ i, (e i : ZMod q)*k = u i := by
  obtain ⟨w,hw⟩ := he
  rw [hits_iff_test hq e u w hw]
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨k,hk⟩
    have hh : ∑ j, ((w j:ℤ):ZMod q) * ((u j:ℤ):ZMod q) = k := by
      simp_rw [← hk]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← Int.cast_mul, ← Int.cast_sum,hw,Int.cast_one,one_mul]
    simpa [hh] using hk

/-- Modular primitivity of the numerator means its coordinates generate the unit ideal modulo q. -/
def PrimitiveMod {n : ℕ} (u : Fin n → ℤ) (q : ℕ) : Prop :=
  ∃ w : Fin n → ZMod q, ∑ i, w i * (u i : ZMod q) = 1

theorem hits_iff_unit {n q : ℕ} (hq : 0 < q) {e u : Fin n → ℤ} (he : Primitive e)
    (hu : PrimitiveMod u q) :
    Hits e q u ↔ ∃ k : (ZMod q)ˣ, ∀ i, (e i : ZMod q)*(k : ZMod q) = u i := by
  rw [hits_iff_residue hq he]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨w,hw⟩ := hu
    have hh : (∑ i, w i * (e i:ZMod q))*k = 1 := by
      simpa only [Finset.sum_mul,mul_assoc,hk] using hw
    have hunit : IsUnit k := isUnit_of_mul_eq_one_right _ _ hh
    exact ⟨hunit.unit,by simpa using hk⟩
  · rintro ⟨k,hk⟩; exact ⟨k,hk⟩

/-- Every residue class meets a strict homogeneous rational cone as soon as
the cone contains one integer vector. The construction is an explicit translation. -/
theorem cone_has_residue {n d : ℕ} (A : Fin n → Fin d → ℤ) (w x : Fin d → ℤ)
    (hpos : ∀ j, 0 < ∑ i, A j i*w i) {q : ℕ} (hq : 0 < q) :
    ∃ v : Fin d → ℤ, (∀ i, (v i : ZMod q) = x i) ∧ ∀ j, 0 < ∑ i, A j i*v i := by
  let m : ℤ := 1+∑ j, |∑ i, A j i * x i|
  let v (i : Fin d) := x i + (q:ℤ)*m*w i
  refine ⟨v,fun i => ?_, fun j => ?_⟩
  · simp [v]
  · have hh : |∑ i, A j i*x i| < m := by
      have h := Finset.single_le_sum (fun k (_ : k∈(Finset.univ : Finset (Fin n))) =>
        abs_nonneg (∑ i, A k i*x i)) (Finset.mem_univ j)
      dsimp [m]
      omega
    have hm : 0 ≤ m := (abs_nonneg _).trans hh.le
    have hq' : (1:ℤ) ≤ (q:ℤ) := by exact_mod_cast hq
    have hw : (1:ℤ) ≤ ∑ i, A j i*w i := by have := hpos j; omega
    have hd : m ≤ (q:ℤ)*m*(∑ i, A j i*w i) :=
      (le_mul_of_one_le_left hm hq').trans
        (le_mul_of_one_le_right (mul_nonneg (by omega) hm) hw)
    have he : ∑ i, A j i*v i = (∑ i, A j i*x i)+(q:ℤ)*m*(∑ i, A j i*w i) := by
      simp only [v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    linarith only [neg_le_abs (∑ i, A j i * x i),hh,hd]

end SinSum.Torsion


