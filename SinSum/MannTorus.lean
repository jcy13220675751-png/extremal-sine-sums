module

public import SinSum.MannCover
public import SinSum.FiberGrid
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! Converting character-label patterns into integer equations in additive torus coordinates. -/
noncomputable section
open scoped BigOperators
namespace SinSum.Mann
open Fiber

def circleChar : AddChar UnitAddCircle ℂ := Circle.coeHom.compAddChar AddCircle.toCircle_addChar

theorem circleChar_injective : Function.Injective circleChar :=
  Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

def labelRoot (N : ℕ) : ℂ := circleChar (Torsion.phase N 1)

private theorem labelRoot_pow (N k : ℕ) : (labelRoot N)^k = circleChar (Torsion.phase N k) := by
  rw [labelRoot,← AddChar.map_nsmul_eq_pow]
  simp [Torsion.phase]

theorem labelRoot_primitive (N : ℕ) (hp : 0 < N) : IsPrimitiveRoot (labelRoot N) N := by
  have e (k : ℕ) : (labelRoot N)^k=1 ↔ N ∣ k := by
    rw [labelRoot_pow,← circleChar.map_zero_eq_one,circleChar_injective.eq_iff]
    have hx : Torsion.phase N 0 = 0 := by simp [Torsion.phase]
    rw [← hx,Torsion.phase_eq_iff hp]
    simp [ZMod.natCast_eq_zero_iff]
  exact ⟨(e N).mpr dvd_rfl,fun k => (e k).mp⟩

private theorem pair_equation (N : ℕ) (x y : UnitAddCircle) (i j : ℕ) :
    circleChar x*(labelRoot N)^j = circleChar y*(labelRoot N)^i ↔
      x-y = Torsion.phase N ((i:ℤ)-(j:ℤ)) := by
  rw [labelRoot_pow,labelRoot_pow,← circleChar.map_add_eq_mul,← circleChar.map_add_eq_mul,
    circleChar_injective.eq_iff]
  unfold Torsion.phase
  rw [sub_smul]
  rw [sub_eq_sub_iff_add_eq_add]
  simp only [add_comm y]

def ij {n : ℕ} (k : Fin (n*n)) : Fin n × Fin n := finProdFinEquiv.symm k

def equationRows {n d : ℕ} (A : IMat n d) (P : Pattern (Fin n)) : IMat (n*n) d :=
  fun k j => if P.1.part (ij k).1 = P.1.part (ij k).2 then A (ij k).1 j-A (ij k).2 j else 0

def equationNumerators {n : ℕ} (P : Pattern (Fin n)) : Fin (n*n) → ℤ :=
  fun k => if P.1.part (ij k).1 = P.1.part (ij k).2 then
    ((P.2 (ij k).1).val:ℤ)-(P.2 (ij k).2).val else 0

def equationTarget {n : ℕ} (P : Pattern (Fin n)) : UnitAddTorus (Fin (n*n)) :=
  fun k => Torsion.phase (labelOrder (Fin n)) (equationNumerators P k)

def terms {n d : ℕ} (A : IMat n d) (x : UnitAddTorus (Fin d)) : Fin n → ℂ :=
  fun i => circleChar (torusMap A x i)

theorem matches_iff_torusMap {n d : ℕ} (A : IMat n d) (P : Pattern (Fin n))
    (x : UnitAddTorus (Fin d)) :
    Matches (labelRoot (labelOrder (Fin n))) P (terms A x) ↔
      torusMap (equationRows A P) x = equationTarget P := by
  have e {i j : Fin n} (hij : P.1.part i = P.1.part j) :
      torusMap (equationRows A P) x (finProdFinEquiv (i,j)) =
        torusMap A x i-torusMap A x j := by
    simp [torusMap,equationRows,ij,hij,sub_smul,Finset.sum_sub_distrib]
  constructor
  · intro h
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    by_cases hij : P.1.part i = P.1.part j
    · rw [e hij]
      have hj : j ∈ P.1.part i := by rw [hij]; exact P.1.mem_part (Finset.mem_univ _)
      have hpair := h _ (P.1.part_mem.mpr (Finset.mem_univ i)) _ (P.1.mem_part (Finset.mem_univ i)) _ hj
      simpa [equationTarget,equationNumerators,ij,hij] using (pair_equation _ _ _ _ _).mp hpair
    · simp [torusMap,equationRows,equationTarget,equationNumerators,ij,hij,Torsion.phase]
  · intro h b hb i hi j hj
    have hij : P.1.part i = P.1.part j := (P.1.part_eq_of_mem hb hi).trans (P.1.part_eq_of_mem hb hj).symm
    apply (pair_equation _ _ _ _ _).mpr
    have eq := congrFun h (finProdFinEquiv (i,j))
    rw [e hij] at eq
    simpa [equationTarget,equationNumerators,ij,hij] using eq

theorem zero_of_equation {n d : ℕ} (c : Fin n → ℚ) (A : IMat n d) (P : Pattern (Fin n))
    (hP : P ∈ patterns c) (x : UnitAddTorus (Fin d))
    (hx : torusMap (equationRows A P) x = equationTarget P) :
    ∑ i, (c i:ℂ)*terms A x i = 0 :=
  zero_of_matches (labelRoot_primitive _ (primorial_pos _)) c _ hP ((matches_iff_torusMap A P x).2 hx)

theorem torus_zero_iff {n d : ℕ} (c : Fin n → ℚ) (A : IMat n d)
    (x : UnitAddTorus (Fin d)) (ht : ∃ q : ℕ, 0 < q ∧ (q:ℤ) • x=0) :
    (∑ i, (c i:ℂ)*terms A x i = 0) ↔
      ∃ P ∈ patterns c, torusMap (equationRows A P) x = equationTarget P := by
  obtain ⟨q,hq,hx⟩ := ht
  have ha : (q:ℤ) • torusMap A x = 0 := by rw [← torusMap_zsmul,hx]; funext i; simp [torusMap]
  have tor (i : Fin n) : ∃ m : ℕ, 0 < m ∧ terms A x i ^ m = 1 := by
    refine ⟨q,hq,?_⟩
    unfold terms
    rw [← AddChar.map_nsmul_eq_pow,← natCast_zsmul,show (q:ℤ) • torusMap A x i = 0 from congrFun ha i,
      circleChar.map_zero_eq_one]
  rw [torsion_zero_iff (labelRoot_primitive _ (primorial_pos _)) c _ tor]
  simp_rw [matches_iff_torusMap]

end SinSum.Mann
