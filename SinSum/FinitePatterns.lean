import SinSum.TorsionDecision
import Mathlib.Data.Finset.Sort

open scoped Polynomial BigOperators Matrix
namespace SinSum.Mann
open LocalDigits Fiber

private def patTag {r : ℕ} (P : Pattern (Fin r)) :=
  Encodable.encode (P.1.parts,List.ofFn P.2)

private theorem patTag_inj {r : ℕ} : Function.Injective (@patTag r) := by
  intro P Q h
  obtain ⟨h1,h2⟩ := Prod.mk.inj (Encodable.encode_injective h)
  exact Prod.ext (Finpartition.ext h1) (List.ofFn_injective h2)

private def sortedAll {α : Type*} [Fintype α] (tag : α → ℕ) (ht : Function.Injective tag) : List α := by
  letI : LinearOrder α := LinearOrder.lift' tag ht
  exact (Finset.univ : Finset α).sort (· ≤ ·)

private theorem mem_sortedAll {α : Type*} [Fintype α] (tag : α → ℕ) (ht : Function.Injective tag) (a : α) :
    a ∈ sortedAll tag ht := by
  letI : LinearOrder α := LinearOrder.lift' tag ht
  exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ a)

/-- Explicit finite enumeration of partitions of the characters and permitted phase labels. -/
def allPatterns (r : ℕ) : List (Pattern (Fin r)) := sortedAll patTag (@patTag_inj r)

theorem mem_allPatterns {r : ℕ} (P : Pattern (Fin r)) : P ∈ allPatterns r := mem_sortedAll _ _ P

/-- A deterministic list of all base grid points of a fixed order. -/
def allGrid (d N : ℕ) : List (Fin d → Fin N) := sortedAll (fun r : Fin d → Fin N => Encodable.encode (List.ofFn r))
    (Encodable.encode_injective.comp List.ofFn_injective)

theorem mem_allGrid {d N : ℕ} (r : Fin d → Fin N) : r ∈ allGrid d N := mem_sortedAll _ _ r

/-- Integer congruence test for membership in a labelled character fiber. -/
def gridInFiber {m d : ℕ} (D : IMat m d) (q : ℕ) (b : Fin m → ℤ) (k : ℕ)
    (r : Fin d → Fin (k*(k*q))) : Bool :=
  let N := k*(k*q)
  decide (∀ i, (((k:ℤ)*(D *ᵥ (fun j => ((r j).val:ℤ))) i : ℤ) : ZMod N) =
    ((((k:ℤ)*k)*b i:ℤ) : ZMod N))

theorem gridInFiber_correct {m d : ℕ} (D : IMat m d) {q : ℕ} (hq : 0<q)
    (b : Fin m → ℤ) {k : ℕ} (hk : 0<k) (r : Fin d → Fin (k*(k*q))) :
    gridInFiber D q b k r=true ↔
      torusMap D ((k:ℤ) • gridPoint r) = (fun i => Torsion.phase q (b i)) := by
  let N := k*(k*q)
  have hN : 0<N := Nat.mul_pos hk (Nat.mul_pos hk hq)
  have same (a : ℤ) : Torsion.phase N (((k:ℤ)*k)*a) = Torsion.phase q a := by
    unfold Torsion.phase
    simp only [←AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,N,Nat.cast_mul]
    apply congrArg (fun t : ℝ => (t:UnitAddCircle))
    field_simp
  have lhs (i : Fin m) : torusMap D ((k:ℤ) • gridPoint r) i =
      Torsion.phase N ((k:ℤ)*(D *ᵥ (fun j => ((r j).val:ℤ))) i) := by
    rw [torusMap_zsmul,torusMap_gridPoint]
    change (k:ℤ) • Torsion.phase N _ = _
    rw [Torsion.phase,Torsion.phase,mul_smul]
  simp only [gridInFiber,decide_eq_true_eq,funext_iff,lhs,←same,←Torsion.phase_eq_iff hN]

/-- The test of equality to the chosen real root is called only after both the
rational vanishing-block and exact congruence conditions have succeeded. -/
def buildCatalogue {r d : ℕ} (A : IMat r d) (valid : Pattern (Fin r) → Bool)
    (test : (P : Pattern (Fin r)) → valid P=true →
      (v : Fin d → Fin (targetDenominator A P)) →
      gridInFiber (equationRows A P) (labelOrder (Fin r)) (equationNumerators P) (clearing (equationRows A P)) v=true → Bool) :
    List (Constraint d) :=
  (allPatterns r).flatMap (fun P =>
    if h : valid P=true then
      ((allGrid d (targetDenominator A P)).filter (fun v =>
        if he : gridInFiber (equationRows A P) (labelOrder (Fin r))
            (equationNumerators P) (clearing (equationRows A P)) v=true then test P h v he else false)).map
        (fun v => catalogueEntry A P ((equationRows A P) *ᵥ (fun j => ((v j).val:ℤ))))
    else [])


theorem mem_buildCatalogue {r d : ℕ} (c : Fin r → ℚ) (A : IMat r d)
    (f : UnitAddTorus (Fin d) → ℝ) (y : ℝ)
    (valid : Pattern (Fin r) → Bool) (hvalid : ∀ P, valid P=true ↔ P ∈ patterns c)
    (test : (P : Pattern (Fin r)) → valid P=true →
      (v : Fin d → Fin (targetDenominator A P)) →
      gridInFiber (equationRows A P) (labelOrder (Fin r)) (equationNumerators P) (clearing (equationRows A P)) v=true → Bool)
    (ht : ∀ P hv v he, test P hv v he=true ↔ f ((clearing (equationRows A P):ℤ) • gridPoint v)=y) (a : Constraint d) :
    a ∈ buildCatalogue A valid test ↔ ∃ P ∈ patterns c, ∃ u ∈ selectedNumerators A P f y, catalogueEntry A P u=a := by
  classical
  have fiber (P) := gridInFiber_correct (equationRows A P) (primorial_pos (Fintype.card (Fin r)))
    (equationNumerators P) (clearing_pos (equationRows A P))
  have filter_iff (P) (hp : valid P=true) (v : Fin d → Fin (targetDenominator A P)) :
      (if he : gridInFiber (equationRows A P) (labelOrder (Fin r)) (equationNumerators P) (clearing (equationRows A P)) v=true
        then test P hp v he else false)=true ↔
      torusMap (equationRows A P) ((clearing (equationRows A P):ℤ) • gridPoint v) = equationTarget P ∧
        f ((clearing (equationRows A P):ℤ) • gridPoint v)=y := by
    by_cases he : gridInFiber (equationRows A P) (labelOrder (Fin r)) (equationNumerators P) (clearing (equationRows A P)) v=true
    · rw [dif_pos he,ht]
      exact ⟨fun h => ⟨(fiber P v).mp he,h⟩,And.right⟩
    · rw [dif_neg he]
      apply iff_of_false (by decide) (fun hh => he ((fiber P v).mpr hh.1))
  constructor
  · intro hm
    obtain ⟨P,_,h⟩ := List.mem_flatMap.mp hm
    by_cases hp : valid P=true
    · rw [dif_pos hp] at h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have hcond := (filter_iff P hp v).mp (List.mem_filter.mp hv).2
      refine ⟨P,(hvalid P).mp hp,_,Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcond⟩,rfl⟩,rfl⟩
    · simp [hp] at h
  · rintro ⟨P,hP,u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have hp := (hvalid P).mpr hP
    refine List.mem_flatMap.mpr ⟨P,mem_allPatterns P,?_⟩
    rw [dif_pos hp]
    apply List.mem_map.mpr
    exact ⟨v,List.mem_filter.mpr ⟨mem_allGrid v,(filter_iff P hp v).mpr (Finset.mem_filter.mp hv).2⟩,rfl⟩

end SinSum.Mann
