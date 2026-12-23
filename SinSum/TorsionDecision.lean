module

public import SinSum.SineMann
public import SinSum.ConeCheck

@[expose] public section

/-! The finite torsion incidence test for every positive integer ray of an algebraic sine level. -/
open scoped BigOperators Polynomial Matrix
open Polynomial
namespace SinSum.Mann
open LocalDigits

def catalogueEntry {r d : ℕ} (A : IMat r d) (P : Pattern (Fin r))
    (u : Fin (r*r) → ℤ) : Constraint d := ⟨r*r,equationRows A P,targetDenominator A P,u⟩

/-- Integer data of all selected torsion cosets. The subsequent checker on the list is executable. -/
noncomputable def sineCatalogue {n d : ℕ} (B : IMat n d) (p : ℚ[X]) (y : ℝ) : List (Constraint d) := by
  classical
  let L := levelLaurent B p
  exact (patterns (weights L)).toList.flatMap (fun P =>
    (selectedNumerators (frequencies L) P (torusWave B) y).toList.map (catalogueEntry (frequencies L) P))

theorem mem_sineCatalogue {n d : ℕ} (B : IMat n d) (p : ℚ[X]) (y : ℝ) (a : Constraint d) :
    let L := levelLaurent B p
    a ∈ sineCatalogue B p y ↔
    ∃ P ∈ patterns (weights L), ∃ u ∈ selectedNumerators (frequencies L) P (torusWave B) y,
      catalogueEntry (frequencies L) P u = a := by
  classical
  simp [sineCatalogue]

def NoTorsionLevel {n d : ℕ} (B : IMat n d) (y : ℝ) (z : Fin d → ℤ) : Prop :=
  ¬∃ t : UnitAddCircle, (∃ q : ℕ, 0<q ∧ (q:ℤ) • t=0) ∧ torusWave B (ray z t)=y

/-- The Boolean check on the integer catalogue is equivalent to the existence of
an admissible direction avoiding every torsion level point, even for an empty admissible cone. -/
theorem catalogueCheck_correct {n d : ℕ} (B : IMat n d) (p : ℚ[X]) (hp : p≠0)
    (y : ℝ) (hy0 : y≠0) (hy : aeval (imaginaryValue y) p=0) :
    coneListCheck B (sineCatalogue B p y) = true ↔ ∃ z : Fin d → ℤ,
      (∀ i,0<(B *ᵥ z) i) ∧ NoTorsionLevel B y z := by
  let L := levelLaurent B p
  have hq (a) (ha : a ∈ sineCatalogue B p y) : 0<a.order := by
    obtain ⟨P,_,u,_,rfl⟩ := (mem_sineCatalogue B p y a).mp ha
    exact targetDenominator_pos _ P
  refine (coneListCheck_correct (fun i j => B i j) _ hq).trans ?_
  constructor
  · rintro ⟨z,hz,hm⟩
    refine ⟨z,hz,fun h => ?_⟩
    obtain ⟨P,hP,u,hu,hh⟩ := (sine_level_iff_hits B p hp y hy z).mp h
    have mem := (mem_sineCatalogue B p y (catalogueEntry (frequencies L) P u)).mpr ⟨P,hP,u,hu,rfl⟩
    exact (hm _ mem).2 hh
  · rintro ⟨z,hz,h⟩
    refine ⟨z,hz,fun a ha => ?_⟩
    obtain ⟨P,hP,u,hu,rfl⟩ := (mem_sineCatalogue B p y a).mp ha
    exact ⟨selected_sine_image_ne_zero B p hp y hy0 z (fun i => (hz i).ne') P hP u hu,
      fun hh => h ((sine_level_iff_hits B p hp y hy z).mpr ⟨P,hP,u,hu,hh⟩)⟩

/-- Just one Boolean on the finite integer list tests the all-directions torsion alternative. -/
theorem all_circles_hit_iff {n d : ℕ} (B : IMat n d) (y : ℝ) (hy0 : y≠0) (hy : IsAlgebraic ℚ y) :
    coneListCheck B (sineCatalogue B (sineMinpoly y) y) = false ↔ ∀ z : Fin d → ℤ,
      (∀ i,0<(B *ᵥ z) i) → ∃ t : UnitAddCircle,
        (∃ q : ℕ,0<q ∧ (q:ℤ) • t=0) ∧ torusWave B (ray z t)=y := by
  rw [← Bool.not_eq_true,catalogueCheck_correct B _ (sineMinpoly_ne_zero hy) y hy0 (minpoly.aeval _ _)]
  constructor
  · intro h z hz; by_contra hn; exact h ⟨z,hz,hn⟩
  · rintro h ⟨z,hz,hn⟩; exact hn (h z hz)

end SinSum.Mann
