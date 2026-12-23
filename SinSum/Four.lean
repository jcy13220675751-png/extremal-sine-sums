module

public import SinSum.FourConclusion
public import SinSum.FourPlaneReduction
public import SinSum.FourScreenCheck

@[expose] public section

namespace SinSum
open Set

theorem four_sublevel_iff {a : Fin 4 → ℝ} (ha : Positive a) :
    peak a ≤ 12/5 ↔ QuadrupleShape a :=
  shape_four_reduction FourScreen.all_verified (fun _ => FourCover.plane_of_small_peak) ha

theorem M_four : M 4 = peak quadruple :=
  minimum_four_of_sublevel (fun _ => four_sublevel_iff)

theorem M_four_exact :
    ∃ y ∈ Ioo ((856782401:ℝ)/1000000000) (856782402/1000000000),
      Certificates.criticalFour y = 0 ∧
      (∀ z ∈ Ioo ((856782401:ℝ)/1000000000) (856782402/1000000000),
        Certificates.criticalFour z = 0 → z = y) ∧
      M 4 = Certificates.valueFour (Real.sqrt y) := by
  rw [M_four]
  exact quadruple_exact

theorem peak_eq_M_four_iff {a : Fin 4 → ℝ} (ha : Positive a) :
    peak a = M 4 ↔ QuadrupleShape a := by
  rw [M_four]
  constructor
  · exact fun h => (four_sublevel_iff ha).mp (h.le.trans quadruple_lt.le)
  · rintro ⟨e,c,hc,he⟩
    rw [← peak_perm a e,he,peak_scale quadruple hc.ne']

end SinSum
