module

public import SinSum.RealOpen
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace SinSum

/-- If a sign-changing real function has all its zeros on a given level,
every direction outside finitely many explicit-type rational hyperplanes
attains that level. A zero on the orbit is a genuine finite-time hit. -/
theorem sign_split {d : ℕ} (g f : C(UnitAddTorus (Fin d), ℝ)) (c : ℝ)
    (pos : ∃ x, 0 < g x) (neg : ∃ x, g x < 0) (zero : ∀ x, g x = 0 → f x = c) :
    ∃ S : Finset (Fin d → ℤ), (∀ m ∈ S, m ≠ 0) ∧ ∀ v : Fin d → ℝ,
      (∀ m ∈ S, (∑ i, (m i:ℝ)*v i) ≠ 0) →
      ∃ t : ℝ, f (fun i => ((v i*t : ℝ) : UnitAddCircle)) = c := by
  classical
  obtain ⟨A,hA,hpos⟩ := exists_finite_real_open_level g 0 pos
  have hneg' : ∃ x, 0 < (-g) x := by obtain ⟨x,hx⟩ := neg; exact ⟨x, by simpa using hx⟩
  obtain ⟨B,hB,hneg⟩ := exists_finite_real_open_level (-g) 0 hneg'
  refine ⟨A ∪ B,fun m hm => (Finset.mem_union.mp hm).elim (hA m) (hB m),?_⟩
  intro v h
  let line := fun (t : ℝ) (i : Fin d) => ((v i*t : ℝ) : UnitAddCircle)
  have hp : ∃ t, 0 < g (line t) := by
    by_contra! hno
    obtain ⟨m,hm,he⟩ := hpos v hno
    exact h m (Finset.mem_union_left _ hm) he
  have hn : ∃ t, g (line t) < 0 := by
    by_contra! hno
    obtain ⟨m,hm,he⟩ := hneg v (fun t => by simpa [line] using hno t)
    exact h m (Finset.mem_union_right _ hm) he
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hp
  have hc : Continuous (fun t => g (line t)) := g.continuous.comp (by
    apply continuous_pi; intro i
    exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id))
  obtain ⟨t,ht⟩ := intermediate_value_univ a b hc ⟨ha.le,hb.le⟩
  exact ⟨t,zero _ ht⟩

end SinSum
