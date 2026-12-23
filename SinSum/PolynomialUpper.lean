module

public import SinSum.CayleyRepresentation

@[expose] public section

/-! Turning a node's upper-bound question into a universal polynomial
inequality over the reals, with rational coefficients and circle constraints. -/
open scoped BigOperators
namespace SinSum.Chart
open MvPolynomial

noncomputable section
def homogeneous {d : ℕ} (P : Poly d ℚ) (b : Fin d → ℕ) :
    MvPolynomial ((Fin d) ⊕ (Fin d)) ℚ :=
  (∏ i, X (Sum.inr i)^(b i-P.degreeOf i)) *
  ∑ m ∈ P.support, C (P.coeff m) * ∏ i,
    X (Sum.inl i)^(m i) * X (Sum.inr i)^(P.degreeOf i-m i)

private theorem homogeneous_eval {d : ℕ} (P : Poly d ℚ) (b : Fin d → ℕ) (x y : Fin d → ℝ) :
    aeval (Sum.elim x y) (homogeneous P b) = pad (algebraMap ℚ ℝ) P b x y := by
  simp [homogeneous,pad,homValue]

theorem param_pairs {d : ℕ} (x y : Fin d → ℝ) (h : ∀ i, x i^2+y i^2=1) :
    ∃ t : Tor d, sn t=x ∧ cr t=y := by
  let z (i : Fin d) : ℂ := ⟨y i,x i⟩
  have hz (i) : ‖z i‖ = 1 := by
    have hsq : ‖z i‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      change y i*y i+x i*x i = (1:ℝ)^2
      nlinarith only [h i]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let u (i : Fin d) : Circle := ⟨z i,by
    change z i ∈ Metric.sphere (0:ℂ) 1
    simpa [Metric.mem_sphere] using hz i⟩
  let e := AddCircle.homeomorphCircle (T:=1) one_ne_zero
  let t (i : Fin d) := e.symm (u i)
  have he (i) : AddCircle.toCircle (t i) = u i := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]; exact e.apply_symm_apply _
  exact ⟨t,funext (fun i => by simp [sn,he,u,z]),funext (fun i => by simp [cr,he,u,z])⟩

private theorem twice_surjective {d : ℕ} (θ : Tor d) : ∃ t : Tor d, (2:ℤ) • t=θ := by
  choose v _ he using fun i => AddCircle.eq_coe_Ico (θ i)
  refine ⟨fun i => ((v i/2:ℝ):UnitAddCircle),funext (fun i => ?_)⟩
  change (2:ℤ) • ((v i/2:ℝ):UnitAddCircle)=θ i
  rw [← he i,← AddCircle.coe_zsmul,zsmul_eq_mul]
  congr 1; push_cast; ring

/-- The same polynomial works simultaneously for every real cutoff. -/
theorem torus_upper_polynomial {n d : ℕ} (B : IMat n d) :
    ∃ P : MvPolynomial ((Fin d) ⊕ (Fin d)) ℚ, ∀ c : ℝ,
      (∀ θ, torusWave B θ ≤ c) ↔
        ∀ x y : Fin d → ℝ, (∀ i, x i^2+y i^2=1) → aeval (Sum.elim x y) P ≤ c := by
  obtain ⟨b,P,_,he⟩ := represented_level (algebraMap ℚ ℝ) B 0
  have hrep (t : Tor d) : torusWave B ((2:ℤ) • t) =
      pad (algebraMap ℚ ℝ) P (fun i => 2*b i) (sn t) (cr t) := by
    have e : torusWave B ((2:ℤ) • t) - (algebraMap ℚ ℝ) 0 =
        pad (algebraMap ℚ ℝ) P (fun i => 2*b i) (sn t) (cr t) := he t
    simpa only [map_zero,sub_zero] using e
  refine ⟨homogeneous P (fun i => 2*b i),fun c => ⟨?_,?_⟩⟩
  · intro h x y hxy
    obtain ⟨t,rfl,rfl⟩ := param_pairs x y hxy
    rw [homogeneous_eval,← hrep t]
    exact h _
  · intro h θ
    obtain ⟨t,rfl⟩ := twice_surjective θ
    have hu (i) : sn t i^2+cr t i^2=1 := by
      have hnorm := Circle.normSq_coe (AddCircle.toCircle (t i))
      rw [Complex.normSq_apply] at hnorm
      dsimp [sn,cr]; nlinarith only [hnorm]
    have hp := h (sn t) (cr t) hu
    rwa [homogeneous_eval,← hrep t] at hp

end
end SinSum.Chart
