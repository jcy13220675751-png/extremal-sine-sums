module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Removing the common perturbation-parameter factor of an eliminant. -/
noncomputable section
open Polynomial Filter
open scoped Polynomial Polynomial.Bivariate Topology
namespace SinSum.Stationary

def biv (t y : ℝ) : ℚ[X][Y] →+* ℝ := eval₂RingHom (aeval t).toRingHom y

theorem biv_swap (H : ℚ[X][Y]) (t y : ℝ) :
    biv t y (Bivariate.swap H) = biv y t H := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial k p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add,hp,hq]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      simp [biv]; ring

/-- A nonzero eliminant has a normalized representation
H(T,Y) = T^e (q(Y) + T V(Y,T)), with a nonzero univariate q. -/
theorem split_parameter (H : ℚ[X][Y]) (hH : H ≠ 0) :
    ∃ (e : ℕ) (q : ℚ[X]) (V : ℚ[X][Y]), q ≠ 0 ∧
      Bivariate.swap H = Y^e * (C q + Y*V) := by
  let S := Bivariate.swap H
  have hS : S ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).mpr hH
  obtain ⟨G,he,hdiv⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd S hS 0
  simp only [map_zero,sub_zero] at he hdiv
  have hq : G.coeff 0 ≠ 0 := by simpa only [X_dvd_iff] using hdiv
  obtain ⟨V,hV⟩ : X ∣ G - C (G.coeff 0) := by rw [X_dvd_iff]; simp
  have hG : G = C (G.coeff 0)+X*V := by rw [← hV]; ring
  exact ⟨_,_,V,hq,he.trans (congrArg (_ * ·) hG)⟩

theorem continuous_biv (V : ℚ[X][Y]) : Continuous (fun a : ℝ×ℝ => biv a.1 a.2 V) := by
  induction V using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]; exact hp.add hq
  | monomial k q =>
    change Continuous (fun a : ℝ×ℝ => eval₂ (aeval a.1).toRingHom a.2 (monomial k q))
    simp only [eval₂_monomial]
    change Continuous (fun a : ℝ×ℝ => aeval a.1 q * a.2 ^ k)
    fun_prop

theorem normalized_limit (q : ℚ[X]) (V : ℚ[X][Y]) (e : ℕ) {t y : ℕ → ℝ} {m : ℝ}
    (hpos : ∀ k, t k ≠ 0) (ht : Tendsto t atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 m))
    (hz : ∀ᶠ k in atTop, t k^e * (aeval (y k) q + t k * biv (y k) (t k) V) = 0) :
    aeval m q = 0 := by
  have he : ∀ᶠ k in atTop, aeval (y k) q + t k*biv (y k) (t k) V=0 := by
    filter_upwards [hz] with k hk
    exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ (hpos k))
  have hv := (continuous_biv V).continuousAt.tendsto.comp (hy.prodMk_nhds ht)
  have hq : Tendsto (fun k => aeval (y k) q) atTop (𝓝 (aeval m q)) :=
    (show Continuous (fun x : ℝ => aeval x q) by fun_prop).continuousAt.tendsto.comp hy
  have hl := hq.add (ht.mul hv)
  have h0 : Tendsto (fun k => aeval (y k) q + t k*biv (y k) (t k) V) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (he.mono (fun _ hk => hk.symm))
  simpa using tendsto_nhds_unique hl h0

end SinSum.Stationary
