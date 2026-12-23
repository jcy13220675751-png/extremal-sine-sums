import SinSum.IntervalPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-! Root isolation from arbitrary convergent rational enclosures, including repeated roots. -/
open scoped Polynomial Topology
open Polynomial Set Filter
namespace SinSum.RootInterval
open Mann Coeffs

structure Approximates (W : ℕ → ℚ×ℚ) (m : ℝ) : Prop where
  bounds : ∀ k, ((W k).1:ℝ)<m ∧ m<((W k).2:ℝ)
  left : Tendsto (fun k => ((W k).1:ℝ)) atTop (𝓝 m)
  right : Tendsto (fun k => ((W k).2:ℝ)) atTop (𝓝 m)

def signed (S : List ℚ) (I : ℚ×ℚ) : Bool :=
  let D := rangeValue I.1 I.2 (Coeffs.derivative S)
  decide (0<D.1 ∨ D.2<0)

private theorem unique_of_signed (S : List ℚ) (I : ℚ×ℚ) (h : signed S I=true) :
    Set.InjOn (fun x : ℝ => aeval x (coefficientPolynomial S)) (Icc (I.1:ℝ) (I.2:ℝ)) := by
  let P := coefficientPolynomial S
  have bound (x : ℝ) (hx : x∈interior (Icc (I.1:ℝ) (I.2:ℝ))) :
      ((rangeValue I.1 I.2 (Coeffs.derivative S)).1:ℝ) ≤ deriv (fun x : ℝ => aeval x P) x ∧
      deriv (fun x : ℝ => aeval x P) x ≤ ((rangeValue I.1 I.2 (Coeffs.derivative S)).2:ℝ) := by
    rw [(range_cast _ _ _).1,(range_cast _ _ _).2,P.deriv_aeval,←derivative_spec]
    exact range_bounds _ _ _ _ (interior_subset hx)
  rcases of_decide_eq_true h with hpos | hneg
  · have hp : (0:ℝ)< ((rangeValue I.1 I.2 (Coeffs.derivative S)).1:ℝ) := by exact_mod_cast hpos
    exact (strictMonoOn_of_deriv_pos (convex_Icc ..) P.continuous_aeval.continuousOn
      (fun x hx => hp.trans_le (bound x hx).1)).injOn
  · have hn : ((rangeValue I.1 I.2 (Coeffs.derivative S)).2:ℝ)<0 := by exact_mod_cast hneg
    exact (strictAntiOn_of_deriv_neg (convex_Icc ..) P.continuous_aeval.continuousOn
      (fun x hx => (bound x hx).2.trans_lt hn)).injOn

private theorem eventually_signed (S : List ℚ) (W : ℕ → ℚ×ℚ) {m : ℝ} (hw : Approximates W m)
    (hd : aeval m (coefficientPolynomial S).derivative ≠ 0) : ∃ k,signed S (W k)=true := by
  let v := aeval m (coefficientPolynomial S).derivative
  let D := Coeffs.derivative S
  have hpoint : rangeValue m m D=(v,v) := by rw [range_point]; simp [D,v,derivative_spec]
  have lim : Tendsto (fun k => rangeValue ((W k).1:ℝ) ((W k).2:ℝ) D) atTop (𝓝 (v,v)) := by
    rw [←hpoint]
    exact ((range_continuous D).tendsto (m,m)).comp (hw.left.prodMk_nhds hw.right)
  have ls : Tendsto (fun k => (rangeValue ((W k).1:ℝ) ((W k).2:ℝ) D).2) atTop (𝓝 v) := (continuous_snd.tendsto (v,v)).comp lim
  have lf : Tendsto (fun k => (rangeValue ((W k).1:ℝ) ((W k).2:ℝ) D).1) atTop (𝓝 v) := (continuous_fst.tendsto (v,v)).comp lim
  rcases lt_or_gt_of_ne hd with hn|hp
  · obtain ⟨k,hk⟩ := (ls.eventually (Iio_mem_nhds hn)).exists
    have e := (range_cast D (W k).1 (W k).2).2
    change (rangeValue ((W k).1:ℝ) ((W k).2:ℝ) D).2 < 0 at hk
    rw [←e] at hk
    exact ⟨k,decide_eq_true (Or.inr (by exact_mod_cast hk))⟩
  · obtain ⟨k,hk⟩ := (lf.eventually (Ioi_mem_nhds hp)).exists
    have e := (range_cast D (W k).1 (W k).2).1
    change 0 < (rangeValue ((W k).1:ℝ) ((W k).2:ℝ) D).1 at hk
    rw [←e] at hk
    exact ⟨k,decide_eq_true (Or.inl (by exact_mod_cast hk))⟩

/-- Runtime data are polynomial coefficients and an algorithm for rational enclosures. -/
def isolate (cs : List ℚ) (W : ℕ → ℚ×ℚ) (hn : coefficientPolynomial cs≠0)
    (valid : ∃ m : ℝ, Approximates W m ∧ aeval m (coefficientPolynomial cs)=0) : ℚ×ℚ :=
  let S := squarefreePart cs hn
  W (Nat.find (show ∃ k,signed S (W k)=true from by
    obtain ⟨m,hw,hm⟩ := valid
    obtain ⟨hs,hd⟩ := squarefree_eval cs hn m
    exact eventually_signed S W hw (hd (hs.mpr hm))))

theorem isolate_spec (cs : List ℚ) (W : ℕ → ℚ×ℚ) (hn : coefficientPolynomial cs≠0)
    (valid : ∃ m : ℝ, Approximates W m ∧ aeval m (coefficientPolynomial cs)=0) {m : ℝ}
    (hw : Approximates W m) (hm : aeval m (coefficientPolynomial cs)=0) :
    let I := isolate cs W hn valid
    (I.1:ℝ)<m ∧ m<(I.2:ℝ) ∧
      ∀ z : ℝ, z∈Icc (I.1:ℝ) (I.2:ℝ) → aeval z (coefficientPolynomial cs)=0 → z=m := by
  let S := squarefreePart cs hn
  have halt := eventually_signed S W hw ((squarefree_eval cs hn m).2 ((squarefree_eval cs hn m).1.mpr hm))
  let k := Nat.find halt
  change ((W k).1:ℝ)<m ∧ m<((W k).2:ℝ) ∧ _
  refine ⟨(hw.bounds k).1,(hw.bounds k).2,?_⟩
  intro z hz hroot
  apply unique_of_signed S (W k) (Nat.find_spec halt) hz ⟨(hw.bounds k).1.le,(hw.bounds k).2.le⟩
  exact ((squarefree_eval cs hn z).1.mpr hroot).trans ((squarefree_eval cs hn m).1.mpr hm).symm

end SinSum.RootInterval
