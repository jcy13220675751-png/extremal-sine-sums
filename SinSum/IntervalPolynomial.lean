module

public import SinSum.SquarefreeCode
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Rational interval arithmetic, with convergence at singleton intervals. -/
open scoped Polynomial Topology
open Polynomial Set
namespace SinSum.RootInterval
open Mann Coeffs

def times {K : Type*} [Field K] [LinearOrder K] (v w : K×K) : K×K :=
  (min (min (v.1*w.1) (v.2*w.1)) (min (v.1*w.2) (v.2*w.2)),
   max (max (v.1*w.1) (v.2*w.1)) (max (v.1*w.2) (v.2*w.2)))

/-- Enclosure of a rational polynomial over an interval using only arithmetic and min/max. -/
def rangeValue {K : Type*} [Field K] [LinearOrder K] (a b : K) : List ℚ → K×K
  | [] => (0,0)
  | c::cs => let W := times (a,b) (rangeValue a b cs); ((c:K)+W.1,(c:K)+W.2)

private theorem mul_bounds {a b m lo hi t : ℝ} (h : a≤m ∧ m≤b)
    (ha : lo≤a*t ∧ a*t≤hi) (hb : lo≤b*t ∧ b*t≤hi) : lo≤m*t ∧ m*t≤hi := by
  rcases le_total 0 t with z|z
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right h.1 z),(mul_le_mul_of_nonneg_right h.2 z).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right h.2 z),(mul_le_mul_of_nonpos_right h.1 z).trans ha.2⟩

private theorem times_bounds (a b : ℝ×ℝ) {x y : ℝ} (hx : x∈Icc a.1 a.2) (hy : y∈Icc b.1 b.2) :
    x*y∈Icc (times a b).1 (times a b).2 := by
  let l := (times a b).1
  let u := (times a b).2
  have h₁ : l≤a.1*b.1 ∧ a.1*b.1≤u := ⟨(min_le_left ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_left ..)⟩
  have h₂ : l≤a.2*b.1 ∧ a.2*b.1≤u := ⟨(min_le_left ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_left ..)⟩
  have h₃ : l≤a.1*b.2 ∧ a.1*b.2≤u := ⟨(min_le_right ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_right ..)⟩
  have h₄ : l≤a.2*b.2 ∧ a.2*b.2≤u := ⟨(min_le_right ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_right ..)⟩
  have hb1 := mul_bounds hx h₁ h₂
  have hb2 := mul_bounds hx h₃ h₄
  rw [mul_comm]
  apply mul_bounds hy <;> simpa only [mul_comm] using ‹_›

theorem range_bounds (cs : List ℚ) (a b x : ℝ) (hx : x∈Icc a b) :
    aeval x (coefficientPolynomial cs) ∈ Icc (rangeValue a b cs).1 (rangeValue a b cs).2 := by
  induction cs with
  | nil => simp [rangeValue,coefficientPolynomial]
  | cons c cs ih =>
    have h := times_bounds (a,b) (rangeValue a b cs) hx ih
    simp only [coefficientPolynomial,map_add,aeval_C,map_mul,aeval_X,rangeValue,Set.mem_Icc]
    exact ⟨add_le_add_right h.1 _,add_le_add_right h.2 _⟩

theorem range_point (cs : List ℚ) (m : ℝ) :
    rangeValue m m cs = (aeval m (coefficientPolynomial cs),aeval m (coefficientPolynomial cs)) := by
  induction cs with
  | nil => simp [rangeValue,coefficientPolynomial]
  | cons c cs ih => simp [rangeValue,coefficientPolynomial,ih,times]

theorem range_continuous (cs : List ℚ) : Continuous (fun x : ℝ×ℝ => rangeValue x.1 x.2 cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih =>
    unfold rangeValue times
    fun_prop

theorem range_cast (cs : List ℚ) (a b : ℚ) :
    ((rangeValue a b cs).1:ℝ) = (rangeValue (a:ℝ) (b:ℝ) cs).1 ∧
    ((rangeValue a b cs).2:ℝ) = (rangeValue (a:ℝ) (b:ℝ) cs).2 := by
  induction cs with
  | nil => simp [rangeValue]
  | cons c cs ih => simp [rangeValue,times,ih.1,ih.2]

end SinSum.RootInterval
