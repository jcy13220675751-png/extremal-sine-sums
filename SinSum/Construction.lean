module

public import SinSum.MomentLimit
public import SinSum.ConstantTerm
public import Mathlib.Data.List.MinMax

@[expose] public section

open Filter
open scoped Topology

namespace SinSum.Moments

/-- Enumerate all ordered tuples with coordinates between zero and B. -/
def tuples (B : ℕ) : (n : ℕ) → List (Box n B)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange (B+1)).flatMap (fun i => (tuples B n).map (Fin.cons i))

theorem mem_tuples {n B : ℕ} (a : Box n B) : a ∈ tuples B n := by
  induction n with
  | zero => simp [tuples, Subsingleton.elim a Fin.elim0]
  | succ n ih =>
    simp only [tuples,List.mem_flatMap,List.mem_map]
    exact ⟨a 0,by simp,Fin.tail a,ih _,Fin.cons_self_tail a⟩

/-- The integer (-1)^r times the constant coefficient of the 2r-th power. -/
def score {n : ℕ} (a : Fin n → ℕ) (r : ℕ) : ℤ :=
  (-1)^r * signedWalk a (2*r) 0

/-- The first least-score tuple in lexicographic order, shifted up by boxFreq for use. -/
def winner (n r : ℕ) : MomentBox n r :=
  ((tuples (height n r-1) n).argmin (fun a => score (boxFreq a) r)).getD (fun _ => 0)

theorem winner_le {n r : ℕ} (a : MomentBox n r) :
    score (boxFreq (winner n r)) r ≤ score (boxFreq a) r := by
  unfold winner
  generalize he : (tuples (height n r-1) n).argmin (fun b => score (boxFreq b) r) = o
  cases o with
  | none =>
    have := mem_tuples a
    simp_all
  | some v => exact List.le_of_mem_argmin (mem_tuples a) he

theorem moment_eq_score {n : ℕ} (a : Fin n → ℕ) (r : ℕ) :
    evenMoment a r = (1/4 : ℝ)^r * (score a r : ℝ) := by
  rw [evenMoment_eq_signedWalk]
  simp only [score,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [← mul_assoc,← mul_pow]
  ring_nf

theorem score_nonneg {n : ℕ} (a : Fin n → ℕ) (r : ℕ) : 0 ≤ score a r := by
  have h : 0 ≤ evenMoment a r := MeasureTheory.integral_nonneg (fun _ => by positivity)
  rw [moment_eq_score] at h
  exact_mod_cast nonneg_of_mul_nonneg_right h (by positivity : 0 < (1/4:ℝ)^r)

theorem winner_moment (n r : ℕ) : momentNorm (boxFreq (winner n r)) r = L n r := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro a _
    unfold momentNorm
    rw [moment_eq_score,moment_eq_score]
    exact Real.rpow_le_rpow (mul_nonneg (by positivity) (by exact_mod_cast score_nonneg _ _))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast winner_le a) (by positivity)) (by positivity)
  · exact Finset.inf'_le _ (Finset.mem_univ _)

/-- This integer sequence is computable using only n and r. -/
def minimumScore (n r : ℕ) : ℤ := score (boxFreq (winner n r)) r

theorem L_eq_integer_formula (n r : ℕ) (hr : 0 < r) :
    L n r = (1/2 : ℝ) * (minimumScore n r : ℝ) ^ (((2*r : ℕ) : ℝ)⁻¹) := by
  rw [← winner_moment]
  unfold momentNorm
  rw [moment_eq_score,Real.mul_rpow (by positivity) (by exact_mod_cast score_nonneg _ _)]
  congr 1
  have h : ((1 / 4 : ℝ)^r) = (1 / 2 : ℝ)^(2*r) := by rw [pow_mul]; norm_num
  rw [h, Real.pow_rpow_inv_natCast (by norm_num) (by omega)]

/-- The exact arbitrary-n constant-term formula, in terms of computable integers. -/
theorem integer_formula {n : ℕ} (hn : 0 < n) :
    Tendsto (fun r : ℕ => (1/2 : ℝ) * (minimumScore n r : ℝ)^(((2*r : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (M n)) := by
  exact (moment_formula hn).congr' <| (eventually_gt_atTop 0).mono fun r hr =>
    L_eq_integer_formula n r hr

/-- The explicit least-score construction is eventually an exact supremum optimizer. -/
theorem winner_eventually_optimal {n : ℕ} (hn : 0 < n) :
    ∀ᶠ r in atTop, peak (ofNat (boxFreq (winner n r))) = M n :=
  (eventual_optimal_construction hn).mono (fun r h => h _ (winner_moment n r))

end SinSum.Moments
