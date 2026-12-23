module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! Rational bisection of the largest zero of the Chebyshev polynomial T_N.
This gives executable approximations to every sine on an N-point grid. -/
namespace SinSum.Grid

def pair {R : Type*} [Ring R] (x : R) : ℕ → R × R
  | 0 => (1,x)
  | n+1 => let v := pair x n; (v.2,2*x*v.2-v.1)

def cheb {R : Type*} [Ring R] (n : ℕ) (x : R) := (pair x n).1

private theorem pair_cos (t : ℝ) (n : ℕ) :
    pair (Real.cos t) n = (Real.cos (n*t), Real.cos ((n+1)*t)) := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pair,ih]
    simp only [Nat.cast_succ,Prod.mk.injEq,true_and]
    have he := Real.cos_add_cos (((n:ℝ)+1+1)*t) (n*t)
    rw [show (((n:ℝ)+1+1)*t+n*t)/2=((n:ℝ)+1)*t by ring,
      show (((n:ℝ)+1+1)*t-n*t)/2=t by ring] at he
    linarith only [he]

theorem cheb_cos (n : ℕ) (t : ℝ) : cheb n (Real.cos t) = Real.cos ((n:ℝ)*t) := by
  exact congrArg Prod.fst (pair_cos t n)

private theorem pair_cast (x : ℚ) (n : ℕ) :
    ((pair x n).1:ℝ) = (pair (x:ℝ) n).1 ∧ ((pair x n).2:ℝ) = (pair (x:ℝ) n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih => simp [pair,ih]

theorem cheb_cast (n : ℕ) (x : ℚ) : ((cheb n x:ℚ):ℝ) = cheb n (x:ℝ) := (pair_cast x n).1

def start (N : ℕ) : ℚ := 1-2/(N:ℚ)^2
noncomputable def angle (N : ℕ) : ℝ := Real.pi/(2*N)
noncomputable def root (N : ℕ) : ℝ := Real.cos (angle N)

theorem start_bounds {N : ℕ} (hN : 0 < N) :
    Real.cos (Real.pi/N) ≤ (start N:ℝ) ∧ (start N:ℝ) ≤ root N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hx : Real.pi/(N:ℝ) ≤ Real.pi := (div_le_iff₀ hn).mpr (by nlinarith [Real.pi_pos])
  have h₁ := Real.cos_le_one_sub_mul_cos_sq (x:=Real.pi/N) (by rwa [abs_of_nonneg (by positivity)])
  have h₂ := Real.one_sub_sq_div_two_le_cos (x:=angle N)
  have he : (start N:ℝ)=1-2/(N:ℝ)^2 := by simp [start]
  rw [he]
  constructor
  · refine h₁.trans_eq ?_
    field_simp
  · apply le_trans _ h₂
    unfold angle
    field_simp
    nlinarith only [Real.pi_lt_four,Real.pi_pos,sq_nonneg (4-Real.pi),
      mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0≤4+Real.pi by positivity)]

private theorem sign {N : ℕ} (hN : 0 < N) (x : ℝ) (hx : (start N:ℝ) ≤ x) (hx' : x ≤ 1) :
    cheb N x ≤ 0 ↔ x ≤ root N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hpi : Real.pi/(N:ℝ) ≤ Real.pi := (div_le_iff₀ hn).mpr (by nlinarith [Real.pi_pos])
  have hleft := (start_bounds hN).1.trans hx
  let t := Real.arccos x
  have ht0 : 0 ≤ t := Real.arccos_nonneg _
  have ht : t ≤ Real.pi/N := by
    simpa only [t,Real.arccos_cos (by positivity) hpi] using Real.arccos_le_arccos hleft
  have hcos : Real.cos t = x := Real.cos_arccos ((Real.neg_one_le_cos _).trans hleft) hx'
  have hnt : (N:ℝ)*t ≤ Real.pi := by have he := (le_div_iff₀ hn).mp ht; linarith
  have ha : 0 ≤ angle N := by unfold angle; positivity
  have ha' : angle N ≤ Real.pi := by
    unfold angle
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hn1 Real.pi_pos.le]
  rw [← hcos,cheb_cos,← Real.cos_pi_div_two,root,
    Real.strictAntiOn_cos.le_iff_ge ⟨by positivity,hnt⟩ ⟨Real.pi_div_two_pos.le,by linarith [Real.pi_pos]⟩,
    Real.strictAntiOn_cos.le_iff_ge ⟨ht0,ht.trans hpi⟩ ⟨ha,ha'⟩]
  unfold angle
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith only [h]

def bracket (N : ℕ) : ℕ → ℚ × ℚ
  | 0 => (start N,1)
  | k+1 =>
    let b := bracket N k
    let m := (b.1+b.2)/2
    if cheb N m ≤ 0 then (m,b.2) else (b.1,m)

theorem bracket_bounds {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (start N:ℝ) ≤ ((bracket N k).1:ℝ) ∧ ((bracket N k).1:ℝ) ≤ root N ∧
      root N ≤ ((bracket N k).2:ℝ) ∧ ((bracket N k).2:ℝ) ≤ 1 := by
  induction k with
  | zero => simpa [bracket,root] using And.intro (start_bounds hN).2 (Real.cos_le_one (angle N))
  | succ k ih =>
    let m := ((bracket N k).1+(bracket N k).2)/2
    have hm : (m:ℝ)=(((bracket N k).1:ℝ)+((bracket N k).2:ℝ))/2 := by simp [m]
    obtain ⟨ha,hb,hc,hd⟩ := ih
    have hm₁ : ((bracket N k).1:ℝ) ≤ (m:ℝ) := by linarith only [hm,hb,hc]
    have hm₂ : (m:ℝ) ≤ ((bracket N k).2:ℝ) := by linarith only [hm,hb,hc]
    have hs : cheb N m ≤ 0 ↔ (m:ℝ) ≤ root N := by
      rw [← sign hN _ (ha.trans hm₁) (hm₂.trans hd), ← cheb_cast]
      norm_cast
    change _ ≤ ((if cheb N m ≤ 0 then (m,_) else (_,m)).1:ℝ) ∧ _
    by_cases h : cheb N m ≤ 0
    · simp only [bracket,if_pos h,show ((bracket N k).1+(bracket N k).2)/2=m from rfl]
      exact ⟨ha.trans hm₁,hs.mp h,hc,hd⟩
    · simp only [bracket,if_neg h,show ((bracket N k).1+(bracket N k).2)/2=m from rfl]
      exact ⟨ha,hb,(not_le.mp (mt hs.mpr h)).le,hm₂.trans hd⟩

theorem bracket_width (N k : ℕ) :
    (bracket N k).2-(bracket N k).1 = (1-start N)/2^k := by
  induction k with
  | zero => simp [bracket]
  | succ k ih =>
    simp only [bracket]
    split <;> dsimp only <;> rw [pow_succ,div_mul_eq_div_div,← ih] <;> ring

end SinSum.Grid
