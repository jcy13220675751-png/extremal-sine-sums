module

public import SinSum.OrderedCoefficients
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Rational bisection for a real algebraic number supplied by a monic
minimal polynomial and an isolating interval with opposite endpoint signs. -/
namespace SinSum.OrderedRoot
open scoped BigOperators

structure RootCertificate {d : ℕ} (g : Fin (d+1)→ℚ) (l u : ℚ) (x : ℝ) : Prop where
  degree : (minpoly ℚ x).natDegree=d+1
  root : defining g x=0
  ordered : l≤u
  crosses : (defining g l : ℚ)*defining g u ≤ 0
  unique : ∀ y : ℝ, (l:ℝ)≤y → y≤(u:ℝ) → defining g y=0 → y=x

theorem value_cast {m : ℕ} (a : Fin m→ℚ) (t : ℚ) :
    ((value a t:ℚ):ℝ)=value a (t:ℝ) := by simp [value]

private theorem defining_cast {d : ℕ} (g : Fin (d+1)→ℚ) (t : ℚ) :
    ((defining g t:ℚ):ℝ)=defining g (t:ℝ) := by simp [defining,value_cast]

def box {d : ℕ} (g : Fin (d+1)→ℚ) (l u : ℚ) : ℕ → ℚ×ℚ
  | 0 => (l,u)
  | k+1 =>
    let b := box g l u k
    let m := (b.1+b.2)/2
    if defining g b.1 * defining g m ≤ 0 then (b.1,m) else (m,b.2)

theorem box_width {d : ℕ} (g : Fin (d+1)→ℚ) (l u : ℚ) (k : ℕ) :
    (box g l u k).2 - (box g l u k).1=(u-l)/2^k := by
  induction k with
  | zero => simp [box]
  | succ k ih =>
    simp only [box]
    split <;> dsimp only <;> rw [pow_succ] <;> field_simp at * <;> linarith

private theorem box_inv {d : ℕ} (g : Fin (d+1)→ℚ) (l u : ℚ) (hlu : l≤u)
    (hcross : defining g l * defining g u ≤ 0) (k : ℕ) :
    let b := box g l u k
    l≤b.1 ∧ b.1≤b.2 ∧ b.2≤u ∧ defining g b.1 * defining g b.2 ≤ 0 := by
  induction k with
  | zero => exact ⟨le_rfl,hlu,le_rfl,hcross⟩
  | succ k ih =>
    obtain ⟨ha,hab,hb,hs⟩ := ih
    dsimp only
    simp only [box]
    split
    · rename_i h
      exact ⟨ha,by dsimp; linarith,by dsimp; linarith,h⟩
    · rename_i h
      refine ⟨by dsimp; linarith,by dsimp; linarith,hb,?_⟩
      dsimp only
      exact (mul_nonpos_iff.mpr (by
        rcases mul_pos_iff.mp (lt_of_not_ge h) with h | h <;>
            rcases mul_nonpos_iff.mp hs with hh | hh <;>
            first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩))

theorem box_bounds {d : ℕ} (g : Fin (d+1)→ℚ) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) (k : ℕ) :
    let b := box g l u k
    (l:ℝ)≤(b.1:ℝ) ∧ (b.1:ℝ)≤x ∧ x≤(b.2:ℝ) ∧ (b.2:ℝ)≤(u:ℝ) := by
  let b := box g l u k
  obtain ⟨ha,hab,hb,hs⟩ := box_inv g l u cert.ordered cert.crosses k
  have a : (l:ℝ)≤(b.1:ℝ) := by exact_mod_cast ha
  have ab : (b.1:ℝ)≤(b.2:ℝ) := by exact_mod_cast hab
  have b' : (b.2:ℝ)≤(u:ℝ) := by exact_mod_cast hb
  have he : defining g (b.1:ℝ)*defining g (b.2:ℝ)≤0 := by
    rw [← defining_cast,← defining_cast,← Rat.cast_mul,← Rat.cast_zero]
    exact_mod_cast hs
  have cont : Continuous (fun y : ℝ => defining g y) := by
    simp only [defining,value]
    fun_prop
  have rootExists : ∃ y ∈ Set.Icc (b.1:ℝ) (b.2:ℝ), defining g y=0 := by
    rcases mul_nonpos_iff.mp he with h | h
    · exact intermediate_value_Icc' ab cont.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Icc ab cont.continuousOn ⟨h.1,h.2⟩
  obtain ⟨y,⟨yl,yu⟩,hy⟩ := rootExists
  obtain rfl := cert.unique y (a.trans yl) (yu.trans b') hy
  exact ⟨a,yl,yu,b'⟩

end SinSum.OrderedRoot
