module

public import SinSum.RootSign
public import Mathlib.FieldTheory.Minpoly.MinpolyDiv
public import Mathlib.Topology.Instances.Rat

@[expose] public section

/-! Existence of exact rational data for every real algebraic coefficient field. -/
open Polynomial
open scoped BigOperators Polynomial
namespace SinSum.OrderedRoot

theorem exists_rootCertificate (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ (d : ℕ) (g : Fin (d+1)→ℚ) (l u : ℚ), RootCertificate g l u x := by
  classical
  have hi : IsIntegral ℚ x := hx.isIntegral
  let p := minpoly ℚ x
  let d := p.natDegree-1
  have hp : p.natDegree=d+1 := by
    have h := minpoly.natDegree_pos hi
    change 0<p.natDegree at h
    dsimp only [d]
    omega
  let g (i : Fin (d+1)) := p.coeff i.val
  have rep (y : ℝ) : defining g y = aeval y p := by
    have e := congrArg (aeval y) p.as_sum_range_C_mul_X_pow
    rw [Finset.sum_range_succ] at e
    simp only [map_add,map_sum,map_mul,aeval_C,aeval_X_pow,coeff_natDegree] at e
    have hmon : p.leadingCoeff=1 := (minpoly.monic hi).leadingCoeff
    rw [hmon,map_one,one_mul,hp] at e
    change y^(d+1)+(∑ i : Fin (d+1),(p.coeff i.val:ℝ)*y^i.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (p.coeff i:ℝ)*y^i) (d+1)]
    rw [add_comm (y^(d+1))]
    exact e.symm
  let q := minpolyDiv ℚ x
  have hq : q.eval x≠0 := by
    rw [show q.eval x=aeval x p.derivative from eval_minpolyDiv_self]
    exact (PerfectField.separable_of_irreducible (minpoly.irreducible hi)).aeval_derivative_ne_zero
      (minpoly.aeval ℚ x)
  have factor (y : ℝ) : defining g y=q.eval y*(y-x) := by
    rw [rep,aeval_def,← eval_map,← minpolyDiv_spec]
    simp [q]
  let U := {t : ℝ | 0<q.eval x*q.eval t}
  have hopen : IsOpen U := isOpen_lt continuous_const (continuous_const.mul q.continuous)
  have hmem : x∈U := mul_self_pos.mpr hq
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen x hmem
  obtain ⟨l,hl,lx⟩ := exists_rat_btwn (show x-ε<x by linarith)
  obtain ⟨u,xu,hu⟩ := exists_rat_btwn (show x<x+ε by linarith)
  have lu := lx.trans xu
  have pos {y : ℝ} (ha : (l:ℝ)≤y) (hb : y≤(u:ℝ)) : 0<q.eval x*q.eval y := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have poslu : 0<q.eval (l:ℝ)*q.eval (u:ℝ) := by
    rcases mul_pos_iff.mp (pos le_rfl lu.le) with h | h <;>
      rcases mul_pos_iff.mp (pos lu.le le_rfl) with h' | h' <;>
      first | exact mul_pos h.2 h'.2 | exact mul_pos_of_neg_of_neg h.2 h'.2 | linarith
  refine ⟨d,g,l,u,⟨hp,by rw [rep]; exact minpoly.aeval _ _,by exact_mod_cast lu.le,?_,?_⟩⟩
  · have hv : defining g (l:ℝ)*defining g (u:ℝ) ≤ 0 := by
      rw [factor,factor,show q.eval (l:ℝ)*((l:ℝ)-x)*(q.eval (u:ℝ)*((u:ℝ)-x)) =
        (q.eval (l:ℝ)*q.eval (u:ℝ))*(((l:ℝ)-x)*((u:ℝ)-x)) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos poslu.le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lx.le) (sub_nonneg.mpr xu.le))
    have cast (v : ℚ) : ((defining g v:ℚ):ℝ)=defining g (v:ℝ) := by simp [defining,value_cast]
    rw [← cast,← cast] at hv
    exact_mod_cast hv
  · intro y ha hb hy
    rw [factor] at hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (right_ne_zero_of_mul (pos ha hb).ne'))

end SinSum.OrderedRoot
