module

public import SinSum.GridNumerics

@[expose] public section

/-! Every real zero of the rational annihilator admits a rational isolator
of the kind consumed by the terminating grid comparison. -/
namespace SinSum.Grid

theorem exists_isolates (p : Polynomial ℚ) (hp : p ≠ 0) (y : ℝ)
    (hy : Polynomial.aeval (Mann.imaginaryValue y) p=0) :
    ∃ l u : ℚ, Isolates p y l u := by
  classical
  let Z : Set ℝ := Mann.imaginaryValue ⁻¹' p.rootSet ℂ
  have inj : Function.Injective Mann.imaginaryValue := by
    intro a b he
    exact Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) he)
  have hZ : Z.Finite := by
    apply Set.Finite.preimage inj.injOn
    rw [Polynomial.rootSet_def]
    exact Finset.finite_toSet _
  have root (s : ℝ) : s ∈ Z ↔ Polynomial.aeval (Mann.imaginaryValue s) p=0 :=
    Polynomial.mem_rootSet_of_ne hp
  let U := (Z \ {y})ᶜ
  have hU : IsOpen U := (hZ.diff (t:={y})).isClosed.isOpen_compl
  have hyU : y ∈ U := by simp [U]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU y hyU
  obtain ⟨l,hl,ly⟩ := exists_rat_btwn (show y-ε<y by linarith)
  obtain ⟨u,uy,hu⟩ := exists_rat_btwn (show y<y+ε by linarith)
  have unique {s : ℝ} (ha : (l:ℝ) ≤ s) (hb : s ≤ (u:ℝ))
      (hs : Polynomial.aeval (Mann.imaginaryValue s) p=0) : s=y := by
    by_contra h
    have hm : s ∈ Metric.ball y ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    exact (hball hm) ⟨(root s).mpr hs,h⟩
  have lu := ly.trans uy
  refine ⟨l,u,⟨by exact_mod_cast lu,?_,?_,?_⟩⟩
  · intro hs
    exact ly.ne (unique le_rfl lu.le hs)
  · intro hs
    exact uy.ne' (unique lu.le le_rfl hs)
  · intro s hs
    constructor
    · rintro ⟨ha,hb⟩
      exact unique ha.le hb.le hs
    · rintro rfl
      exact ⟨ly,uy⟩

end SinSum.Grid
