import SinSum.IsolateRoot

/-! Exact comparison (including equality) of isolated algebraic numbers from rational enclosures. -/
open scoped Polynomial Topology
open Polynomial Set Filter
namespace SinSum.RootInterval
open Mann Coeffs

noncomputable def orderValue (x y : ℝ) : Ordering := if x<y then .lt else if y<x then .gt else .eq

private def verdict (I X Y : ℚ × ℚ) : Option Ordering :=
  if X.2<Y.1 then some .lt else if Y.2<X.1 then some .gt
  else if I.1<Y.1 ∧ Y.2<I.2 then some .eq else none

private theorem eventually_verdict (I : ℚ×ℚ) (X Y : ℕ → ℚ×ℚ) {x y : ℝ}
    (hx : Approximates X x) (hy : Approximates Y y) (hI : (I.1:ℝ)<x ∧ x<(I.2:ℝ)) :
    ∃ k,(verdict I (X k) (Y k)).isSome := by
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨k,hk⟩ := (hx.right.eventually_lt hy.left h).exists
    have hh : (X k).2<(Y k).1 := by exact_mod_cast hk
    exact ⟨k,by simp [verdict,hh]⟩
  · obtain ⟨k,hl,hu⟩ := ((hy.left.eventually (Ioi_mem_nhds hI.1)).and (hy.right.eventually (Iio_mem_nhds hI.2))).exists
    have h' : I.1<(Y k).1 ∧ (Y k).2<I.2 := by exact_mod_cast (And.intro hl hu)
    refine ⟨k,?_⟩; unfold verdict; split_ifs <;> simp_all
  · obtain ⟨k,hk⟩ := (hy.right.eventually_lt hx.left h).exists
    have hh : (Y k).2<(X k).1 := by exact_mod_cast hk
    refine ⟨k,?_⟩; unfold verdict; split_ifs <;> simp_all

private theorem verdict_spec (I : ℚ×ℚ) {X Y : ℚ×ℚ} {x y : ℝ}
    (hx : (X.1:ℝ)<x ∧ x<(X.2:ℝ)) (hy : (Y.1:ℝ)<y ∧ y<(Y.2:ℝ))
    (inside : (I.1:ℝ)≤y → y≤(I.2:ℝ) → y=x) (hh : (verdict I X Y).isSome) :
    (verdict I X Y).getD .eq = orderValue x y := by
  unfold verdict at *
  split_ifs at * with h1 h2 h3
  · exact (if_pos (hx.2.trans ((by exact_mod_cast h1 : (X.2:ℝ)<(Y.1:ℝ)).trans hy.1))).symm
  · have hgt := hy.2.trans ((by exact_mod_cast h2 : (Y.2:ℝ)<(X.1:ℝ)).trans hx.1)
    simp [orderValue,hgt,hgt.not_gt]
  · have hpr : (I.1:ℝ)<(Y.1:ℝ) ∧ (Y.2:ℝ)<(I.2:ℝ) := by exact_mod_cast h3
    rw [inside (hpr.1.trans hy.1).le (hy.2.trans hpr.2).le]; simp [orderValue]
  · contradiction

def compareIsolated (I : ℚ×ℚ) (X Y : ℕ → ℚ×ℚ) (halts : ∃ k,(verdict I (X k) (Y k)).isSome) : Ordering :=
  let k := Nat.find halts
  (verdict I (X k) (Y k)).getD .eq

def compareRoots (p q : List ℚ) (X Y : ℕ → ℚ×ℚ) (hp : coefficientPolynomial p≠0) (hq : coefficientPolynomial q≠0)
    (hx : ∃ x : ℝ, Approximates X x ∧ aeval x (coefficientPolynomial p)=0)
    (hy : ∃ y : ℝ, Approximates Y y ∧ aeval y (coefficientPolynomial q)=0) : Ordering :=
  let t := Coeffs.mul p q
  have nz : coefficientPolynomial t≠0 := by rw [mul_spec]; exact mul_ne_zero hp hq
  have vt : ∃ x : ℝ, Approximates X x ∧ aeval x (coefficientPolynomial t)=0 := by
    obtain ⟨x,hw,he⟩ := hx; exact ⟨x,hw,by rw [mul_spec,map_mul,he,zero_mul]⟩
  let I := isolate t X nz vt
  compareIsolated I X Y (by
    obtain ⟨x,hw,he⟩ := vt; obtain ⟨y,hY,_⟩ := hy
    obtain ⟨hl,hu,_⟩ := isolate_spec t X nz ⟨x,hw,he⟩ hw he
    exact eventually_verdict I X Y hw hY ⟨hl,hu⟩)

theorem compareRoots_spec (p q : List ℚ) (X Y : ℕ → ℚ×ℚ) (hp : coefficientPolynomial p≠0) (hq : coefficientPolynomial q≠0)
    {x y : ℝ} (hx : Approximates X x) (hy : Approximates Y y)
    (ep : aeval x (coefficientPolynomial p)=0) (eq : aeval y (coefficientPolynomial q)=0) :
    compareRoots p q X Y hp hq ⟨x,hx,ep⟩ ⟨y,hy,eq⟩ = orderValue x y := by
  let t := Coeffs.mul p q
  have nz : coefficientPolynomial t≠0 := by rw [mul_spec]; exact mul_ne_zero hp hq
  have ex : aeval x (coefficientPolynomial t)=0 := by rw [mul_spec,map_mul,ep,zero_mul]
  have ey : aeval y (coefficientPolynomial t)=0 := by rw [mul_spec,map_mul,eq,mul_zero]
  let I := isolate t X nz ⟨x,hx,ex⟩
  obtain ⟨hl,hu,huni⟩ := isolate_spec t X nz ⟨x,hx,ex⟩ hx ex
  have h := eventually_verdict I X Y hx hy ⟨hl,hu⟩
  let k := Nat.find h
  exact verdict_spec I (hx.bounds k) (hy.bounds k) (fun lo hi => huni y ⟨lo,hi⟩ ey) (Nat.find_spec h)

end SinSum.RootInterval
