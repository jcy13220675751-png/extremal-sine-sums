module

public import SinSum.SmallAnswers
public import SinSum.SymbolicSolution
public import SinSum.Two
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

section

open scoped BigOperators

/-- The first four optima and all equality cases. For three and four terms,
the thresholds 2 and 12/5 already single out the extremizers. The rational
bounds locate the last two values to within one trillionth. -/
theorem SinSum.first_four_cases :
    let peak (n : ℕ) (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m (n : ℕ) := sInf (peak n '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let ray (n : ℕ) (a b : Fin n → ℝ) :=
      ∃ (σ : Equiv.Perm (Fin n)) (c : ℝ), 0 < c ∧ a ∘ σ = fun i => c * b i
    m 1 = 1 ∧ (∀ a : Fin 1 → ℝ, (∀ i, 0 < a i) → peak 1 a = 1) ∧
    m 2 = 8 / (3 * Real.sqrt 3) ∧
    (∀ a : Fin 2 → ℝ, (∀ i, 0 < a i) →
      (peak 2 a = m 2 ↔ a 1 = 3 * a 0 ∨ a 0 = 3 * a 1)) ∧
    m 3 = peak 3 ![1, 3, 7] ∧
    (1947116658104 / 10^12 < m 3 ∧ m 3 < 1947116658105 / 10^12) ∧
    (∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      (peak 3 a = m 3 ↔ ray 3 a ![1, 3, 7]) ∧ (peak 3 a ≤ 2 ↔ ray 3 a ![1, 3, 7])) ∧
    m 4 = peak 4 ![1, 3, 7, 17] ∧
    (2392265784414 / 10^12 < m 4 ∧ m 4 < 2392265784415 / 10^12) ∧
    ∀ a : Fin 4 → ℝ, (∀ i, 0 < a i) →
      (peak 4 a = m 4 ↔ ray 4 a ![1, 3, 7, 17]) ∧
      (peak 4 a ≤ 12 / 5 ↔ ray 4 a ![1, 3, 7, 17]) := by
  exact ⟨SinSum.M_one, fun a ha => SinSum.peak_one (a := a) ha,
    SinSum.M_two, fun a ha => SinSum.peak_eq_M_two_iff (a := a) ha,
    SinSum.M_three, SinSum.M_three_decimal,
    fun a ha => ⟨SinSum.peak_eq_M_three_iff (a := a) ha, SinSum.three_sublevel_iff (a := a) ha⟩,
    SinSum.M_four, SinSum.M_four_decimal,
    fun a ha => ⟨SinSum.peak_eq_M_four_iff (a := a) ha, SinSum.four_sublevel_iff (a := a) ha⟩⟩

/-- Exact expressions for the last two winning peaks in terms of critical
points. Each critical point is specified by a polynomial and an isolating interval. -/
theorem SinSum.critical_point_values :
    let peak (n : ℕ) (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m (n : ℕ) := sInf (peak n '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let Q₃ (y : ℝ) := 11 - 60*y + 112*y^2 - 64*y^3
    let Q₄ (y : ℝ) := 28 - 876*y + 11536*y^2 - 71872*y^3 + 239360*y^4
      - 452608*y^5 + 487424*y^6 - 278528*y^7 + 65536*y^8
    let R₃ (y : ℝ) := 11 - 180*y + 560*y^2 - 448*y^3
    let R₄ (y : ℝ) := 28 - 2628*y + 57680*y^2 - 503104*y^3 + 2154240*y^4
      - 4978688*y^5 + 6336512*y^6 - 4177920*y^7 + 1114112*y^8
    let I₃ := Set.Ioo ((79542620:ℝ) / 1000000000) (79542621 / 1000000000)
    let I₄ := Set.Ioo ((856782401:ℝ) / 1000000000) (856782402 / 1000000000)
    (∃ y ∈ I₃, R₃ y = 0 ∧ (∀ z ∈ I₃, R₃ z = 0 → z = y) ∧ m 3 = Real.sqrt y * Q₃ y) ∧
    (∃ y ∈ I₄, R₄ y = 0 ∧ (∀ z ∈ I₄, R₄ z = 0 → z = y) ∧ m 4 = Real.sqrt y * Q₄ y) := by
  intro _ m Q₃ Q₄ R₃ R₄ I₃ I₄
  constructor
  · obtain ⟨y, hy, hr, hu, he⟩ := SinSum.M_three_exact
    refine ⟨y, hy, hr, hu, ?_⟩
    have hy0 : 0 ≤ y := by linarith [hy.1]
    change SinSum.M 3 = _
    rw [he, SinSum.Certificates.valueThree, Real.sq_sqrt hy0]
    unfold SinSum.Certificates.qThreePos SinSum.Certificates.qThreeNeg Q₃
    ring
  · obtain ⟨y, hy, hr, hu, he⟩ := SinSum.M_four_exact
    refine ⟨y, hy, hr, hu, ?_⟩
    have hy0 : 0 ≤ y := by linarith [hy.1]
    change SinSum.M 4 = _
    rw [he, SinSum.Certificates.valueFour, Real.sq_sqrt hy0]
    unfold SinSum.Certificates.qFourPos SinSum.Certificates.qFourNeg Q₄
    ring

/-- Explicit polynomials of degrees six and sixteen. In each stated closed
interval the optimum is the only real zero, and is in the interior. -/
theorem SinSum.isolating_polynomials :
    let peak (n : ℕ) (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m (n : ℕ) := sInf (peak n '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let F₃ (x : ℝ) := 823543*x^6 - 5848836*x^4 + 11016808*x^2 - 2576816
    let F₄ (x : ℝ) := 827240261886336764177*x^16 - 18797532179264960312631*x^14
      + 171151201628172548121760*x^12 - 796643241882085317422455*x^10
      + 2008504494618148754516718*x^8 - 2700967622094738527621951*x^6
      + 1832893354622988003234654*x^4 - 559009780085694485526933*x^2 + 57478996346898155904448
    let l₃ : ℝ := 1947116658104 / 10^12
    let u₃ : ℝ := 1947116658105 / 10^12
    let l₄ : ℝ := 2392265784414 / 10^12
    let u₄ : ℝ := 2392265784415 / 10^12
    (l₃ < m 3 ∧ m 3 < u₃) ∧ F₃ (m 3) = 0 ∧
    (∀ x ∈ Set.Icc l₃ u₃, F₃ x = 0 → x = m 3) ∧
    (l₄ < m 4 ∧ m 4 < u₄) ∧ F₄ (m 4) = 0 ∧
    (∀ x ∈ Set.Icc l₄ u₄, F₄ x = 0 → x = m 4) := by
  intro _ m F₃ F₄ l₃ u₃ l₄ u₄
  have ev₃ (x : ℝ) :
      Polynomial.aeval x (SinSum.Mann.coefficientPolynomial SinSum.SmallRootIdentities.hThree) =
        F₃ x := by
    simp [SinSum.Mann.coefficientPolynomial, SinSum.SmallRootIdentities.hThree, F₃]
    ring
  have ev₄ (x : ℝ) :
      Polynomial.aeval x (SinSum.Mann.coefficientPolynomial SinSum.SmallRootIdentities.hFour) =
        F₄ x := by
    simp [SinSum.Mann.coefficientPolynomial, SinSum.SmallRootIdentities.hFour, F₄]
    ring
  refine ⟨SinSum.M_three_decimal, ?_, ?_, SinSum.M_four_decimal, ?_, ?_⟩
  · rw [← ev₃]
    exact SinSum.SmallRootIdentities.hThree_root
  · intro x hx hz
    have uniq :
        ∀ z : ℝ, ((1947116658104 / 10^12 : ℚ) : ℝ) ≤ z → z ≤ ((1947116658105 / 10^12 : ℚ) : ℝ) →
          Polynomial.aeval z (SinSum.Mann.coefficientPolynomial SinSum.SmallRootIdentities.hThree) =
            0 → z = SinSum.M 3 :=
      SinSum.SymbolicSolution.answerThree_correct.1.2.2.2.2.2.2
    push_cast at uniq
    exact uniq x hx.1 hx.2 ((ev₃ x).trans hz)
  · rw [← ev₄]
    exact SinSum.SmallRootIdentities.hFour_root
  · intro x hx hz
    have uniq :
        ∀ z : ℝ, ((2392265784414 / 10^12 : ℚ) : ℝ) ≤ z → z ≤ ((2392265784415 / 10^12 : ℚ) : ℝ) →
          Polynomial.aeval z (SinSum.Mann.coefficientPolynomial SinSum.SmallRootIdentities.hFour) =
            0 → z = SinSum.M 4 :=
      SinSum.SymbolicSolution.answerFour_correct.1.2.2.2.2.2.2
    push_cast at uniq
    exact uniq x hx.1 hx.2 ((ev₄ x).trans hz)

end

section

open scoped BigOperators
open SinSum

/-- The solver in the manuscript uses explicit branches through dimension four. -/
def SinSum.paper_solver (n : ℕ) (hn : 0 < n) :
    (Fin n → ℕ) × List ℚ × ℚ × ℚ × List (List (Fin n → ℤ)) :=
  let s := SymbolicSolution.solve n hn
  (s.optimum.frequencies, s.optimum.coefficients, s.optimum.lower, s.optimum.upper, s.equations)

theorem SinSum.paper_solver_correct (n : ℕ) (hn : 0 < n) :
    let A (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m := sInf (A '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let out := SinSum.paper_solver n hn
    let p : Polynomial ℚ := out.2.1.foldr (fun a f => Polynomial.C a + Polynomial.X * f) 0
    let l := out.2.2.1
    let u := out.2.2.2.1
    (∀ i, 0 < out.1 i) ∧ A (fun i => (out.1 i : ℝ)) = m ∧
    p ≠ 0 ∧ (l : ℝ) < m ∧ m < (u : ℝ) ∧ Polynomial.aeval m p = 0 ∧
    (∀ z : ℝ, (l : ℝ) ≤ z → z ≤ (u : ℝ) → Polynomial.aeval z p = 0 → z = m) ∧
    ∀ a : Fin n → ℝ, (∀ i, 0 < a i) →
      (A a = m ↔ ∃ R ∈ out.2.2.2.2, ∀ h ∈ R, ∑ i, (h i : ℝ) * a i = 0) := by
  have poly (cs : List ℚ) : cs.foldr (fun a f => Polynomial.C a + Polynomial.X * f)
      (0 : Polynomial ℚ) = Mann.coefficientPolynomial cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.foldr_cons, ih]; rfl
  intro A m out p l u
  unfold p
  rw [poly]
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩,h₈⟩ := SymbolicSolution.solve_correct n hn
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem SinSum.paper_solver_counts :
    (SinSum.paper_solver 1 (by decide)).2.2.2.2.length = 1 ∧
    (SinSum.paper_solver 2 (by decide)).2.2.2.2.length = 2 ∧
    (SinSum.paper_solver 3 (by decide)).2.2.2.2.length = 6 ∧
    (SinSum.paper_solver 4 (by decide)).2.2.2.2.length = 24 := by
  decide +kernel

end

section

open scoped BigOperators
open LaurentPolynomial

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace SinSum.TwoFilter

/- For P = (X^a + X^b)(1 - X^(-a-b)), the jth term of the first
binomial expansion contributes to the constant coefficient of P^n
at most once. The quotient and remainder below find that term. -/
private def binom (n j : ℕ) : ℕ :=
  n.factorial / (j.factorial * (n-j).factorial)

private def entry (n a b j : ℕ) : ℤ :=
  let m := a*j + b*(n-j)
  if m % (a+b) = 0 then
    let k := m / (a+b)
    (-1:ℤ)^k * (binom n j : ℤ) * (binom n k : ℤ)
  else 0

private def acc (n a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => acc n a b j + entry n a b j

private def value (r a b : ℕ) := (-1:ℤ)^r * acc (2*r) a b (2*r+1)

private def upto (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => upto p j && p (j+1)

private def checkPair (r a b : ℕ) : Bool :=
  if r = 33 then
    if b = 3*a then decide (value r a b = value r 1 3)
    else decide (((2*r+1:ℕ):ℤ)^2 * value r 1 3 < value r a b)
  else decide (value r 1 2 ≤ ((2*r+1:ℕ):ℤ)^2 * value r a b)

/- Only coprime pairs a ≤ b with a+b ≤ 2r require a computation.
The extra comparison in check handles all other primitive pairs. -/
private def checkRow (r a : ℕ) : Bool :=
  upto (fun t => if a.gcd (a+t-1) = 1 then checkPair r a (a+t-1) else true) (2*r-2*a+1)

private def check (r : ℕ) : Bool :=
  upto (checkRow r) r &&
  if r = 33 then decide (((2*r+1:ℕ):ℤ)^2 * value r 1 3 < (binom (2*r) r : ℤ)^2)
  else decide (value r 1 2 ≤ ((2*r+1:ℕ):ℤ)^2 * (binom (2*r) r : ℤ)^2)

private theorem acc_sum (n a b N : ℕ) :
    acc n a b N = ∑ j ∈ Finset.range N, entry n a b j := by
  induction N with
  | zero => simp [acc]
  | succ j ih => rw [acc, ih, Finset.sum_range_succ]

private noncomputable def poly (a b : ℕ) : LaurentPolynomial ℤ :=
  (T (a:ℤ) - T (-(a:ℤ))) + (T (b:ℤ) - T (-(b:ℤ)))

private theorem poly_factor (a b : ℕ) : poly a b =
    (T (a:ℤ) + T (b:ℤ)) * (-T (-((a+b:ℕ):ℤ)) + 1) := by
  unfold poly
  rw [mul_add, mul_one, mul_neg, add_mul, ← T_add, ← T_add,
    show (a:ℤ) + -((a+b:ℕ):ℤ) = -(b:ℤ) by omega,
    show (b:ℤ) + -((a+b:ℕ):ℤ) = -(a:ℤ) by omega]
  ring

private noncomputable def ev : LaurentPolynomial ℤ →+ ℤ :=
  (FunLike.evalAddMonoidHom (ℤ →₀ ℤ) 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem ev_term (n a b j k : ℕ) :
    ev (T (a:ℤ)^j * T (b:ℤ)^(n-j) * (n.choose j : LaurentPolynomial ℤ) *
      ((-T (-((a+b:ℕ):ℤ)))^k * 1^(n-k) * (n.choose k : LaurentPolynomial ℤ))) =
    (if a*j + b*(n-j) = (a+b)*k then
      (-1:ℤ)^k * (n.choose j : ℤ) * (n.choose k : ℤ) else 0) := by
  let m := a*j + b*(n-j)
  let d := (a+b)*k
  have h : T (a:ℤ)^j * T (b:ℤ)^(n-j) * (n.choose j : LaurentPolynomial ℤ) *
      ((-T (-((a+b:ℕ):ℤ)))^k * 1^(n-k) * (n.choose k : LaurentPolynomial ℤ)) =
      ((-1:ℤ)^k * (n.choose j : ℤ) * (n.choose k : ℤ)) •
        (T ((m:ℤ) - (d:ℤ)) : LaurentPolynomial ℤ) := by
    rw [neg_pow, T_pow, T_pow, T_pow, zsmul_eq_mul, T_sub,
      show (m:ℤ) = j*(a:ℤ) + ((n-j:ℕ):ℤ)*b by unfold m; push_cast; ring, T_add,
      show -(d:ℤ) = (k:ℤ)*-((a+b:ℕ):ℤ) by unfold d; push_cast; ring]
    push_cast
    ring
  rw [h, map_zsmul, zsmul_eq_mul]
  change _ * (T ((m:ℤ) - (d:ℤ)) : LaurentPolynomial ℤ).coeff 0 = _
  simp only [T_apply, eq_comm (a := (0:ℤ)), sub_eq_zero, Int.natCast_inj]
  simp [mul_ite, m, d]

private theorem row_eq (n a b j : ℕ) (ha : 0 < a) (hj : j ≤ n) :
    (∑ k ∈ Finset.range (n+1),
      if a*j + b*(n-j) = (a+b)*k then
        (-1:ℤ)^k * (n.choose j : ℤ) * (n.choose k : ℤ) else 0) = entry n a b j := by
  let m := a*j + b*(n-j)
  have hd : 0 < a+b := by omega
  unfold entry
  dsimp only
  simp only [← Nat.dvd_iff_mod_eq_zero]
  by_cases hm : a+b ∣ m
  · have hkn : m/(a+b) ≤ n := by
      apply Nat.div_le_of_le_mul
      unfold m
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left a hj)
        (Nat.mul_le_mul_left b (Nat.sub_le n j))
    rw [ite_eq_left hm, Finset.sum_eq_single_of_mem (m/(a+b)) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left (Nat.mul_div_cancel' hm).symm,
        Nat.choose_eq_factorial_div_factorial hj, Nat.choose_eq_factorial_div_factorial hkn]
      rfl
    · intro k _ hk
      apply ite_eq_right
      intro h
      apply hk
      exact Nat.eq_of_mul_eq_mul_left hd (h.symm.trans (Nat.mul_div_cancel' hm).symm)
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun h => hm ⟨k, h⟩)

private theorem value_eq (r a b : ℕ) (ha : 0 < a) :
    value r a b = (-1:ℤ)^r * (poly a b ^ (2*r)).coeff 0 := by
  unfold value
  rw [acc_sum]
  congr 1
  symm
  change ev (poly a b ^ (2*r)) = _
  rw [poly_factor, mul_pow, add_pow, add_pow, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum, map_sum]
  simp_rw [ev_term]
  exact row_eq _ _ _ _ ha (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

private theorem value_swap (r a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    value r b a = value r a b := by
  rw [value_eq _ _ _ hb, value_eq _ _ _ ha]
  unfold poly
  rw [add_comm (T (b:ℤ) - T (-(b:ℤ)) : LaurentPolynomial ℤ)]

private theorem value_scale (r a b d : ℕ) (hd : 0 < d) :
    value r (d*a) (d*b) = value r a b := by
  unfold value
  rw [acc_sum, acc_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [entry, ← Nat.dvd_iff_mod_eq_zero, mul_assoc, ← mul_add,
    Nat.mul_dvd_mul_iff_left hd, Nat.mul_div_mul_left _ _ hd]

/- Coprimality forces a+b to divide 2|j-r| whenever entry is nonzero.
If the sum exceeds 2r, only the central binomial term remains. -/
private theorem center_only (r a b : ℕ) (hc : a.Coprime b) (hs : 2*r < a+b) :
    value r a b = (binom (2*r) r : ℤ)^2 := by
  have hd : 0 < a+b := by omega
  unfold value
  rw [acc_sum, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
  · simp only [entry, show 2*r-r = r by omega, ← add_mul, ← Nat.dvd_iff_mod_eq_zero,
      Nat.dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left r hd]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, sq]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    simp only [entry, ← Nat.dvd_iff_mod_eq_zero]
    apply ite_eq_right
    intro hm
    rcases Nat.lt_or_gt_of_ne hne with hlt|hgt
    · have he : a*j + b*(2*r-j) = (a+b)*j + b*(2*(r-j)) := by
        rw [show 2*r-j = j+2*(r-j) by omega]
        ring
      rw [he, ← Nat.dvd_add_iff_right (Nat.dvd_mul_right (a+b) j)] at hm
      have hdiv := (Nat.coprime_add_self_left.mpr hc).dvd_of_dvd_mul_left hm
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    · have he : a*j + b*(2*r-j) = (a+b)*(2*r-j) + a*(2*(j-r)) := by
        conv_lhs => lhs; rhs; rw [show j = (2*r-j)+2*(j-r) by omega]
        ring
      rw [he, ← Nat.dvd_add_iff_right (Nat.dvd_mul_right (a+b) (2*r-j))] at hm
      have hdiv := (Nat.coprime_self_add_left.mpr hc.symm).dvd_of_dvd_mul_left hm
      have := Nat.le_of_dvd (by omega) hdiv
      omega

private theorem upto_iff (p : ℕ → Bool) (n : ℕ) :
    upto p n = true ↔ ∀ j, 0 < j → j ≤ n → p j = true := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    rw [upto, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,h'⟩ j hj hj'
      by_cases he : j = n + 1
      · exact he.symm ▸ h'
      · exact h j hj (by omega)
    · exact fun h => ⟨fun j hj hj' => h j hj (by omega), h _ (by omega) (by omega)⟩

private def good (r a b : ℕ) : Prop :=
  if r = 33 then b = 3*a ∨ a = 3*b ∨ ((2*r+1:ℕ):ℤ)^2 * value r 1 3 < value r a b
  else value r 1 2 ≤ ((2*r+1:ℕ):ℤ)^2 * value r a b

private theorem small (r a b : ℕ) (h : check r = true)
    (hc : a.Coprime b) (ha : 0 < a) (hab : a ≤ b) (hs : a+b ≤ 2*r) : good r a b := by
  rw [check, Bool.and_eq_true] at h
  have hrow := (upto_iff _ _).mp h.1 a ha (by omega)
  have hpair := (upto_iff _ _).mp hrow (b-a+1) (by omega) (by omega)
  change (if a.gcd (a+(b-a+1)-1) = 1 then checkPair r a (a+(b-a+1)-1) else true) = true at hpair
  rw [show a+(b-a+1)-1 = b by omega, ite_eq_left hc] at hpair
  by_cases hr : r = 33
  · rw [good, ite_eq_left hr]
    by_cases he : b = 3*a
    · exact Or.inl he
    · rw [checkPair, ite_eq_left hr, ite_eq_right he] at hpair
      exact Or.inr (Or.inr (of_decide_eq_true hpair))
  · rw [checkPair, ite_eq_right hr] at hpair
    rw [good, ite_eq_right hr]
    exact of_decide_eq_true hpair

private theorem sorted (r a b : ℕ) (h : check r = true)
    (ha : 0 < a) (hab : a ≤ b) : good r a b := by
  let d := a.gcd b
  let p := a / d
  let q := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hp : d*p = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hq : d*q = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hval : value r a b = value r p q := by
    rw [← value_scale r p q d hd, hp, hq]
  have hg : good r p q := by
    by_cases hs : p+q ≤ 2*r
    · have hp' : 0 < p := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hp; omega)
      exact small _ _ _ h (Nat.coprime_div_gcd_div_gcd hd) hp' (Nat.div_le_div_right hab) hs
    · rw [check, Bool.and_eq_true] at h
      have hcen := h.2
      rw [good, center_only r p q (Nat.coprime_div_gcd_div_gcd hd) (by omega)]
      by_cases hr : r = 33
      · rw [ite_eq_left hr]
        rw [ite_eq_left hr] at hcen
        exact Or.inr (Or.inr (of_decide_eq_true hcen))
      · rw [ite_eq_right hr]
        rw [ite_eq_right hr] at hcen
        exact of_decide_eq_true hcen
  unfold good at hg ⊢
  rw [hval]
  by_cases hr : r = 33
  case neg => rw [ite_eq_right hr] at hg ⊢; exact hg
  rw [ite_eq_left hr] at hg ⊢
  rcases hg with he|he|he
  · exact Or.inl (by rw [← hq, he, mul_left_comm, hp])
  · exact Or.inr (Or.inl (by rw [← hp, he, mul_left_comm, hq]))
  · exact Or.inr (Or.inr he)

private theorem bound (r a b : ℕ) (h : check r = true)
    (ha : 0 < a) (hb : 0 < b) : good r a b := by
  rcases le_total a b with hab|hba
  · exact sorted r a b h ha hab
  · have hg := sorted r b a h hb hba
    unfold good at hg ⊢
    rw [value_swap r a b ha hb] at hg
    by_cases hr : r = 33
    · rw [ite_eq_left hr] at hg ⊢
      exact hg.elim (fun h' => Or.inr (Or.inl h')) <|
        Or.imp_right Or.inr
    · rw [ite_eq_right hr] at hg ⊢
      exact hg

private def box (r a b : ℕ) : Prop := 0 < a ∧ a ≤ 4*r ∧ 0 < b ∧ b ≤ 4*r

private noncomputable def score (r a b : ℕ) : ℤ :=
  (-1:ℤ)^r * (poly a b ^ (2*r)).coeff 0

private def keep (r a b : ℕ) : Prop :=
  box r a b ∧ ∀ c d, box r c d → score r a b ≤ ((2*r+1:ℕ):ℤ)^2 * score r c d

private theorem at2 :
    ∀ a b, box 2 a b →
      28 ≤ score 2 a b ∧ (score 2 a b = 28 ↔ a = 3*b ∨ b = 3*a) ∧ keep 2 a b := by
  have h : upto (fun a => upto (fun b => decide (28 ≤ value 2 a b ∧
      (value 2 a b = 28 ↔ a = 3*b ∨ b = 3*a) ∧ value 2 a b ≤ 700)) 8) 8 = true := by
    decide +kernel
  have calc2 (a b : ℕ) (hb : box 2 a b) :
      28 ≤ score 2 a b ∧ (score 2 a b = 28 ↔ a = 3*b ∨ b = 3*a) ∧ score 2 a b ≤ 700 := by
    unfold score
    rw [← value_eq 2 a b hb.1]
    have row := (upto_iff _ _).mp h a hb.1 hb.2.1
    exact of_decide_eq_true ((upto_iff _ _).mp row b hb.2.2.1 hb.2.2.2)
  intro a b hbox
  obtain ⟨h₁,h₂,h₃⟩ := calc2 a b hbox
  refine ⟨h₁, h₂, hbox, ?_⟩
  intro c d hc
  refine h₃.trans ?_
  exact mul_le_mul_of_nonneg_left (calc2 c d hc).1 (show (0:ℤ) ≤ ((2*2+1:ℕ):ℤ)^2 by decide)

private theorem retained_earlier (r : ℕ) (hr : 0 < r) (hr' : r ≤ 32)
    (h : check r = true) : keep r 1 2 := by
  refine ⟨by unfold box; omega, ?_⟩
  intro c d hcd
  have hg := bound r c d h hcd.1 hcd.2.2.1
  rw [good, ite_eq_right (show r ≠ 33 by omega)] at hg
  unfold score
  rw [← value_eq _ _ _ (by decide : 0 < 1), ← value_eq _ _ _ hcd.1]
  exact hg

private theorem retained33 (h : check 33 = true) (a b : ℕ) :
    keep 33 a b ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 44 ∧ ((a=m ∧ b=3*m) ∨ (a=3*m ∧ b=m)) := by
  have hstrict (c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
      d = 3*c ∨ c = 3*d ∨ ((2*33+1:ℕ):ℤ)^2 * value 33 1 3 < value 33 c d := by
    have hg := bound 33 c d h hc hd
    rwa [good, ite_eq_left rfl] at hg
  have heq (m : ℕ) (hm : 0 < m) : value 33 m (3*m) = value 33 1 3 := by
    simpa only [mul_one,mul_comm m 3] using value_scale 33 1 3 m hm
  have hle : value 33 1 3 ≤ ((2*33+1:ℕ):ℤ)^2 * value 33 1 3 := by decide +kernel
  constructor
  · rintro ⟨hbox,hbound⟩
    specialize hbound 1 3 (by unfold box; decide)
    unfold score at hbound
    rw [← value_eq _ _ _ hbox.1, ← value_eq _ _ _ (by decide : 0 < 1)] at hbound
    rcases hstrict _ _ hbox.1 hbox.2.2.1 with he|he|he
    · exact ⟨a,hbox.1,by unfold box at hbox; omega,Or.inl ⟨rfl,he⟩⟩
    · exact ⟨b,hbox.2.2.1,by unfold box at hbox; omega,Or.inr ⟨he,rfl⟩⟩
    · exact (he.not_ge hbound).elim
  · rintro ⟨m,hm,hm',hab⟩
    have hbox : box 33 a b := by unfold box; omega
    have hab' : value 33 a b = value 33 1 3 := by
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact heq _ hm
      · exact (value_swap 33 b (3*b) hm (by omega)).trans (heq b hm)
    refine ⟨hbox, ?_⟩
    intro c d hc
    unfold score
    rw [← value_eq _ _ _ hbox.1, ← value_eq _ _ _ hc.1, hab']
    apply hle.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases hstrict _ _ hc.1 hc.2.2.1 with he|he|he
    · exact (he ▸ heq c hc.1).ge
    · rw [value_swap _ _ _ hc.2.2.1 hc.1, he, heq d hc.2.2.1]
    · exact hle.trans he.le

private def V (r a b : ℕ) (u v : ℝ) : Prop :=
  ∀ i j : ℤ, i.natAbs + j.natAbs ≤ 2*r → i*(a:ℤ) + j*(b:ℤ) = 0 →
    (i:ℝ)*u + (j:ℝ)*v = 0

private def pass (r : ℕ) : Prop :=
  ∀ a b, keep r a b → ∀ u v : ℝ, V r a b u v →
    Real.sin u + Real.sin v ≤ 8 / (3 * Real.sqrt 3)

private theorem whole_plane (u v : ℝ) : V 2 1 4 u v := by
  intro i j hs he
  norm_num at he
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  simp [hi,hj]

private theorem ray (m : ℕ) (hm : 0 < m) (u v : ℝ) :
    V 33 m (3*m) u v ↔ v = 3*u := by
  constructor
  · intro h
    have he := h 3 (-1) (by decide) (by push_cast; ring)
    norm_num at he
    linarith
  · rintro rfl i j _ hij
    push_cast at hij
    have he : i + j*3 = 0 := by
      apply (mul_eq_zero.mp (show (i + j*3) * (m:ℤ) = 0 by linarith)).resolve_right
      positivity
    have he' : (i:ℝ) + (j:ℝ)*3 = 0 := by exact_mod_cast he
    linear_combination u * he'

private theorem rays (m : ℕ) (hm : 0 < m) (u v : ℝ) :
    (V 33 m (3*m) u v ↔ v = 3*u) ∧ (V 33 (3*m) m u v ↔ u = 3*v) := by
  refine ⟨ray m hm u v, Iff.trans ?_ (ray m hm v u)⟩
  constructor <;> intro h i j hs he <;> rw [add_comm] <;>
    exact h j i (by omega) (by rw [add_comm]; exact he)

private theorem optimal_wave (u : ℝ) :
    Real.sin u + Real.sin (3*u) ≤ 8 / (3 * Real.sqrt 3) := by
  have hpos : Positive ![(1:ℝ),3] := by intro i; fin_cases i <;> norm_num
  have h := (peak_eq_M_two_iff hpos).mpr (Or.inl (by norm_num))
  rw [M_two] at h
  simpa [wave,Fin.sum_univ_two] using peak_le_iff.mp h.le u

private theorem witness :
    Real.sin (Real.pi/3) + Real.sin (2*(Real.pi/3)) = Real.sqrt 3 ∧
    8 / (3 * Real.sqrt 3) < Real.sqrt 3 := by
  constructor
  · rw [show 2*(Real.pi/3) = Real.pi - Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  · rw [div_lt_iff₀ (by positivity : 0 < 3 * Real.sqrt 3)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private theorem first (h : check 33 = true) (h' : ∀ r, 0 < r → r ≤ 32 → check r = true) :
    IsLeast {r : ℕ | 0 < r ∧ pass r} 33 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro a b hab u v hv
    obtain ⟨m,hm,_,hh⟩ := (retained33 h a b).mp hab
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [((rays a hm u v).1.mp hv)]
      exact optimal_wave _
    · rw [((rays b hm u v).2.mp hv),add_comm]
      exact optimal_wave _
  · rintro r ⟨hr,hpass⟩
    by_contra! hlt
    have hk := retained_earlier r hr (by omega) (h' r hr (by omega))
    have hv : V r 1 2 (Real.pi/3) (2*(Real.pi/3)) := by
      intro i j _ hij
      norm_num at hij
      have he : (i:ℝ) + (j:ℝ)*2 = 0 := by exact_mod_cast hij
      linear_combination (Real.pi/3) * he
    have hw := hpass _ _ hk _ _ hv
    rw [witness.1] at hw
    exact witness.2.not_ge hw

private theorem counts (h : check 33 = true) :
    {p : ℕ × ℕ | keep 2 p.1 p.2}.ncard = 64 ∧
    {p : ℕ × ℕ | keep 33 p.1 p.2}.ncard = 88 := by
  constructor
  · have he : {p : ℕ × ℕ | keep 2 p.1 p.2} =
        ((Set.Icc 1 8 : Set ℕ) ×ˢ (Set.Icc 1 8 : Set ℕ)) := by
      ext ⟨a,b⟩
      have hi : keep 2 a b ↔ box 2 a b :=
        ⟨fun h' => h'.1, fun h' => (at2 a b h').2.2⟩
      change keep 2 a b ↔ (1 ≤ a ∧ a ≤ 8) ∧ 1 ≤ b ∧ b ≤ 8
      rw [hi, box]
      omega
    rw [he, Set.ncard_prod]
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  · let F (i : ℕ) := (i,3*i)
    let G (i : ℕ) := (3*i,i)
    let A : Set ℕ := Set.Icc 1 44
    have he : {p : ℕ × ℕ | keep 33 p.1 p.2} = F '' A ∪ G '' A := by
      ext ⟨a,b⟩
      change keep 33 a b ↔ _
      rw [retained33 h]
      simp only [F,G,A, Set.mem_union, Set.mem_image, Set.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨m,hm,hm',h₁|h₂⟩
        · exact Or.inl ⟨m, ⟨hm,hm'⟩, h₁.1.symm, h₁.2.symm⟩
        · exact Or.inr ⟨m, ⟨hm,hm'⟩, h₂.1.symm, h₂.2.symm⟩
      · rintro (⟨m,hm,h₁,h₂⟩|⟨m,hm,h₁,h₂⟩)
        · exact ⟨m, hm.1, hm.2, Or.inl ⟨h₁.symm,h₂.symm⟩⟩
        · exact ⟨m, hm.1, hm.2, Or.inr ⟨h₁.symm,h₂.symm⟩⟩
    have hd : Disjoint (F '' A) (G '' A) := by
      rw [Set.disjoint_left]
      rintro p ⟨i,hi,rfl⟩ ⟨j,hj,heq⟩
      simp only [F,G,Prod.mk.injEq] at heq
      exact (show False by have := hi.1; omega)
    have hf : Function.Injective F := fun _ _ h' => congrArg Prod.fst h'
    have hg : Function.Injective G := fun _ _ h' => congrArg Prod.snd h'
    have ha : A.Finite := Set.finite_Icc _ _
    rw [he, Set.ncard_union_eq hd (ha.image _) (ha.image _),
        Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hg]
    unfold A
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]

/- Split the finite verification into batches to bound kernel work per
declaration. Each decision reduces in Lean's kernel. -/
private theorem check33 : check 33 = true := by decide +kernel

private theorem check1_23 (r : ℕ) (h : 1 ≤ r) (h' : r ≤ 23) : check r = true := by
  interval_cases r <;> decide +kernel

private theorem check24_27 (r : ℕ) (h : 24 ≤ r) (h' : r ≤ 27) : check r = true := by
  interval_cases r <;> decide +kernel

private theorem check28_30 (r : ℕ) (h : 28 ≤ r) (h' : r ≤ 30) : check r = true := by
  interval_cases r <;> decide +kernel

private theorem check31_32 (r : ℕ) (h : 31 ≤ r) (h' : r ≤ 32) : check r = true := by
  interval_cases r <;> decide +kernel

private theorem check_earlier (r : ℕ) (h : 0 < r) (h' : r ≤ 32) : check r = true := by
  by_cases h₁ : r ≤ 23
  · exact check1_23 r h h₁
  by_cases h₂ : r ≤ 27
  · exact check24_27 r (by omega) h₂
  by_cases h₃ : r ≤ 30
  · exact check28_30 r (by omega) h₃
  exact check31_32 r (by omega) h'

end SinSum.TwoFilter

open SinSum.TwoFilter

/-- The first successful order of the two-frequency moment filter. Comparing
against every score is equivalent to comparing against the least score, since
the multiplier is positive. The upper test ranges over the entire relation
space in radian coordinates, equivalently over the image of a spanning matrix. -/
theorem SinSum.two_frequency_first_pass :
    let box (r a b : ℕ) := 0 < a ∧ a ≤ 4*r ∧ 0 < b ∧ b ≤ 4*r
    let W (r a b : ℕ) :=
      let p : LaurentPolynomial ℤ :=
        (LaurentPolynomial.T (a:ℤ) - LaurentPolynomial.T (-(a:ℤ))) +
        (LaurentPolynomial.T (b:ℤ) - LaurentPolynomial.T (-(b:ℤ)))
      (-1:ℤ)^r * (p ^ (2*r)).coeff 0
    let keep (r a b : ℕ) := box r a b ∧
      ∀ c d, box r c d → W r a b ≤ ((2*r+1:ℕ):ℤ)^2 * W r c d
    let V (r a b : ℕ) (u v : ℝ) :=
      ∀ i j : ℤ, i.natAbs + j.natAbs ≤ 2*r → i*(a:ℤ) + j*(b:ℤ) = 0 →
        (i:ℝ)*u + (j:ℝ)*v = 0
    let pass (r : ℕ) := ∀ a b, keep r a b → ∀ u v : ℝ, V r a b u v →
      Real.sin u + Real.sin v ≤ 8 / (3 * Real.sqrt 3)
    (∀ a b, box 2 a b → 28 ≤ W 2 a b ∧
      (W 2 a b = 28 ↔ a = 3*b ∨ b = 3*a) ∧ keep 2 a b) ∧
    {p : ℕ × ℕ | keep 2 p.1 p.2}.ncard = 64 ∧
    (∀ u v, V 2 1 4 u v) ∧
    (∀ r, 0 < r → r ≤ 32 → keep r 1 2) ∧
    (Real.sin (Real.pi/3) + Real.sin (2*(Real.pi/3)) = Real.sqrt 3 ∧
      8 / (3 * Real.sqrt 3) < Real.sqrt 3) ∧
    (∀ a b, keep 33 a b ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 44 ∧ ((a=m ∧ b=3*m) ∨ (a=3*m ∧ b=m))) ∧
    {p : ℕ × ℕ | keep 33 p.1 p.2}.ncard = 88 ∧
    (∀ m : ℕ, 0 < m → ∀ u v,
      (V 33 m (3*m) u v ↔ v = 3*u) ∧ (V 33 (3*m) m u v ↔ u = 3*v)) ∧
    IsLeast {r : ℕ | 0 < r ∧ pass r} 33 := by
  intro box W keep V pass
  exact ⟨at2, (counts check33).1, whole_plane,
    fun r h h' => retained_earlier r h h' (check_earlier r h h'), witness,
    retained33 check33, (counts check33).2, rays, first check33 check_earlier⟩

end
