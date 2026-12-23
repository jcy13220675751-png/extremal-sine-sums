module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Extremal sine sums. The first four minima and their equality cases

All frequencies are positive reals. Multiplicities are allowed.
-/

open scoped BigOperators Polynomial Matrix


/-! ## Sublevels, equality and the algebraic values -/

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
      (peak 4 a ≤ 12 / 5 ↔ ray 4 a ![1, 3, 7, 17]) := by sorry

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
    (∃ y ∈ I₄, R₄ y = 0 ∧ (∀ z ∈ I₄, R₄ z = 0 → z = y) ∧ m 4 = Real.sqrt y * Q₄ y) := by sorry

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
    (∀ x ∈ Set.Icc l₄ u₄, F₄ x = 0 → x = m 4) := by sorry


/-! ## The solver including its first four branches -/

/-- The solver returns an integer optimizer, polynomial coefficients in ascending order, rational interval endpoints and the list of equality systems. -/
def SinSum.paper_solver (n : ℕ) (hn : 0 < n) :
    (Fin n → ℕ) × List ℚ × ℚ × ℚ × List (List (Fin n → ℤ)) := by sorry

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
      (A a = m ↔ ∃ R ∈ out.2.2.2.2, ∀ h ∈ R, ∑ i, (h i : ℝ) * a i = 0) := by sorry

theorem SinSum.paper_solver_counts :
    (SinSum.paper_solver 1 (by decide)).2.2.2.2.length = 1 ∧
    (SinSum.paper_solver 2 (by decide)).2.2.2.2.length = 2 ∧
    (SinSum.paper_solver 3 (by decide)).2.2.2.2.length = 6 ∧
    (SinSum.paper_solver 4 (by decide)).2.2.2.2.length = 24 := by sorry


/-! ## The exact stopping order of the moment test -/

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
    IsLeast {r : ℕ | 0 < r ∧ pass r} 33 := by sorry
