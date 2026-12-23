module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Extremal sine sums. Effective exceptional hyperplanes and strict improvement

We use the squarefree part of the Laurent level equation. The two branches
have separate hypotheses and conclusions. A smooth zero yields a finite list
computed from the factor. When all maximizing points are singular, one
torsion-avoiding direction yields an admissible strict improvement.
-/

open scoped BigOperators Polynomial Matrix
open UnitAddTorus


/-! ## Exact data for real Fourier polynomials -/

/-- A common power basis and isolating interval specify all real and imaginary Fourier coefficients. -/
def SinSum.fourier_code {d r m : ℕ} (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
    (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (x : ℝ) (f : C(UnitAddTorus (Fin d), ℝ)) : Prop :=
  let P (t : ℝ) := t^(m+1) + ∑ i, (g i : ℝ) * t^i.val
  let p (t : ℚ) := t^(m+1) + ∑ i, g i * t^i.val
  let val (v : Fin (m+1) → ℚ) := ∑ i, (v i : ℝ) * x^i.val
  ((minpoly ℚ x).natDegree = m+1 ∧ P x = 0 ∧ l ≤ u ∧ p l * p u ≤ 0 ∧
    ∀ y : ℝ, (l:ℝ) ≤ y → y ≤ (u:ℝ) → P y = 0 → y = x) ∧
  ∀ θ, (∑ j, (⟨val (c j).1, val (c j).2⟩ : ℂ) * UnitAddTorus.mFourier (h j) θ) = (f θ : ℂ)

theorem SinSum.algebraic_fourier_encoding {d r : ℕ} (h : Fin r → Fin d → ℤ)
    (b : Fin r → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j)) (f : C(UnitAddTorus (Fin d), ℝ))
    (rep : ∀ θ, (∑ j, b j * UnitAddTorus.mFourier (h j) θ) = (f θ : ℂ)) :
    ∃ (m : ℕ) (g : Fin (m+1) → ℚ) (l u : ℚ)
      (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ)) (x : ℝ),
      SinSum.fourier_code h g l u c x f ∧
      ∀ j, (⟨∑ i, ((c j).1 i : ℝ) * x^i.val, ∑ i, ((c j).2 i : ℝ) * x^i.val⟩ : ℂ) = b j := by sorry

/-- Compute integral normal vectors for a positive excursion of a real trigonometric polynomial. -/
def SinSum.fourier_rows {d r m : ℕ} (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
    (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (ok : ∃ x f, SinSum.fourier_code h g l u c x f ∧ ∃ θ, 0 < f θ) :
    List (Fin d → ℤ) := by sorry

theorem SinSum.algebraic_fourier_rows_correct {d r m : ℕ} (h : Fin r → Fin d → ℤ)
    (g : Fin (m+1) → ℚ) (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (x : ℝ) (f : C(UnitAddTorus (Fin d), ℝ)) (code : SinSum.fourier_code h g l u c x f)
    (hi : ∃ θ, 0 < f θ) :
    let E := SinSum.fourier_rows h g l u c ⟨x,f,code,hi⟩
    (∀ b ∈ E, b ≠ 0) ∧ ∀ v : Fin d → ℝ, (∀ b ∈ E, ∑ i, (b i : ℝ) * v i ≠ 0) →
      ∃ t : ℝ, 0 < f (fun i => ((v i * t : ℝ) : UnitAddCircle)) := by sorry


/-! ## Reduced Laurent equations and logarithmic derivatives -/

/-- The matrix wave evaluated on the unit torus in turns. -/
noncomputable def SinSum.nodeWave {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i, ((AddCircle.toCircle (∑ j, B i j • x j) : Circle) : ℂ).im

/-- Evaluate a Laurent polynomial on the unit torus. -/
noncomputable def SinSum.onUnit {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ D.coeff.support, D.coeff k * mFourier k x

/-- The ith logarithmic derivative at the chosen phase. -/
noncomputable def SinSum.logPartial {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (x : UnitAddTorus (Fin d)) (i : Fin d) : ℂ :=
  ∑ k ∈ D.coeff.support, (k i : ℂ) * D.coeff k * mFourier k x

/-- D is a squarefree part of F. The evaluations on the torus specify F uniquely as the gap below the maximum. -/
def SinSum.reducedLevel {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (u : ℝ)
    (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) : Prop :=
  ∃ F : AddMonoidAlgebra ℂ (Fin d → ℤ),
    (∀ θ, SinSum.onUnit F θ = ((u - SinSum.nodeWave B θ : ℝ) : ℂ)) ∧
    D ∣ F ∧ (∃ k : ℕ, 0 < k ∧ F ∣ D ^ k) ∧ Squarefree D

/-- Rational field data for all nonzero coefficients of D, each exponent given once. -/
def SinSum.factorCode {d r m : ℕ} (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
    (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ)) (x : ℝ)
    (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) : Prop :=
  let P (t : ℝ) := t^(m+1) + ∑ i, (g i : ℝ) * t^i.val
  let p (t : ℚ) := t^(m+1) + ∑ i, g i * t^i.val
  let val (v : Fin (m+1) → ℚ) := ∑ i, (v i : ℝ) * x^i.val
  ((minpoly ℚ x).natDegree = m+1 ∧ P x = 0 ∧ l ≤ u ∧ p l * p u ≤ 0 ∧
    ∀ y : ℝ, (l:ℝ) ≤ y → y ≤ (u:ℝ) → P y = 0 → y = x) ∧
  Function.Injective h ∧ (∀ k, k ∈ D.coeff.support ↔ ∃ j, h j = k) ∧
  ∀ j, (⟨val (c j).1, val (c j).2⟩ : ℂ) = D.coeff (h j)

/-- The squarefree part has algebraic coefficients and some zero with a nonzero logarithmic partial. -/
def SinSum.smoothLevel {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (u : ℝ)
    (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) : Prop :=
  0 < u ∧ IsGreatest (Set.range (SinSum.nodeWave B)) u ∧
  SinSum.reducedLevel B u D ∧ (∀ k, IsAlgebraic ℚ (D.coeff k)) ∧
  ∃ θ, SinSum.onUnit D θ = 0 ∧ ∃ i, SinSum.logPartial D θ i ≠ 0

theorem SinSum.admissible_max_positive {n d : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin d) ℤ) {u : ℝ} (hmax : IsGreatest (Set.range (SinSum.nodeWave B)) u)
    (v : Fin d → ℤ) (hv : ∀ i, 0 < ∑ j, B i j * v j) : 0 < u := by sorry

theorem SinSum.reduced_level_exists {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (u : ℝ) (hu : 0 < u) :
    ∃ D : AddMonoidAlgebra ℂ (Fin d → ℤ), SinSum.reducedLevel B u D := by sorry

theorem SinSum.algebraic_reduced_level {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (u : ℝ) (hu : 0 < u) (ha : IsAlgebraic ℚ u) :
    ∃ D : AddMonoidAlgebra ℂ (Fin d → ℤ), SinSum.reducedLevel B u D ∧ ∀ k, IsAlgebraic ℚ (D.coeff k) := by sorry

theorem SinSum.squarefree_torus_equation {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    {u : ℝ} (hu : u ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℂ, Squarefree P ∧
      ∀ z : Fin d → ℂ, (∀ i, z i ≠ 0) →
      (MvPolynomial.eval z P = 0 ↔
        (∑ i, ((∏ j, z j ^ (B i j)) - (∏ j, z j ^ (-B i j)))) =
          2 * Complex.I * (u:ℂ)) := by sorry

theorem SinSum.factor_encoding {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (alg : ∀ k, IsAlgebraic ℚ (D.coeff k)) :
    ∃ (r m : ℕ) (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
      (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ)) (x : ℝ),
      SinSum.factorCode h g l u c x D := by sorry


/-! ## A smooth point and effective hyperplanes -/

/-- Given the exponents and exact coefficient codes of D, compute the list. No point, phase or power order is required as data. -/
def SinSum.smooth_rows {n d r m : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ) (l a : ℚ)
    (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (ok : ∃ x u D, SinSum.factorCode h g l a c x D ∧ SinSum.smoothLevel B u D) :
    List (Fin d → ℤ) := by sorry

theorem SinSum.smooth_hyperplanes {n d r m : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ) (l a : ℚ)
    (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (x u : ℝ) (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (code : SinSum.factorCode h g l a c x D) (hs : SinSum.smoothLevel B u D) :
    let E := SinSum.smooth_rows B h g l a c ⟨x,u,D,code,hs⟩
    (∀ b ∈ E, b ≠ 0) ∧
    (∀ v : Fin d → ℝ, (∀ b ∈ E, (∑ i, (b i:ℝ) * v i) ≠ 0) →
      ∃ t : ℝ, SinSum.nodeWave B (fun i => ((v i * t : ℝ) : UnitAddCircle)) = u) ∧
    ∀ v : Fin d → ℤ, (∀ i, 0 < ∑ j, B i j * v j) →
      (∀ b ∈ E, (∑ j, b j * v j) ≠ 0) →
      sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * v j : ℤ):ℝ) * t)) = u := by sorry

theorem SinSum.smooth_case {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) {u : ℝ}
    (hu : 0 < u) (hmax : IsGreatest (Set.range (SinSum.nodeWave B)) u)
    (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) (hd : SinSum.reducedLevel B u D)
    (alg : ∀ k, IsAlgebraic ℚ (D.coeff k))
    (smooth : ∃ θ, SinSum.onUnit D θ = 0 ∧ ∃ i, SinSum.logPartial D θ i ≠ 0) :
    ∃ (r m : ℕ) (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
      (l a : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ)) (x : ℝ)
      (code : SinSum.factorCode h g l a c x D),
      let E := SinSum.smooth_rows B h g l a c ⟨x,u,D,code,hu,hmax,hd,alg,smooth⟩
      (∀ b ∈ E, b ≠ 0) ∧ ∀ v : Fin d → ℤ, (∀ i, 0 < ∑ j, B i j * v j) →
        (∀ b ∈ E, (∑ j, b j * v j) ≠ 0) →
        sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * v j : ℤ):ℝ) * t)) = u := by sorry


/-! ## The singular case and strict improvement -/

theorem SinSum.strict_improvement {n d : ℕ} (B : Matrix (Fin n) (Fin (d+1)) ℤ)
    {u : ℝ} (hu : 0 < u) (hmax : IsGreatest (Set.range (SinSum.nodeWave B)) u)
    (P : MvPolynomial (Fin (d+1)) ℂ) (hp : Squarefree P)
    (hs : ∀ θ, SinSum.nodeWave B θ = u →
      let z := fun i => ((AddCircle.toCircle (θ i) : Circle) : ℂ)
      MvPolynomial.eval z P = 0 ∧ ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i P) = 0)
    (v : Fin (d+1) → ℤ) (hv : ∀ i, 0 < ∑ j, B i j * v j)
    (avoid : ∀ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t = 0) →
      SinSum.nodeWave B (fun i => v i • t) ≠ u) :
    ∃ w : Fin (d+1) → ℤ, (∀ i, 0 < ∑ j, B i j * w j) ∧
      sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * w j : ℤ):ℝ) * t)) < u := by sorry

theorem SinSum.singular_strict_improvement {n d : ℕ} (B : Matrix (Fin n) (Fin (d+1)) ℤ)
    {u : ℝ} (hu : 0 < u) (hmax : IsGreatest (Set.range (SinSum.nodeWave B)) u)
    (D : AddMonoidAlgebra ℂ (Fin (d+1) → ℤ)) (hd : SinSum.reducedLevel B u D)
    (singular : ∀ θ, SinSum.nodeWave B θ = u → ∀ i, SinSum.logPartial D θ i = 0)
    (v : Fin (d+1) → ℤ) (hv : ∀ i, 0 < ∑ j, B i j * v j)
    (avoid : ∀ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t = 0) →
      SinSum.nodeWave B (fun i => v i • t) ≠ u) :
    ∃ w : Fin (d+1) → ℤ, (∀ i, 0 < ∑ j, B i j * w j) ∧
      sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * w j : ℤ):ℝ) * t)) < u := by sorry


/-! ## Torsion on a nonconstant integer circle -/

theorem SinSum.torsion_parameter_iff {d : ℕ} (v : Fin d → ℤ) (hv : v ≠ 0)
    (t : UnitAddCircle) :
    (∃ q : ℕ, 0 < q ∧ (q : ℤ) • t = 0) ↔
      ∃ q : ℕ, 0 < q ∧ (q : ℤ) • (fun i => v i • t : UnitAddTorus (Fin d)) = 0 := by sorry

theorem SinSum.torus_torsion_iff {d : ℕ} (x : UnitAddTorus (Fin d)) :
    (∃ q : ℕ, 0 < q ∧ (q : ℤ) • x = 0) ↔
      ∀ j, ∃ k : ℕ, 0 < k ∧ ((AddCircle.toCircle (x j) : Circle) : ℂ) ^ k = 1 := by sorry
