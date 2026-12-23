module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open scoped BigOperators

/-- Polynomial coefficients are in ascending order. -/
noncomputable def SinSum.rationalPoly (cs : List ℚ) : Polynomial ℚ :=
  cs.foldr (fun a p => Polynomial.C a + Polynomial.X * p) 0

/-- Exact level data for the real root and its imaginary multiple. -/
def SinSum.levelData {m : ℕ} (g : Fin (m + 1) → ℚ) (l u : ℚ)
    (p : List ℚ) (s t : ℚ) (c : ℝ) : Prop :=
  let f (x : ℝ) := x ^ (m + 1) + ∑ i, (g i : ℝ) * x ^ i.val
  let q (x : ℚ) := x ^ (m + 1) + ∑ i, g i * x ^ i.val
  let ev (x : ℝ) := Polynomial.aeval (2 * Complex.I * (x : ℂ)) (SinSum.rationalPoly p)
  0 < c ∧ ((minpoly ℚ c).natDegree = m + 1 ∧ f c = 0 ∧ l ≤ u ∧ q l * q u ≤ 0 ∧
    ∀ y : ℝ, (l : ℝ) ≤ y → y ≤ (u : ℝ) → f y = 0 → y = c) ∧
    ev c = 0 ∧ s < t ∧ ev s ≠ 0 ∧ ev t ≠ 0 ∧
    ∀ y : ℝ, ev y = 0 → ((s : ℝ) < y ∧ y < (t : ℝ) ↔ y = c)

/-!
# Extremal sine sums. The exact algorithm, descent and stabilization

The executable outputs are constrained by the accompanying theorems.
The lower test is expressed as a search over finite proposals. Its bounded
recursion is distinct from the geometric recurrence for an infimum.
-/

open scoped BigOperators Polynomial Matrix
open Filter
open scoped Topology


/-! ## Integer attainment, rational spaces and critical values -/

theorem SinSum.integer_minmax (n : ℕ) (hn : 0 < n) :
    let S (a : Fin n → ℝ) (x : ℝ) := ∑ i, Real.sin (a i * x)
    let m := sInf ((fun a => sSup (Set.range (S a))) '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    IsLeast {y : ℝ | ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧
      IsGreatest (S (fun i => (b i : ℝ)) '' Set.Icc 0 (2 * Real.pi)) y} m ∧
    (∀ b : Fin n → ℕ, IsGreatest
      (S (fun i => (b i : ℝ)) '' Set.Icc 0 (2 * Real.pi))
      (sSup (Set.range (S (fun i => (b i : ℝ)))))) ∧
    0 < m ∧ IsAlgebraic ℚ m := by sorry

theorem SinSum.sublevels_and_gaps (n : ℕ) (L : ℝ) :
    let peak (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    ∃ (F : Finset (Σ d : ℕ, Matrix (Fin n) (Fin d) ℤ)) (G : ℝ), L < G ∧
      ∀ a : Fin n → ℝ, (peak a ≤ L ↔ peak a < G) ∧
        (peak a ≤ L ↔ ∃ B ∈ F, ∃ v : Fin B.1 → ℝ,
          ∀ i, ∑ j, (B.2 i j : ℝ) * v j = a i) := by sorry

theorem SinSum.sublevel_transfer {n : ℕ} (L : ℝ) (F : List (List (Fin n → ℤ))) :
    (∀ b : Fin n → ℕ, (∀ i, 0 < b i) →
      sSup (Set.range fun x : ℝ => ∑ i, Real.sin ((b i:ℝ) * x)) ≤ L →
      ∃ R ∈ F, ∀ h ∈ R, (∑ i, h i * (b i:ℤ)) = 0) →
    ∀ a : Fin n → ℝ, (∀ i, 0 < a i) →
      sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x)) ≤ L →
      ∃ R ∈ F, ∀ h ∈ R, (∑ i, (h i:ℝ) * a i) = 0 := by sorry

theorem SinSum.exceptional_directions {d : ℕ}
    (f : C(UnitAddTorus (Fin d), ℝ)) (b : ℝ) (h : ∃ x, b < f x) :
    ∃ E : Finset (Fin d → ℤ), (∀ m ∈ E, m ≠ 0) ∧
      ∀ v : Fin d → ℝ, (∀ m ∈ E, ∑ i, (m i : ℝ) * v i ≠ 0) →
        ∃ t : ℝ, b < f (fun i => ((v i * t : ℝ) : UnitAddCircle)) := by sorry

theorem SinSum.critical_value_formula {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℕ) (hb : ∀ i, 0 < b i) :
    let D := ∑ i, Polynomial.C (b i : ℚ) * Polynomial.Chebyshev.T ℚ (b i)
    let P : Polynomial ℚ := (1 - Polynomial.X ^ 2) *
      (∑ i, Polynomial.Chebyshev.U ℚ ((b i : ℤ) - 1)) ^ 2
    let V := (fun z : ℝ => Polynomial.aeval z P) '' (D.rootSet ℝ ∩ Set.Icc (-1) 1)
    let A := sSup (Set.range fun x : ℝ => ∑ i, Real.sin ((b i : ℝ) * x))
    D ≠ 0 ∧ V.Finite ∧ IsGreatest V (A ^ 2) ∧ IsAlgebraic ℚ A := by sorry


/-! ## The finite box and the eventual equality test -/

theorem SinSum.short_relation_signs {n m : ℕ} (hm : 0 < m) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i ∧ b i ≤ n * m ^ (n - 1)) ∧
      ∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ (m : ℤ) →
        ((∑ i, (h i : ℝ) * a i) = 0 ↔ (∑ i, h i * (b i : ℤ)) = 0) ∧
        (0 < (∑ i, (h i : ℝ) * a i) ↔ 0 < (∑ i, h i * (b i : ℤ))) := by sorry

theorem SinSum.moment_classification (n : ℕ) (hn : 0 < n) :
    let P (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m := sInf (P '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let H (r : ℕ) := n * (2 * r) ^ (n - 1)
    let B (r : ℕ) := Fin n → Fin (H r - 1 + 1)
    let f (r : ℕ) (b : B r) (i : Fin n) : ℕ := (b i).val + 1
    let W (r : ℕ) (b : B r) :=
      let k (i : Fin n) : ℤ := f r b i
      let p : LaurentPolynomial ℤ := ∑ i, (LaurentPolynomial.T (k i) - LaurentPolynomial.T (-k i))
      (-1 : ℤ) ^ r * (p ^ (2 * r)).coeff 0
    let C (r : ℕ) := Finset.univ.inf' Finset.univ_nonempty (W r)
    let L (r : ℕ) := (1 / 2 : ℝ) * (C r : ℝ) ^ (((2 * r : ℕ) : ℝ)⁻¹)
    let ρ (r : ℕ) := ((2 * r + 1 : ℕ) : ℝ) ^ ((n : ℝ) / ((2 * r : ℕ) : ℝ))
    let keep (r : ℕ) (b : B r) := W r b ≤ ((2 * r + 1 : ℕ) : ℤ)^n * C r
    let V (r : ℕ) (b : B r) (a : Fin n → ℝ) :=
      ∀ h : Fin n → ℤ, (∑ i, (h i).natAbs) ≤ 2 * r →
        (∑ i, h i * (f r b i : ℤ)) = 0 → (∑ i, (h i : ℝ) * a i) = 0
    let U (r : ℕ) (a : Fin n → ℝ) := ∃ b : B r, keep r b ∧ V r b a
    let image (d : ℕ) (K : Matrix (Fin n) (Fin d) ℤ) (v : Fin d → ℝ) (i : Fin n) :=
      ∑ j, (K i j : ℝ) * v j
    let spans (r : ℕ) (b : B r) (d : ℕ) (K : Matrix (Fin n) (Fin d) ℤ) :=
      ∀ a, (∃ v, image d K v = a) ↔ V r b a
    let upper (d : ℕ) (K : Matrix (Fin n) (Fin d) ℤ) :=
      ∀ θ : Fin d → ℝ, (∑ i, Real.sin (image d K θ i)) ≤ m
    let pass (r : ℕ) := ∀ b : B r, keep r b →
      ∀ d (K : Matrix (Fin n) (Fin d) ℤ), spans r b d K → upper d K
    (∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (P a = m ↔ ∀ r : ℕ, 0 < r → U r a)) ∧
    (∀ r : ℕ, 0 < r → ∀ b : B r, keep r b →
      P (fun i => (f r b i : ℝ)) ≤ ρ r ^ 2 * L r) ∧
    (∀ r : ℕ, ∀ b : B r, ∃ K : Matrix (Fin n) (Fin n) ℤ, spans r b n K) ∧
    (∀ r : ℕ, ∀ b : B r, ∀ d (K : Matrix (Fin n) (Fin d) ℤ), spans r b d K →
      (upper d K ↔ ∀ a, V r b a → P a ≤ m)) ∧
    (∀ r : ℕ, 0 < r → pass r → ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (P a = m ↔ U r a)) ∧
    (∃ R : ℕ, 0 < R ∧ ∀ r : ℕ, R ≤ r →
      pass r ∧ (∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (P a = m ↔ U r a)) ∧
      (∀ b : B r, W r b = C r → P (fun i => (f r b i : ℝ)) = m)) ∧
    (∃ r : ℕ, IsLeast {k | 0 < k ∧ pass k} r ∧
      ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (P a = m ↔ U r a)) := by sorry


/-! ## Restriction to finitely many rational hyperplanes -/

/-- The sum of the imaginary parts of row characters, with phases measured in turns. -/
noncomputable def SinSum.torusSum {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i, ((AddCircle.toCircle (∑ j, B i j • x j) : Circle) : ℂ).im

theorem SinSum.descent_alternative {n d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin n) (Fin d) ℤ) {u : ℝ} (hu : 0 < u)
    (hmax : ∀ x, SinSum.torusSum B x ≤ u) (v : Fin d → ℤ)
    (hv : ∀ i, 0 < ∑ j, B i j * v j)
    (hmiss : ∀ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t = 0) →
      SinSum.torusSum B (fun i => v i • t) ≠ u) :
    (∃ E : Finset (Fin d → ℤ), (∀ h ∈ E, h ≠ 0) ∧ ∀ z : Fin d → ℝ,
      (∀ h ∈ E, (∑ j, (h j:ℝ) * z j) ≠ 0) →
      ∃ t : ℝ, SinSum.torusSum B (fun i => ((z i * t:ℝ):UnitAddCircle)) = u) ∨
    ∃ w : Fin d → ℤ, (∀ i, 0 < ∑ j, B i j * w j) ∧
      ∃ b < u, ∀ t : UnitAddCircle, SinSum.torusSum B (fun i => w i • t) ≤ b := by sorry

theorem SinSum.hyperplane_recurrence {n d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin n) (Fin d) ℤ) {u : ℝ} (hu : 0 < u)
    (hmax : IsGreatest (Set.range (SinSum.torusSum B)) u)
    (hne : ∃ v : Fin d → ℤ, ∀ i, 0 < ∑ j, B i j * v j) :
    let adm := fun v : Fin d → ℤ => ∀ i, 0 < ∑ j, B i j * v j
    let A := fun v : Fin d → ℤ => sSup (Set.range fun x : ℝ =>
      ∑ i, Real.sin (((∑ j, B i j * v j : ℤ):ℝ) * x))
    ∃ E : Finset (Fin d → ℤ), (∀ h ∈ E, h ≠ 0) ∧ ∀ c : ℝ,
      (∀ v, adm v → c ≤ A v) ↔
        c ≤ u ∧ ∀ h ∈ E, ∀ v, adm v → (∑ j, h j * v j) = 0 → c ≤ A v := by sorry


/-! ## Time averages and their exact finite minima -/

theorem SinSum.finite_fourier_mean {m : ℕ} (c : Fin m → ℂ) (u : Fin m → ℝ) :
    Tendsto (fun T : ℝ =>
      (∫ t in (0:ℝ)..T, ∑ j, c j * Complex.exp (Complex.I * (u j:ℂ) * t)) / (T:ℂ))
      atTop (𝓝 (∑ j, if u j = 0 then c j else 0)) := by sorry

theorem SinSum.real_moment_norms (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    let S (a : Fin n → ℝ) (t : ℝ) := ∑ i, Real.sin (a i * t)
    let P (a : Fin n → ℝ) := sSup (Set.range (S a))
    let avg (a : Fin n → ℝ) (T : ℝ) := (∫ t in (0:ℝ)..T, S a t ^ (2*r)) / T
    let μ (a : Fin n → ℝ) := atTop.limUnder (avg a)
    let N (a : Fin n → ℝ) := μ a ^ (((2*r:ℕ):ℝ)⁻¹)
    let ρ := ((2*r+1:ℕ):ℝ)^((n:ℝ)/((2*r:ℕ):ℝ))
    let H := n * (2*r)^(n-1)
    let B := Fin n → Fin (H-1+1)
    let f (b : B) (i : Fin n) := (b i).val + 1
    let W (b : Fin n → ℕ) :=
      let p : LaurentPolynomial ℤ := ∑ i,
        (LaurentPolynomial.T (b i:ℤ) - LaurentPolynomial.T (-(b i:ℤ)))
      (-1:ℤ)^r * (p ^ (2*r)).coeff 0
    let C := Finset.univ.inf' Finset.univ_nonempty (fun b : B => W (f b))
    let U := {a : Fin n → ℝ | ∀ i, 0 < a i}
    (∀ a ∈ U, Tendsto (avg a) atTop (𝓝 (μ a)) ∧
      μ a ≤ P a ^ (2*r) ∧ P a ^ (2*r) ≤ ((2*r+1:ℕ):ℝ)^n * μ a ∧
      N a ≤ P a ∧ P a ≤ ρ * N a ∧
      ∃ b : B, (∀ i, 0 < f b i ∧ f b i ≤ H) ∧
        (∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ ((2*r:ℕ):ℤ) →
          ((∑ i, (h i:ℝ) * a i) = 0 ↔ (∑ i, h i * (f b i:ℤ)) = 0)) ∧
        Tendsto (avg a) atTop (𝓝 ((1/4:ℝ)^r * (W (f b):ℝ))) ∧
        μ a = μ (fun i => (f b i:ℝ)) ∧ μ a = (1/4:ℝ)^r * (W (f b):ℝ) ∧
        N a = N (fun i => (f b i:ℝ)) ∧ N a = (1/2:ℝ) * (W (f b):ℝ)^(((2*r:ℕ):ℝ)⁻¹)) ∧
    (∀ b : Fin n → ℕ, Tendsto (avg (fun i => (b i:ℝ))) atTop
        (𝓝 ((1/4:ℝ)^r * (W b:ℝ))) ∧
      N (fun i => (b i:ℝ)) = (1/2:ℝ) * (W b:ℝ)^(((2*r:ℕ):ℝ)⁻¹)) ∧
    IsLeast (μ '' U) ((1/4:ℝ)^r * (C:ℝ)) ∧
    IsLeast (N '' U) ((1/2:ℝ) * (C:ℝ)^(((2*r:ℕ):ℝ)⁻¹)) := by sorry


/-! ## The actual cut path and first successful order -/

/-- Starting at the identity, each pivot step eliminates one coordinate and clears denominators. -/
def SinSum.matrixCutPath (n : ℕ) : (k e : ℕ) → Matrix (Fin n) (Fin e) ℤ → Prop
  | 0, e, C => e = n ∧ ∀ i j, C i j = if i.val = j.val then 1 else 0
  | k + 1, e, C =>
      ∃ B : Matrix (Fin n) (Fin (e + 1)) ℤ, SinSum.matrixCutPath n k (e + 1) B ∧
        ∃ (h : Fin (e + 1) → ℤ) (p : Fin (e + 1)), h p ≠ 0 ∧
          C = B * (show Matrix (Fin (e + 1)) (Fin e) ℤ from
            fun i j => if i = p then -h (p.succAbove j)
                       else if i = p.succAbove j then h p else 0)

theorem SinSum.matrix_cut_path {n e k : ℕ} (hn : 0 < n)
    (C : Matrix (Fin n) (Fin e) ℤ) (path : SinSum.matrixCutPath n k e C) :
    e + k = n ∧
    Function.Injective (fun v : Fin e → ℝ => fun i => ∑ j, (C i j : ℝ) * v j) ∧
    Module.finrank ℝ (LinearMap.range (C.map ((↑) : ℤ → ℝ)).mulVecLin) = e ∧
    ((∃ v : Fin e → ℝ, ∀ i, 0 < ∑ j, (C i j : ℝ) * v j) → 0 < e ∧ k ≤ n - 1) := by sorry

/-- Check every retained system using exact matrix-peak comparison. -/
def SinSum.classification_pass (n : ℕ) (hn : 0 < n) (r : ℕ) : Bool := by sorry

/-- Search the positive orders for the first successful upper test. -/
def SinSum.classification_order (n : ℕ) (hn : 0 < n) : ℕ := by sorry

theorem SinSum.classification_order_correct (n : ℕ) (hn : 0 < n) :
    let P (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m := sInf (P '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let H (r : ℕ) := n * (2 * r) ^ (n - 1)
    let B (r : ℕ) := Fin n → Fin (H r - 1 + 1)
    let f (r : ℕ) (b : B r) (i : Fin n) : ℕ := (b i).val + 1
    let W (r : ℕ) (b : B r) :=
      let k (i : Fin n) : ℤ := f r b i
      let p : LaurentPolynomial ℤ := ∑ i, (LaurentPolynomial.T (k i) - LaurentPolynomial.T (-k i))
      (-1 : ℤ) ^ r * (p ^ (2 * r)).coeff 0
    let C (r : ℕ) := Finset.univ.inf' Finset.univ_nonempty (W r)
    let keep (r : ℕ) (b : B r) := W r b ≤ ((2 * r + 1 : ℕ) : ℤ)^n * C r
    let V (r : ℕ) (b : B r) (a : Fin n → ℝ) :=
      ∀ h : Fin n → ℤ, (∑ i, (h i).natAbs) ≤ 2 * r →
        (∑ i, h i * (f r b i : ℤ)) = 0 → (∑ i, (h i : ℝ) * a i) = 0
    let U (r : ℕ) (a : Fin n → ℝ) := ∃ b : B r, keep r b ∧ V r b a
    let image (d : ℕ) (K : Matrix (Fin n) (Fin d) ℤ) (v : Fin d → ℝ) (i : Fin n) :=
      ∑ j, (K i j : ℝ) * v j
    let spans (r : ℕ) (b : B r) (d : ℕ) (K : Matrix (Fin n) (Fin d) ℤ) :=
      ∀ a, (∃ v, image d K v = a) ↔ V r b a
    let upper (d : ℕ) (K : Matrix (Fin n) (Fin d) ℤ) :=
      ∀ θ : Fin d → ℝ, (∑ i, Real.sin (image d K θ i)) ≤ m
    let pass (r : ℕ) := ∀ b : B r, keep r b →
      ∀ d (K : Matrix (Fin n) (Fin d) ℤ), spans r b d K → upper d K
    let k := SinSum.classification_order n hn
    (∀ r : ℕ, SinSum.classification_pass n hn r = true ↔ pass r) ∧
    IsLeast {r : ℕ | 0 < r ∧ pass r} k ∧
    (∀ r : ℕ, IsLeast {j : ℕ | 0 < j ∧ pass j} r → k = r) ∧
    ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (P a = m ↔ U k a) := by sorry


/-! ## A level encoded by a polynomial at twice the imaginary multiple of its value -/

/-- Rational coefficients in order of increasing powers. -/
noncomputable def SinSum.axisPoly (cs : List ℚ) : Polynomial ℚ :=
  cs.foldr (fun a p => Polynomial.C a + Polynomial.X * p) 0

/-- The rational interval singles out the nonzero level y by evaluating the polynomial at 2iy. -/
def SinSum.axisCertificate (cs : List ℚ) (l u : ℚ) (y : ℝ) : Prop :=
  let ev := fun x : ℝ => Polynomial.aeval (2 * Complex.I * (x:ℂ)) (SinSum.axisPoly cs)
  y ≠ 0 ∧ ev y = 0 ∧ l < u ∧ ev l ≠ 0 ∧ ev u ≠ 0 ∧
    ∀ s : ℝ, ev s = 0 → ((l:ℝ) < s ∧ s < (u:ℝ) ↔ s = y)

theorem SinSum.axisCertificate_exists {y : ℝ} (hy : IsAlgebraic ℚ y) (hne : y ≠ 0) :
    ∃ (cs : List ℚ) (l u : ℚ), SinSum.axisCertificate cs l u y := by sorry

/-- Return true exactly when some positive direction misses every torsion point on the level. -/
def SinSum.torsion_avoidance {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (cs : List ℚ) (l u : ℚ) (h : ∃ y, SinSum.axisCertificate cs l u y) : Bool := by sorry

theorem SinSum.torsion_avoidance_correct {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (cs : List ℚ) (l u : ℚ) {y : ℝ} (cert : SinSum.axisCertificate cs l u y) :
    SinSum.torsion_avoidance B cs l u ⟨y,cert⟩ = true ↔
    ∃ z : Fin d → ℤ, (∀ i, 0 < ∑ j, B i j * z j) ∧
      ¬∃ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t = 0) ∧
        (∑ i, ((AddCircle.toCircle (∑ j, B i j • (z j • t)) : Circle) : ℂ).im) = y := by sorry


/-! ## A code (D,q,a,k) denotes the k-fold image of Dz = a/q modulo one -/

/-- Row count, integer matrix, positive denominator, target numerators and positive multiplier. -/
abbrev SinSum.fiberCode (d : ℕ) :=
  Σ m : ℕ, Matrix (Fin m) (Fin d) ℤ × ℕ × (Fin m → ℤ) × ℕ

/-- The image of the affine torus fiber Dz = a/q under z ↦ k z. -/
def SinSum.onFiber {d : ℕ} (a : SinSum.fiberCode d) (x : UnitAddTorus (Fin d)) : Prop :=
  ∃ z : UnitAddTorus (Fin d), (a.2.2.2.2:ℤ) • z = x ∧
    ∀ i, ∑ j, a.2.1 i j • z j = a.2.2.2.1 i • (((1/(a.2.2.1:ℝ)):ℝ):UnitAddCircle)

/-- List rational fiber codes covering all torsion points at the specified level. -/
def SinSum.torsion_catalogue {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (cs : List ℚ) (l u : ℚ) (h : ∃ y, SinSum.axisCertificate cs l u y) :
    List (SinSum.fiberCode d) := by sorry

theorem SinSum.torsion_catalogue_correct {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (cs : List ℚ) (l u : ℚ) {y : ℝ} (cert : SinSum.axisCertificate cs l u y) :
    let F := SinSum.torsion_catalogue B cs l u ⟨y,cert⟩
    let W := fun x : UnitAddTorus (Fin d) =>
      ∑ i, ((AddCircle.toCircle (∑ j, B i j • x j) : Circle) : ℂ).im
    (∀ a ∈ F, 0 < a.2.2.1 ∧ 0 < a.2.2.2.2 ∧
      (IsConnected {x | SinSum.onFiber a x} ∧
        ∃ r : UnitAddTorus (Fin d), (a.2.2.1:ℤ) • r = 0 ∧
          ∀ x, SinSum.onFiber a x ↔ ∃ v : Fin d → ℝ,
            (∀ i, ∑ j, (a.2.1 i j:ℝ) * v j = 0) ∧ x = r + (fun j => (v j:UnitAddCircle))) ∧
      ∀ x, SinSum.onFiber a x → W x = y) ∧
    (∀ x, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • x = 0) → W x = y → ∃ a ∈ F, SinSum.onFiber a x) := by sorry

/-! ## Algorithms on rational data and the uniform solver -/


/-- The maximum over real phases, measured in turns. -/
noncomputable def SinSum.matrixPeak {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) : ℝ :=
  sSup (Set.range fun v : Fin d → ℝ =>
    ∑ i, Real.sin ((∑ j, (B i j : ℝ) * v j) * (2 * Real.pi)))

/-- A polynomial and an isolating interval computed from the matrix alone. -/
def SinSum.matrix_peak_data {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) : List ℚ × ℚ × ℚ := by sorry

theorem SinSum.matrix_peak_data_correct {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) :
    let out := SinSum.matrix_peak_data B
    let p := SinSum.rationalPoly out.1
    let m := SinSum.matrixPeak B
    (∃ v : Fin d → ℝ, ∑ i, Real.sin ((∑ j, (B i j : ℝ) * v j) * (2 * Real.pi)) = m) ∧
    p ≠ 0 ∧ Polynomial.aeval m p = 0 ∧ (out.2.1 : ℝ) < m ∧ m < (out.2.2 : ℝ) ∧
    ∀ z : ℝ, z ∈ Set.Icc (out.2.1 : ℝ) (out.2.2 : ℝ) → Polynomial.aeval z p = 0 → z = m := by sorry

/-- Comparison of any two integer matrix maxima, including exact equality. -/
def SinSum.matrix_compare {n d r e : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (C : Matrix (Fin r) (Fin e) ℤ) : Ordering := by sorry

theorem SinSum.matrix_compare_correct {n d r e : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (C : Matrix (Fin r) (Fin e) ℤ) :
    SinSum.matrix_compare B C =
      if SinSum.matrixPeak B < SinSum.matrixPeak C then .lt
      else if SinSum.matrixPeak C < SinSum.matrixPeak B then .gt else .eq := by sorry

/-- Along an admissible line the entire peak is already attained. -/
theorem SinSum.line_return {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin 1) ℤ) (v : Fin 1 → ℝ)
    (hp : ∀ i, 0 < ∑ j, (B i j : ℝ) * v j) :
    sSup (Set.range fun x : ℝ => ∑ i, Real.sin ((∑ j, (B i j : ℝ) * v j) * x)) =
      SinSum.matrixPeak B := by sorry

/-- Geometric depth counts edges and retains a strictly positive endpoint. -/
theorem SinSum.strict_descent_depth {n k : ℕ} (hn : 0 < n)
    (V : ℕ → Submodule ℝ (Fin n → ℝ)) (step : ∀ j < k, V (j + 1) < V j)
    (hadm : ∃ a ∈ V k, ∀ i, 0 < a i) : k ≤ n - 1 := by sorry


theorem SinSum.level_data_exists (c : ℝ) (hc : 0 < c) (ha : IsAlgebraic ℚ c) :
    ∃ (m : ℕ) (g : Fin (m + 1) → ℚ) (l u : ℚ) (p : List ℚ) (s t : ℚ),
      SinSum.levelData g l u p s t c := by sorry

/-- A finite test on rational and integer data. With no depth limit it runs to
dimension zero. With a limit it returns the fallback flag on premature exhaustion. -/
def SinSum.depth_check {m : ℕ} (g : Fin (m + 1) → ℚ) (l u : ℚ) (p : List ℚ) (s t : ℚ)
    (h : ∃ c, SinSum.levelData g l u p s t c) (n cap : ℕ) (flag : Bool)
    (limit : Option ℕ) (d : ℕ) (B : Matrix (Fin n) (Fin d) ℤ) : Bool := by sorry

/-- The cut budget d−1 suffices at every d-column node, independently of cap and
fallback. Finite acceptance characterizes the universal lower bound at the root
and on arbitrary integer matrix images. -/
theorem SinSum.depth_check_correct {m : ℕ} (g : Fin (m + 1) → ℚ) (l u : ℚ)
    (p : List ℚ) (s t : ℚ) (c : ℝ) (hc : SinSum.levelData g l u p s t c)
    (n : ℕ) (hn : 0 < n) :
    let peak (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let test := SinSum.depth_check g l u p s t ⟨c,hc⟩ n
    (∀ cap flag f d, d - 1 ≤ f → ∀ B, test cap flag (some f) d B = test cap flag none d B) ∧
    ((∃ cap, test cap false (some (n - 1)) n 1 = true) ↔
      c ≤ sInf (peak '' {a : Fin n → ℝ | ∀ i, 0 < a i})) ∧
    ∀ d B, (∃ cap, test cap false (some (d - 1)) d B = true) ↔
      ∀ z : Fin d → ℤ,
        let b (i) := ((∑ j, B i j * z j : ℤ) : ℝ)
        (∀ i, 0 < b i) → c ≤ peak b := by sorry

/-- Local alternatives. One alternative succeeds if every child matrix in its
list succeeds. The empty list of children certifies a leaf. -/
def SinSum.finite_nodes {m : ℕ} (g : Fin (m + 1) → ℚ) (l u : ℚ) (p : List ℚ) (s t : ℚ)
    (h : ∃ c, SinSum.levelData g l u p s t c) (n cap d : ℕ)
    (B : Matrix (Fin n) (Fin (d + 1)) ℤ) : List (List (Matrix (Fin n) (Fin d) ℤ)) := by sorry

/-- The certificate checker stops at a line and spends one unit of fuel per
edge. Every child is the image of a proper rational hyperplane. -/
theorem SinSum.depth_check_recursion {m : ℕ} (g : Fin (m + 1) → ℚ) (l u : ℚ)
    (p : List ℚ) (s t : ℚ) (h : ∃ c, SinSum.levelData g l u p s t c)
    (n cap : ℕ) (flag : Bool) :
    let test (f : ℕ) := SinSum.depth_check g l u p s t h n cap flag (some f)
    let nodes := SinSum.finite_nodes g l u p s t h n cap
    (∀ f B, test f 0 B = true) ∧
    (∀ f B, test f 1 B = (nodes 0 B).any (fun _ => true)) ∧
    (∀ d B, test 0 (d + 2) B = flag) ∧
    (∀ f d B, test (f + 1) (d + 2) B =
      (nodes (d + 1) B).any (fun L => L.all (test f (d + 1)))) ∧
    ∀ d B, ∀ L ∈ nodes d B, ∀ C ∈ L, ∃ a : Fin (d + 1) → ℤ, a ≠ 0 ∧
      Set.range (fun v : Fin d → ℝ => fun i => ∑ j, (C i j : ℝ) * v j) =
        (fun v : Fin (d + 1) → ℝ => fun i => ∑ j, (B i j : ℝ) * v j) ''
          {v | ∑ j, (a j : ℝ) * v j = 0} ∧
      (Function.Injective (fun v : Fin (d + 1) → ℝ => fun i => ∑ j, (B i j : ℝ) * v j) →
       Function.Injective (fun v : Fin d → ℝ => fun i => ∑ j, (C i j : ℝ) * v j)) := by sorry

/-- A single algorithm for all positive n. Each returned equation system comes
with its own positive integer solution. -/
def SinSum.exact_algorithm (n : ℕ) (hn : 0 < n) :
    (Fin n → ℕ) × List ℚ × ℚ × ℚ × List (List (Fin n → ℤ) × (Fin n → ℕ)) := by sorry

theorem SinSum.exact_algorithm_correct (n : ℕ) (hn : 0 < n) :
    let peak (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m := sInf (peak '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let out := SinSum.exact_algorithm n hn
    let p := SinSum.rationalPoly out.2.1
    let l := out.2.2.1
    let u := out.2.2.2.1
    let systems := out.2.2.2.2
    (∀ i, 0 < out.1 i) ∧ peak (fun i => (out.1 i : ℝ)) = m ∧
    p ≠ 0 ∧ (l : ℝ) < m ∧ m < (u : ℝ) ∧ Polynomial.aeval m p = 0 ∧
    (∀ z : ℝ, (l : ℝ) ≤ z → z ≤ (u : ℝ) → Polynomial.aeval z p = 0 → z = m) ∧
    (∀ a : Fin n → ℝ, (∀ i, 0 < a i) →
      (peak a = m ↔ ∃ s ∈ systems, ∀ h ∈ s.1, ∑ i, (h i : ℝ) * a i = 0)) ∧
    ∀ s ∈ systems, (∀ i, 0 < s.2 i) ∧ peak (fun i => (s.2 i : ℝ)) = m ∧
      ∀ h ∈ s.1, ∑ i, (h i : ℝ) * (s.2 i : ℝ) = 0 := by sorry

/-- Decode successive positive entries by reversing the natural pairing function. -/
def SinSum.solverCandidate : (n : ℕ) → ℕ → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n + 1, k => Fin.cons (k.unpair.1 + 1) (SinSum.solverCandidate n k.unpair.2)

/-- The optimizer's own local-cap test, with an optional edge budget. -/
def SinSum.solver_test (n : ℕ) (hn : 0 < n) (k cap : ℕ) (flag : Bool) (limit : Option ℕ) : Bool := by sorry

/-- The solver checks all positive integer tuples. It returns the tuple from the
first successful pair of a candidate index and a cap. Even for unsuccessful
trials, n−1 edges suffice. -/
theorem SinSum.solver_search_correct (n : ℕ) (hn : 0 < n) :
    let peak (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    let m := sInf (peak '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    let test := SinSum.solver_test n hn
    let success (z : ℕ) := test z.unpair.1 z.unpair.2 false (some (n - 1))
    (∀ k i, 0 < SinSum.solverCandidate n k i) ∧
    (∀ b : Fin n → ℕ, (∀ i, 0 < b i) → ∃ k, SinSum.solverCandidate n k = b) ∧
    (∀ k cap flag f, n - 1 ≤ f → test k cap flag (some f) = test k cap flag none) ∧
    (∀ k, (∃ cap, test k cap false (some (n - 1)) = true) ↔
      peak (fun i => (SinSum.solverCandidate n k i : ℝ)) = m) ∧
    ∃ z, success z = true ∧ (∀ j < z, success j = false) ∧
      (SinSum.exact_algorithm n hn).1 = SinSum.solverCandidate n z.unpair.1 := by sorry
