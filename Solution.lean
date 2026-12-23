module

public import SinSum.General
public import SinSum.StabilizingData
public import SinSum.RealOpen
public import SinSum.DescentComplete
public import SinSum.Laurent
public import SinSum.UpperTest
public import SinSum.RationalTorsion
public import SinSum.CoeffCode
public import SinSum.GridIsolation
public import SinSum.OptimizerClassification
public import SinSum.FindEliminant
public import SinSum.ManuscriptDepth
public import SinSum.RootCertificates
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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

section

open scoped BigOperators Polynomial
open Polynomial

/-- The compact integer minimum equals the infimum over all positive
real tuples. Each integer peak in this statement is a genuine maximum. -/
theorem SinSum.integer_minmax (n : ℕ) (hn : 0 < n) :
    let S (a : Fin n → ℝ) (x : ℝ) := ∑ i, Real.sin (a i * x)
    let m := sInf ((fun a => sSup (Set.range (S a))) '' {a : Fin n → ℝ | ∀ i, 0 < a i})
    IsLeast {y : ℝ | ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧
      IsGreatest (S (fun i => (b i : ℝ)) '' Set.Icc 0 (2 * Real.pi)) y} m ∧
    (∀ b : Fin n → ℕ, IsGreatest
      (S (fun i => (b i : ℝ)) '' Set.Icc 0 (2 * Real.pi))
      (sSup (Set.range (S (fun i => (b i : ℝ)))))) ∧
    0 < m ∧ IsAlgebraic ℚ m := by
  obtain ⟨u, hu, eq⟩ := SinSum.integer_optimizer_exists n
  have pos : SinSum.Positive (SinSum.ofNat u) := fun i => Nat.cast_pos.mpr (hu i)
  have hm : 0 < SinSum.M n := eq ▸ SinSum.Descent.peak_strictly_positive hn pos
  refine ⟨SinSum.original_integer_minmax n, fun b => ?_, hm, SinSum.M_isAlgebraic n⟩
  obtain ⟨x, hx, ex⟩ := SinSum.integer_peak_attained b
  exact ⟨⟨x, hx, ex⟩, by rintro y ⟨t, _, rfl⟩; exact SinSum.wave_le_peak (SinSum.ofNat b) t⟩

/-- Every sublevel, including at a negative threshold, is a finite union
of real column spaces of integer matrices. A single open threshold yields
the same union on the entire ambient space. -/
theorem SinSum.sublevels_and_gaps (n : ℕ) (L : ℝ) :
    let peak (a : Fin n → ℝ) := sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x))
    ∃ (F : Finset (Σ d : ℕ, Matrix (Fin n) (Fin d) ℤ)) (G : ℝ), L < G ∧
      ∀ a : Fin n → ℝ, (peak a ≤ L ↔ peak a < G) ∧
        (peak a ≤ L ↔ ∃ B ∈ F, ∃ v : Fin B.1 → ℝ,
          ∀ i, ∑ j, (B.2 i j : ℝ) * v j = a i) := by
  obtain ⟨F, G, hG, hx⟩ := SinSum.finite_rational_sublevels n L
  refine ⟨F, G, hG, fun a => ⟨(hx a).2.trans (hx a).1.symm, (hx a).2.trans ?_⟩⟩
  exact exists_congr fun B => and_congr_right fun _ =>
    (SinSum.Flat.mem_space B a).trans (exists_congr fun _ => funext_iff)

/-- Finitely many integer hyperplanes suffice to meet every real line
which misses a prescribed nonempty open level on the torus. -/
theorem SinSum.exceptional_directions {d : ℕ}
    (f : C(UnitAddTorus (Fin d), ℝ)) (b : ℝ) (h : ∃ x, b < f x) :
    ∃ E : Finset (Fin d → ℤ), (∀ m ∈ E, m ≠ 0) ∧
      ∀ v : Fin d → ℝ, (∀ m ∈ E, ∑ i, (m i : ℝ) * v i ≠ 0) →
        ∃ t : ℝ, b < f (fun i => ((v i * t : ℝ) : UnitAddCircle)) := by
  obtain ⟨E, hE, cover⟩ := SinSum.exists_finite_real_open_level f b h
  refine ⟨E, hE, fun v hv => ?_⟩
  by_contra! le
  obtain ⟨m, hm, zero⟩ := cover v le
  exact hv m hm zero

/-- A one-variable integer-frequency peak is obtained from the largest
squared value at the finitely many stationary cosines in the unit interval. -/
theorem SinSum.critical_value_formula {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℕ) (hb : ∀ i, 0 < b i) :
    let D := ∑ i, Polynomial.C (b i : ℚ) * Polynomial.Chebyshev.T ℚ (b i)
    let P : Polynomial ℚ := (1 - Polynomial.X ^ 2) *
      (∑ i, Polynomial.Chebyshev.U ℚ ((b i : ℤ) - 1)) ^ 2
    let V := (fun z : ℝ => Polynomial.aeval z P) '' (D.rootSet ℝ ∩ Set.Icc (-1) 1)
    let A := sSup (Set.range fun x : ℝ => ∑ i, Real.sin ((b i : ℝ) * x))
    D ≠ 0 ∧ V.Finite ∧ IsGreatest V (A ^ 2) ∧ IsAlgebraic ℚ A := by
  have h : ∃ i, 0 < b i := ⟨⟨0, hn⟩, hb _⟩
  exact ⟨SinSum.stationaryPolynomial_ne_zero h, SinSum.criticalValues_finite b,
    SinSum.peak_sq_isGreatest h, SinSum.integer_peak_isAlgebraic b⟩

/-- Any finite union of rational kernels covering the integer points of a
positive sublevel also covers all its positive real points. -/
theorem SinSum.sublevel_transfer {n : ℕ} (L : ℝ) (F : List (List (Fin n → ℤ))) :
    (∀ b : Fin n → ℕ, (∀ i, 0 < b i) →
      sSup (Set.range fun x : ℝ => ∑ i, Real.sin ((b i:ℝ) * x)) ≤ L →
      ∃ R ∈ F, ∀ h ∈ R, (∑ i, h i * (b i:ℤ)) = 0) →
    ∀ a : Fin n → ℝ, (∀ i, 0 < a i) →
      sSup (Set.range fun x : ℝ => ∑ i, Real.sin (a i * x)) ≤ L →
      ∃ R ∈ F, ∀ h ∈ R, (∑ i, (h i:ℝ) * a i) = 0 := by
  intro H a ha hL
  obtain ⟨_,_,_,sub⟩ := SinSum.finite_rational_sublevels n L
  obtain ⟨W,hW,h⟩ := (sub a).2.mp hL
  obtain ⟨b,hb,hbW,keep⟩ := SinSum.Moments.approximate_in_flat W ha h F.flatten
  obtain ⟨R,hR,hzero⟩ := H b hb ((sub _).2.mpr ⟨W,hW,hbW⟩)
  exact ⟨R,hR,fun r hr => keep r (List.mem_flatten.mpr ⟨R,hR,hr⟩) (hzero r hr)⟩

end

section

open scoped BigOperators
open SinSum SinSum.Moments Filter

/-- Every chamber of the arrangement of short integer forms meeting the positive
orthant contains a positive integer tuple in the sharp box. The two equivalences
preserve all three signs, including zero, even for irrational input frequencies. -/
theorem SinSum.short_relation_signs {n m : ℕ} (hm : 0 < m) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i ∧ b i ≤ n * m ^ (n - 1)) ∧
      ∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ (m : ℤ) →
        ((∑ i, (h i : ℝ) * a i) = 0 ↔ (∑ i, h i * (b i : ℤ)) = 0) ∧
        (0 < (∑ i, (h i : ℝ) * a i) ↔ 0 < (∑ i, h i * (b i : ℤ))) := by
  classical
  let H := equations m (fun _ : Fin n => 0)
  have all_rows (h : Fin n → ℤ) (hs : (∑ i, |h i|) ≤ (m : ℤ)) : h ∈ H := by
    apply (mem_equations _ _).mpr
    refine ⟨?_,by simp [relationDot]⟩
    have h' : ((∑ i, (h i).natAbs : ℕ) : ℤ) ≤ (m : ℤ) := by
      simpa only [Nat.cast_sum, Int.natCast_natAbs] using hs
    omega
  let E := H.filter (fun h => decide (rowAt h a = 0))
  let T := H.toFinset.filter (fun h => 0 < rowAt h a)
  let K := Fiber.kernelMatrix (Fiber.rowsMatrix E)
  obtain ⟨v,hv⟩ : ∃ v, realize K v = a :=
    (Fiber.rows_kernel E a).mpr (fun h hh => of_decide_eq_true (List.mem_filter.mp hh).2)
  let U := {w : Fin n → ℝ | Positive (realize K w) ∧
    ∀ h : ↥T, 0 < rowAt h.val (realize K w)}
  have hcont (i : Fin n) : Continuous (fun w => realize K w i) := by
    change Continuous (fun w : Fin n → ℝ => ∑ j, (K i j : ℝ) * w j)
    fun_prop
  have hop : IsOpen U := by
    have h₁ : IsOpen {w | ∀ i, 0 < realize K w i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (hcont i))
    have h₂ : IsOpen {w | ∀ h : ↥T, 0 < rowAt h.val (realize K w)} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun h => isOpen_lt continuous_const
        (continuous_finsetSum _ (fun i _ => continuous_const.mul (hcont i))))
    exact h₁.inter h₂
  have hu : v ∈ U := by
    change Positive (realize K v) ∧ ∀ h : ↥T, 0 < rowAt h.val (realize K v)
    rw [hv]
    exact ⟨ha, fun h => (Finset.mem_filter.mp h.property).2⟩
  have dense : DenseRange (Pi.map (fun _ : Fin n => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := dense.exists_mem_open hop ⟨v,hu⟩
  let z (i : Fin n) : ℚ := ∑ j, (K i j : ℚ) * q j
  have he : (fun i => (z i:ℝ)) = realize K (Pi.map (fun _ => ((↑) : ℚ → ℝ)) q) := by
    funext i
    simp [z, realize, Matrix.mulVec, dotProduct, Pi.map]
  obtain ⟨d,c,hd,hc,ec⟩ := clear_positive z (by
    change Positive (fun i => (z i:ℝ)); rw [he]; exact hq.1)
  have hec (h : Fin n → ℤ) :
      (relationDot h c : ℝ) = d * rowAt h (realize K (Pi.map (fun _ => ((↑) : ℚ → ℝ)) q)) := by
    rw [← rowAt_ofNat, ec, he]
    simp only [rowAt, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hp (h : Fin n → ℤ) (hs : (∑ i, |h i|) ≤ (m : ℤ)) (hp : 0 < rowAt h a) :
      0 < relationDot h c := by
    have ht : h ∈ T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (all_rows h hs), hp⟩
    have hl : (0 : ℝ) < (relationDot h c : ℝ) := by rw [hec]; exact mul_pos hd (hq.2 ⟨h,ht⟩)
    exact_mod_cast hl
  obtain ⟨b,hb,hsb⟩ := short_form_compression hm c hc
  refine ⟨b,hb,fun h hs => ?_⟩
  change (rowAt h a = 0 ↔ relationDot h b = 0) ∧ (0 < rowAt h a ↔ 0 < relationDot h b)
  rw [← (hsb h hs).1, ← (hsb h hs).2]
  rcases lt_trichotomy 0 (rowAt h a) with hpos | hz | hneg
  · have hpc := hp h hs hpos
    simp [hpos, hpos.ne', hpc, hpc.ne']
  · have hmem : h ∈ E := List.mem_filter.mpr ⟨all_rows h hs, decide_eq_true hz.symm⟩
    have hr : relationDot h c = 0 := by
      apply (Int.cast_eq_zero (α := ℝ)).mp
      rw [hec, (Fiber.rows_kernel E _).mp ⟨_, rfl⟩ h hmem, mul_zero]
    simp [← hz, hr]
  · have hnc := hp (-h) (by simpa using hs) (by
      simp only [rowAt, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
        neg_pos]; exact hneg)
    have hc' : relationDot h c < 0 := by
      simpa only [relationDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_pos] using hnc
    simp [hneg.ne, hc'.ne, not_lt.mpr hneg.le, not_lt.mpr hc'.le]

/-- Classification and the exact stopping criterion. A box element is encoded
by subtracting one in each coordinate. The score is an explicit signed Laurent
coefficient. The sets U give all minimizers by intersection and already agree
with that set at every sufficiently large order, where all least-score tuples
are optimal. The upper test checks the complete real spaces, with phases in
radians and any integer matrices spanning them. It is eventually successful,
and its first successful positive order suffices. -/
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
      ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (P a = m ↔ U r a)) := by
  intro P m H B f W C L₀ ρ keep V U image spans upper pass
  classical
  have hW (r) (b : B r) : W r b = score (boxFreq b) r := by
    change (-1 : ℤ) ^ r * (sineLaurent (boxFreq b) ^ (2*r)).coeff 0 = _
    rw [laurent_coefficient]
    rfl
  have hC (r) : C r = minimumScore n r := leastConstantTerm_eq n r
  have hkeep (r) (b : B r) :
      keep r b ↔ score (boxFreq b) r ≤ ((2*r+1:ℕ):ℤ)^n * minimumScore n r := by
    change W r b ≤ _ * C r ↔ _
    rw [hW, hC]
  have hV (r) (b : B r) (a) :
      V r b a ↔ ∀ h ∈ equations r (boxFreq b), rowAt h a = 0 := by
    simp only [mem_equations, and_imp]
    rfl
  have hU (r) (a) : U r a ↔ accepted (spaceCandidates n r) a := by
    simp only [accepted, spaceCandidates, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,ha⟩
      exact ⟨_, ⟨b, ⟨mem_tuples _, (hkeep r b).mp hb⟩, rfl⟩, (hV r b a).mp ha⟩
    · rintro ⟨_, ⟨b, ⟨_,hb⟩, rfl⟩, ha⟩
      exact ⟨b, (hkeep r b).mpr hb, (hV r b a).mpr ha⟩
  have span_exists (r) (b : B r) : ∃ K, spans r b n K := by
    refine ⟨Fiber.kernelMatrix (Fiber.rowsMatrix (equations r (boxFreq b))), fun a => ?_⟩
    exact (Fiber.rows_kernel _ a).trans (hV _ _ _).symm
  have space_test (r) (b : B r) (d) (K) (hK : spans r b d K) :
      upper d K ↔ ∀ a, V r b a → P a ≤ m := by
    constructor
    · intro h a ha
      obtain ⟨v,rfl⟩ := (hK a).mpr ha
      apply peak_le_iff.mpr
      intro x
      have he : image d K (fun j => v j * x) = fun i => image d K v i * x := by
        funext i
        simp only [image, Finset.sum_mul, mul_assoc]
      have h' := h (fun j => v j * x)
      rw [he] at h'
      exact h'
    · intro h v
      have hp : peak (image d K v) ≤ m := h _ ((hK _).mp ⟨v,rfl⟩)
      simpa only [wave,mul_one] using (peak_le_iff.mp hp 1)
  have hpass (r) : pass r ↔ upperTest (n := n) r (M n) := by
    rw [upperTest_iff]
    constructor
    · intro h a ha
      obtain ⟨b,hb,hVb⟩ := (hU _ _).mpr ha
      obtain ⟨K,hK⟩ := span_exists r b
      exact (space_test _ _ _ _ hK).mp (h _ hb _ _ hK) a hVb
    · intro h b hb d K hK
      exact (space_test _ _ _ _ hK).mpr fun a ha => h _ ((hU _ _).mp ⟨b,hb,ha⟩)
  have complete (r) (hr : 0 < r) (hp : pass r) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
      P a = m ↔ U r a :=
    (full_classification_at hr ((hpass _).mp hp) ha).trans (hU r a).symm
  have hevent := ((upperTest_eventually hn).and (eventual_optimal_construction hn)).and
    (eventually_gt_atTop (0 : ℕ))
  obtain ⟨R,hR⟩ := eventually_atTop.1 hevent
  have hpass' (r) (hr : R ≤ r) := (hpass r).mpr (hR r hr).1.1
  have hrpos : 0 < R := (hR R le_rfl).2
  refine ⟨?_, ?_, span_exists, space_test, complete, ?_, ?_⟩
  · intro a ha
    exact (optimizer_iff_all_orders hn ha).trans
      (forall_congr' fun r => forall_congr' fun _ => (hU r a).symm)
  · intro r hr b hb
    have hs := (score_threshold_iff _ hr).mp ((hkeep r b).mp hb)
    have hl : L₀ r = L n r := by
      dsimp only [L₀]
      rw [hC, L_eq_integer_formula n r hr]
    rw [hl, sq, mul_assoc]
    exact (momentNorm_bounds _ hr).2.trans (mul_le_mul_of_nonneg_left hs (factor_pos n r).le)
  · refine ⟨R,hrpos,fun r hr => ⟨hpass' _ hr, complete _ (hrpos.trans_le hr) (hpass' _ hr), ?_⟩⟩
    intro b hb
    apply (hR r hr).1.2 b
    rw [hW,hC] at hb
    rw [← winner_moment, momentNorm, momentNorm, moment_eq_score, moment_eq_score]
    exact congrArg (fun z : ℤ => ((1/4:ℝ)^r * (z:ℝ)) ^ (((2*r:ℕ):ℝ)⁻¹)) hb
  · have hne : ∃ r, 0 < r ∧ pass r := ⟨R,hrpos,hpass' R le_rfl⟩
    have hfirst := Nat.find_spec hne
    exact ⟨Nat.find hne, ⟨hfirst, fun _ h => Nat.find_min' hne h⟩,
      complete _ hfirst.1 hfirst.2⟩

end

section

open scoped BigOperators Matrix
open SinSum SinSum.Descent SinSum.Elimination

noncomputable def SinSum.torusSum {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i, ((AddCircle.toCircle (∑ j, B i j • x j) : Circle) : ℂ).im

/-- At the upper level, one admissible circle missing all torsion points
forces a generic equality or an admissible strict improvement. -/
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
      ∃ b < u, ∀ t : UnitAddCircle, SinSum.torusSum B (fun i => w i • t) ≤ b := by
  exact reference_branch hd (RingHom.id ℝ) B v hv hu.ne' hmax hmiss

/-- Formula for the infimum at an admissible matrix node, expressed by
equality of lower bounds. Empty restricted cones impose no condition. -/
theorem SinSum.hyperplane_recurrence {n d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin n) (Fin d) ℤ) {u : ℝ} (hu : 0 < u)
    (hmax : IsGreatest (Set.range (SinSum.torusSum B)) u)
    (hne : ∃ v : Fin d → ℤ, ∀ i, 0 < ∑ j, B i j * v j) :
    let adm := fun v : Fin d → ℤ => ∀ i, 0 < ∑ j, B i j * v j
    let A := fun v : Fin d → ℤ => sSup (Set.range fun x : ℝ =>
      ∑ i, Real.sin (((∑ j, B i j * v j : ℤ):ℝ) * x))
    ∃ E : Finset (Fin d → ℤ), (∀ h ∈ E, h ≠ 0) ∧ ∀ c : ℝ,
      (∀ v, adm v → c ≤ A v) ↔
        c ≤ u ∧ ∀ h ∈ E, ∀ v, adm v → (∑ j, h j * v j) = 0 → c ≤ A v := by
  classical
  intro adm A
  have ub (x) : torusWave B x ≤ u := hmax.2 ⟨x,rfl⟩
  have right (E : Finset (Fin d → ℤ)) (c : ℝ) (hc : ∀ v, adm v → c ≤ A v) :
      c ≤ u ∧ ∀ h ∈ E, ∀ v, adm v → (∑ j, h j * v j) = 0 → c ≤ A v := by
    obtain ⟨v,hv⟩ := hne
    exact ⟨(hc v hv).trans (circle_upper B v u (fun t => ub _)), fun _ _ v h _ => hc v h⟩
  by_cases allHit : ∀ v, adm v → ∃ t : UnitAddCircle,
      (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t = 0) ∧ torusWave B (fun i => v i • t) = u
  · refine ⟨∅,by simp,fun c => ⟨right _ c,fun h v hv => ?_⟩⟩
    obtain ⟨t,_,he⟩ := allHit v hv
    exact h.1.trans (he.ge.trans (circle_bound B v t))
  push Not at allHit
  obtain ⟨v,hv,hmiss⟩ := allHit
  have circle (w : Fin d → ℤ) (t : ℝ) :
      torusWave B (fun i => ((((w i:ℝ)*t):ℝ):UnitAddCircle)) ≤ A w := by
    rw [torusWave_line,← intFreq_eq]
    exact wave_le_peak _ _
  rcases reference_branch hd (RingHom.id ℝ) B v hv hu.ne' ub hmiss with hits | better
  · obtain ⟨E,hE,gen⟩ := hits
    refine ⟨E,hE,fun c => ⟨right E c,fun h w hw => ?_⟩⟩
    by_cases he : ∃ m ∈ E, (∑ j, m j * w j) = 0
    · obtain ⟨m,hm,h0⟩ := he
      exact h.2 m hm w hw h0
    push Not at he
    obtain ⟨t,ht⟩ := gen (fun i => (w i:ℝ)) (fun m hm => by exact_mod_cast he m hm)
    exact h.1.trans (ht.ge.trans (circle w t))
  · obtain ⟨w,hw,b,hb,hwave⟩ := better
    obtain ⟨x,hx⟩ := hmax.1
    obtain ⟨E,hE,cover⟩ := exists_finite_real_open_level (torusWave B) b ⟨x,hb.trans_eq hx.symm⟩
    have inside (z : Fin d → ℤ) (hz : A z ≤ b) : ∃ m ∈ E, (∑ j, m j * z j) = 0 := by
      obtain ⟨m,hm,h0⟩ := cover (fun i => (z i:ℝ)) (fun t => (circle z t).trans hz)
      exact ⟨m,hm,by exact_mod_cast h0⟩
    refine ⟨E,hE,fun c => ⟨right E c,fun h z hz => ?_⟩⟩
    rcases le_total (A z) b with hzb|hbz
    · obtain ⟨m,hm,h0⟩ := inside z hzb
      exact h.2 m hm z hz h0
    · have hwb : A w ≤ b := circle_upper B w b hwave
      obtain ⟨m,hm,h0⟩ := inside w hwb
      exact (h.2 m hm w hw h0).trans (hwb.trans hbz)

end

section

open scoped BigOperators Matrix Polynomial
open Polynomial SinSum SinSum.Mann SinSum.Fiber SinSum.LocalDigits
/-- The coefficients are listed in increasing degree. -/
noncomputable def SinSum.axisPoly (cs : List ℚ) : Polynomial ℚ :=
  cs.foldr (fun a p => Polynomial.C a + Polynomial.X * p) 0

theorem SinSum.axisPoly_eq (cs : List ℚ) :
    SinSum.axisPoly cs = Mann.coefficientPolynomial cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change Polynomial.C c + Polynomial.X * SinSum.axisPoly cs =
      Polynomial.C c + Polynomial.X * Mann.coefficientPolynomial cs
    rw [ih]

def SinSum.axisCertificate (cs : List ℚ) (l u : ℚ) (y : ℝ) : Prop :=
  let ev := fun x : ℝ => Polynomial.aeval (2 * Complex.I * (x:ℂ)) (SinSum.axisPoly cs)
  y ≠ 0 ∧ ev y = 0 ∧ l < u ∧ ev l ≠ 0 ∧ ev u ≠ 0 ∧
    ∀ s : ℝ, ev s = 0 → ((l:ℝ) < s ∧ s < (u:ℝ) ↔ s = y)

theorem SinSum.axisCertificate_exists {y : ℝ} (hy : IsAlgebraic ℚ y) (hne : y ≠ 0) :
    ∃ (cs : List ℚ) (l u : ℚ), SinSum.axisCertificate cs l u y := by
  have hz : aeval (imaginaryValue y) (sineMinpoly y) = 0 := minpoly.aeval ℚ _
  obtain ⟨l,u,sep⟩ := Grid.exists_isolates _ (sineMinpoly_ne_zero hy) y hz
  obtain ⟨cs,hcs⟩ := exists_coefficients (sineMinpoly y)
  refine ⟨cs,l,u,?_⟩
  unfold SinSum.axisCertificate
  rw [axisPoly_eq,hcs]
  exact ⟨hne,hz,sep.bounds,sep.left_ne,sep.right_ne,sep.separates⟩

theorem SinSum.axisData {cs : List ℚ} {l u : ℚ} {y : ℝ} (h : axisCertificate cs l u y) :
    Grid.Isolates (coefficientPolynomial cs) y l u ∧
    y ≠ 0 ∧ aeval (imaginaryValue y) (coefficientPolynomial cs) = 0 := by
  unfold axisCertificate at h
  rw [axisPoly_eq] at h
  exact ⟨⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,h.1,h.2.1⟩

theorem SinSum.toCertified {cs : List ℚ} {l u : ℚ} (h : ∃ y, axisCertificate cs l u y) :
    CertifiedRoot cs l u := by obtain ⟨y,hy⟩ := h; exact ⟨y,axisData hy⟩

def SinSum.torsion_avoidance {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (cs : List ℚ) (l u : ℚ) (h : ∃ y, SinSum.axisCertificate cs l u y) : Bool :=
  Mann.torsionAvoidanceCheck B cs l u (toCertified h)

theorem SinSum.torsion_avoidance_correct {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (cs : List ℚ) (l u : ℚ) {y : ℝ} (cert : SinSum.axisCertificate cs l u y) :
    SinSum.torsion_avoidance B cs l u ⟨y,cert⟩ = true ↔
    ∃ z : Fin d → ℤ, (∀ i, 0 < ∑ j, B i j * z j) ∧
      ¬∃ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t = 0) ∧
        (∑ i, ((AddCircle.toCircle (∑ j, B i j • (z j • t)) : Circle) : ℂ).im) = y := by
  exact torsionAvoidanceCheck_correct B cs l u (toCertified ⟨y,cert⟩) (axisData cert).1 (axisData cert).2.2

abbrev SinSum.fiberCode (d : ℕ) :=
  Σ m : ℕ, Matrix (Fin m) (Fin d) ℤ × ℕ × (Fin m → ℤ) × ℕ

def SinSum.onFiber {d : ℕ} (a : SinSum.fiberCode d) (x : UnitAddTorus (Fin d)) : Prop :=
  ∃ z : UnitAddTorus (Fin d), (a.2.2.2.2:ℤ) • z = x ∧
    ∀ i, ∑ j, a.2.1 i j • z j = a.2.2.2.1 i • (((1/(a.2.2.1:ℝ)):ℝ):UnitAddCircle)

def SinSum.encodeFiber {d : ℕ} (a : Constraint d) : SinSum.fiberCode d :=
  ⟨a.size,(fun i j => a.rows i j),a.order,a.target,Mann.clearing (fun i j => a.rows i j)⟩

def SinSum.torsion_catalogue {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (cs : List ℚ) (l u : ℚ) (h : ∃ y, SinSum.axisCertificate cs l u y) :
    List (SinSum.fiberCode d) :=
  let L := rawHorner B cs
  (buildCatalogue (rawFrequencies L) (patternCheck (rawWeights L))
    (isolatedGridTest B cs l u (toCertified h))).map SinSum.encodeFiber

private theorem phase_annihilated (N : ℕ) (hN : 0 < N) (u : ℤ) :
    (N:ℤ) • Torsion.phase N u = 0 := by
  have he := (Torsion.phase_eq_iff hN ((N:ℤ)*u) 0).mpr (by simp)
  simpa [Torsion.phase,mul_smul] using he

private theorem targets_eq_image {n d : ℕ} {Y : Type*} (A : IMat n d) (P : Pattern (Fin n))
    (f : UnitAddTorus (Fin d) → Y) (c : Y) :
    selectedTargets A P f c = (selectedNumerators A P f c).image
      (fun u i => Torsion.phase (targetDenominator A P) (u i)) := by
  classical
  unfold selectedTargets levelTargets selectedNumerators
  rw [Finset.image_image]
  simp only [torusMap_gridPoint,Function.comp_def]
  rfl

private theorem root_exists (B : ℕ) (hB : 0 < B) (t : UnitAddCircle) :
    ∃ s : UnitAddCircle, (B:ℤ) • s = t := by
  obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico t
  refine ⟨((x/(B:ℝ):ℝ) : UnitAddCircle),?_⟩
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast]
  congr 1
  field_simp


private theorem fiber_scaled_lift {m d : ℕ} {D : IMat m d} {U : IMat d m} {B : ℕ}
    (hu : D*U*D=(B:ℤ) • D) {x : Fin d → ℝ} (hx : modOne (realize D x)=0) :
    ∃ v : Fin d → ℝ, realize D v = 0 ∧ modOne v = (B:ℤ) • modOne x := by
  have hk (i : Fin m) : ∃ k : ℤ, (k:ℝ) = realize D x i := by
    have h := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (show (realize D x i : UnitAddCircle)=0 from congrFun hx i)
    simpa [zsmul_eq_mul] using h
  choose k he using hk
  let v := (B:ℝ) • x - realize U (realize D x)
  have hv : realize D v = 0 := by
    change _ *ᵥ ((B:ℝ) • x - _) = 0
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
    change (B:ℝ) • realize D x - realize D (realize U (realize D x)) = 0
    rw [realize_clearing hu,sub_self]
  have hk' (j : Fin d) : realize U (realize D x) j = ((U *ᵥ k) j : ℝ) := by
    change (∑ i, (U j i:ℝ)*realize D x i) = ((∑ i, U j i*k i : ℤ):ℝ)
    simp [← he]
  refine ⟨v,hv,?_⟩
  funext j
  change (((B:ℝ)*x j - realize U (realize D x) j : ℝ):UnitAddCircle) = (B:ℤ) • (x j : UnitAddCircle)
  rw [hk',AddCircle.coe_sub,← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast]
  have hund : ((((U *ᵥ k) j : ℤ):ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨(U *ᵥ k) j,by simp [zsmul_eq_mul]⟩
  rw [hund, sub_zero]

private theorem fiber_coset {d : ℕ} (a : SinSum.fiberCode d)
    (hk : a.2.2.2.2 = Mann.clearing a.2.1)
    (h : ∃ x, SinSum.onFiber a x ∧ (a.2.2.1:ℤ) • x = 0) :
    ∃ r : UnitAddTorus (Fin d), (a.2.2.1:ℤ) • r = 0 ∧
      ∀ x, SinSum.onFiber a x ↔ ∃ v : Fin d → ℝ,
        (∀ i, ∑ j, (a.2.1 i j:ℝ) * v j = 0) ∧ x = r + (fun j => (v j:UnitAddCircle)) := by
  obtain ⟨r,⟨y,hy,hy'⟩,hr⟩ := h
  let D := a.2.1
  let k := a.2.2.2.2
  have hp : 0 < k := by dsimp only [k]; rw [hk]; exact Mann.clearing_pos D
  have hU : ∃ U : IMat d a.1, D * U * D = (k:ℤ) • D := by
    dsimp only [k]
    rw [hk]
    exact (clearScalar_spec D).2
  obtain ⟨U,hu⟩ := hU
  refine ⟨r,hr,?_⟩
  intro x
  constructor
  · rintro ⟨z,hz,hz'⟩
    choose t _ ht using fun j => AddCircle.eq_coe_Ico ((z-y) j)
    have he : modOne t = z-y := funext ht
    have hker : modOne (realize D t) = 0 := by
      rw [← torusMap_lift,he]
      funext i
      change ∑ j, D i j • (z j - y j) = 0
      simp only [smul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hz' i).trans (hy' i).symm)
    obtain ⟨v,hv,hmod⟩ := fiber_scaled_lift hu hker
    refine ⟨v,fun i => congrFun hv i,?_⟩
    change x = r + modOne v
    rw [hmod,he,smul_sub]
    change (k:ℤ) • z = x at hz
    change (k:ℤ) • y = r at hy
    rw [hz,hy]
    abel
  · rintro ⟨v,hv,hx⟩
    let w := (k:ℝ)⁻¹ • v
    have hw : realize D w = 0 := by
      have hzero : realize D v = 0 := funext hv
      change realize D ((k:ℝ)⁻¹ • v) = 0
      rw [show realize D ((k:ℝ)⁻¹ • v) = (k:ℝ)⁻¹ • realize D v from Matrix.mulVec_smul _ _ _,
        hzero,smul_zero]
    have hmod : (k:ℤ) • modOne w = modOne v := by
      funext j
      change (k:ℤ) • (((k:ℝ)⁻¹ * v j : ℝ) : UnitAddCircle) = (v j : UnitAddCircle)
      rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast,
        mul_inv_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)]
    refine ⟨y + modOne w,?_,?_⟩
    · change (k:ℤ) • (y + modOne w) = x
      change (k:ℤ) • y = r at hy
      rw [smul_add,hy,hmod]
      exact hx.symm
    · have hw' : torusMap D (modOne w) = 0 := by rw [torusMap_lift,hw,modOne_zero]
      intro i
      simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,hy' i]
      exact add_eq_left.mpr (congrFun hw' i)

private theorem fiber_connected {d : ℕ} (a : SinSum.fiberCode d)
    (h : ∃ r : UnitAddTorus (Fin d), (a.2.2.1:ℤ) • r = 0 ∧
      ∀ x, SinSum.onFiber a x ↔ ∃ v : Fin d → ℝ,
        (∀ i, ∑ j, (a.2.1 i j:ℝ) * v j = 0) ∧ x = r + (fun j => (v j:UnitAddCircle))) :
    IsConnected {x | SinSum.onFiber a x} := by
  obtain ⟨r,_,hr⟩ := h
  let K := LinearMap.ker (a.2.1.map ((↑) : ℤ → ℝ)).mulVecLin
  let F (v : K) := r + modOne v.val
  have hc : Continuous F := by
    apply continuous_pi
    intro j
    change Continuous fun v : K => r j + ((v.val j : ℝ) : UnitAddCircle)
    exact continuous_const.add ((AddCircle.continuous_mk' (1:ℝ)).comp
      ((continuous_apply j).comp continuous_subtypeVal))
  have heq : {x | SinSum.onFiber a x} = Set.range F := by
    ext x
    rw [Set.mem_ofPred_eq,hr]
    constructor
    · rintro ⟨v,hv,hx⟩
      exact ⟨⟨v,show realize a.2.1 v = 0 from funext hv⟩,hx.symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,fun i => congrFun (show realize a.2.1 v.val = 0 from v.property) i,rfl⟩
  rw [heq]
  exact isConnected_range hc

private theorem fiber_geometry {d : ℕ} (b : Constraint d)
    (h : ∃ x, SinSum.onFiber (SinSum.encodeFiber b) x ∧ (b.order:ℤ) • x = 0) :
    let a := SinSum.encodeFiber b
    IsConnected {x | SinSum.onFiber a x} ∧
      ∃ r : UnitAddTorus (Fin d), (a.2.2.1:ℤ) • r = 0 ∧
        ∀ x, SinSum.onFiber a x ↔ ∃ v : Fin d → ℝ,
          (∀ i, ∑ j, (a.2.1 i j:ℝ) * v j = 0) ∧ x = r + (fun j => (v j:UnitAddCircle)) := by
  have coset := fiber_coset (SinSum.encodeFiber b) rfl h
  exact ⟨fiber_connected _ coset,coset⟩

set_option maxHeartbeats 1200000 in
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
    (∀ x, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • x = 0) → W x = y → ∃ a ∈ F, SinSum.onFiber a x) := by
  classical
  intro F W
  let L := rawHorner B cs
  let A := rawFrequencies L
  let c := rawWeights L
  let valid := patternCheck c
  let test := isolatedGridTest B cs l u (toCertified ⟨y,cert⟩)
  obtain ⟨sep,_,hy⟩ := axisData cert
  have hp : coefficientPolynomial cs≠0 := by intro h; exact sep.left_ne (by rw [h,map_zero])
  have ht : ∀ P hv v he, test P hv v he = true ↔
      torusWave B ((clearing (equationRows A P):ℤ) • gridPoint v) = y := by
    intro P hv v he
    change Grid.compare (targetDenominator A P) (gridDir B A P v) l u _ = true ↔ _
    rw [Grid.compare_root_spec (targetDenominator_pos A P) (gridDir B A P v) sep
      (gridRoot B cs P ((valid_block _ P).mp hv) v he)]
    unfold gridDir
    rw [Grid.grid_torusWave]
  have mem := mem_buildCatalogue c A (torusWave B) y valid (valid_block c) test ht
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨P,hP,u,hu,rfl⟩ := (mem b).mp hb
    let D := equationRows A P
    let k := clearing D
    let N := targetDenominator A P
    have hn := targetDenominator_pos A P
    refine ⟨hn,clearing_pos D,?_,?_⟩
    · apply fiber_geometry
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hu
      refine ⟨(k:ℤ) • gridPoint r,⟨gridPoint r,rfl,?_⟩,?_⟩
      · intro i
        exact congrFun (torusMap_gridPoint D r) i
      · change (N:ℤ) • ((k:ℤ) • gridPoint r) = 0
        have hh : (N:ℤ) • gridPoint r = 0 := funext fun i => phase_annihilated N hn (r i).val
        rw [smul_comm,hh,smul_zero]
    · rintro x ⟨z,rfl,hz⟩
      have hz' : torusMap D z ∈ selectedTargets A P (torusWave B) y := by
        rw [targets_eq_image A P (torusWave B) y]
        exact Finset.mem_image.mpr ⟨u,hu,(funext hz).symm⟩
      exact ((selectedTarget_iff c A P hP (torusWave B) y (raw_finite_image B cs hp) z).mp hz').2
  · intro x hx hxy
    have hx' : torusWave B x = y := hxy
    obtain ⟨P,hP,hxP⟩ := (torus_zero_iff c A x hx).mp
      ((rational_row_evaluation B cs x).trans (hx' ▸ hy))
    let D := equationRows A P
    choose z hz using fun i => root_exists _ (clearing_pos D) (x i)
    have he : (clearing D:ℤ) • z = x := funext hz
    have hw := (selectedTarget_iff c A P hP (torusWave B) y (raw_finite_image B cs hp) z).mpr
      (by rw [show equationRows A P = D from rfl,he]; exact ⟨hxP,hx'⟩)
    rw [targets_eq_image A P (torusWave B) y] at hw
    obtain ⟨u,hu,heq⟩ := Finset.mem_image.mp hw
    exact ⟨encodeFiber (catalogueEntry A P u),List.mem_map.mpr
      ⟨_,(mem _).mpr ⟨P,hP,u,hu,rfl⟩,rfl⟩,z,he,fun i => congrFun heq.symm i⟩

end

section

open scoped BigOperators
open SinSum SinSum.Moments


theorem SinSum.rationalPoly_eq (cs : List ℚ) :
    SinSum.rationalPoly cs = Mann.coefficientPolynomial cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change Polynomial.C c + Polynomial.X * SinSum.rationalPoly cs =
      Polynomial.C c + Polynomial.X * Mann.coefficientPolynomial cs
    rw [ih]

/-- The maximum over real phases, measured in turns. -/
noncomputable def SinSum.matrixPeak {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) : ℝ :=
  sSup (Set.range fun v : Fin d → ℝ =>
    ∑ i, Real.sin ((∑ j, (B i j : ℝ) * v j) * (2 * Real.pi)))

private theorem matrix_range {n d : ℕ} (B : IMat n d) :
    Set.range (fun v : Fin d → ℝ => ∑ i, Real.sin ((∑ j, (B i j : ℝ) * v j) * (2 * Real.pi))) =
    Set.range (torusWave B) := by
  have line (v : Fin d → ℝ) :
      torusWave B (fun i => (v i : UnitAddCircle)) = wave (realize B v) (2 * Real.pi) := by
    simpa only [mul_one] using torusWave_line B v 1
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,line v⟩
  · rintro ⟨θ,rfl⟩
    choose v _ he using fun i => AddCircle.eq_coe_Ico (θ i)
    exact ⟨v,(line v).symm.trans (congrArg (torusWave B) (funext he))⟩

theorem SinSum.matrixPeak_eq {n d : ℕ} (B : IMat n d) :
    SinSum.matrixPeak B = TorusGrid.maximum B :=
  congrArg sSup (matrix_range B)

/-- A polynomial and an isolating interval computed from the matrix alone. -/
def SinSum.matrix_peak_data {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) : List ℚ × ℚ × ℚ :=
  let h := Eliminant.annihilator_spec B
  (Eliminant.annihilator B, RootInterval.isolate _ (TorusGrid.windows B) h.1
    ⟨_, TorusGrid.windows_maximum B, h.2⟩)

theorem SinSum.matrix_peak_data_correct {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) :
    let out := SinSum.matrix_peak_data B
    let p := SinSum.rationalPoly out.1
    let m := SinSum.matrixPeak B
    (∃ v : Fin d → ℝ, ∑ i, Real.sin ((∑ j, (B i j : ℝ) * v j) * (2 * Real.pi)) = m) ∧
    p ≠ 0 ∧ Polynomial.aeval m p = 0 ∧ (out.2.1 : ℝ) < m ∧ m < (out.2.2 : ℝ) ∧
    ∀ z : ℝ, z ∈ Set.Icc (out.2.1 : ℝ) (out.2.2 : ℝ) → Polynomial.aeval z p = 0 → z = m := by
  dsimp only [SinSum.matrix_peak_data]
  rw [SinSum.rationalPoly_eq, SinSum.matrixPeak_eq]
  have h := Eliminant.annihilator_spec B
  refine ⟨?_, h.1, h.2, RootInterval.isolate_spec _ _ h.1 ⟨_, TorusGrid.windows_maximum B, h.2⟩
    (TorusGrid.windows_maximum B) h.2⟩
  have att := (TorusGrid.greatest B).1
  rw [← matrix_range] at att
  exact att

/-- Comparison of any two integer matrix maxima, including exact equality. -/
def SinSum.matrix_compare {n d r e : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (C : Matrix (Fin r) (Fin e) ℤ) : Ordering :=
  TorusGrid.compareMaxima B C _ _ (Eliminant.annihilator_spec B) (Eliminant.annihilator_spec C)

theorem SinSum.matrix_compare_correct {n d r e : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (C : Matrix (Fin r) (Fin e) ℤ) :
    SinSum.matrix_compare B C =
      if SinSum.matrixPeak B < SinSum.matrixPeak C then .lt
      else if SinSum.matrixPeak C < SinSum.matrixPeak B then .gt else .eq := by
  rw [SinSum.matrixPeak_eq, SinSum.matrixPeak_eq]
  exact TorusGrid.compareMaxima_spec B C _ _
    (Eliminant.annihilator_spec B) (Eliminant.annihilator_spec C)

/-- Along an admissible line the entire peak is already attained. -/
theorem SinSum.line_return {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin 1) ℤ) (v : Fin 1 → ℝ)
    (hp : ∀ i, 0 < ∑ j, (B i j : ℝ) * v j) :
    sSup (Set.range fun x : ℝ => ∑ i, Real.sin ((∑ j, (B i j : ℝ) * v j) * x)) =
      SinSum.matrixPeak B := by
  rw [SinSum.matrixPeak_eq]
  exact ManuscriptDepth.admissible_line_return hn B v hp

/-- Geometric depth counts edges and retains a strictly positive endpoint. -/
theorem SinSum.strict_descent_depth {n k : ℕ} (hn : 0 < n)
    (V : ℕ → Submodule ℝ (Fin n → ℝ)) (step : ∀ j < k, V (j + 1) < V j)
    (hadm : ∃ a ∈ V k, ∀ i, 0 < a i) : k ≤ n - 1 := by
  exact ManuscriptDepth.strict_subspace_depth_le hn V step hadm


theorem SinSum.levelData_iff {m : ℕ} {g : Fin (m + 1) → ℚ} {l u : ℚ}
    {p : List ℚ} {s t : ℚ} {c : ℝ} :
    SinSum.levelData g l u p s t c ↔ 0 < c ∧ OrderedRoot.RootCertificate g l u c ∧
      Polynomial.aeval (Mann.imaginaryValue c) (Mann.coefficientPolynomial p) = 0 ∧
      Grid.Isolates (Mann.coefficientPolynomial p) c s t := by
  unfold SinSum.levelData
  rw [SinSum.rationalPoly_eq]
  constructor
  · rintro ⟨hc, ⟨a,b,d,e,f⟩, hz, i,j,k,h⟩
    exact ⟨hc, ⟨a,b,d,e,f⟩, hz, ⟨i,j,k,h⟩⟩
  · rintro ⟨hc, ⟨a,b,d,e,f⟩, hz, ⟨i,j,k,h⟩⟩
    exact ⟨hc, ⟨a,b,d,e,f⟩, hz, i,j,k,h⟩

theorem SinSum.level_data_exists (c : ℝ) (hc : 0 < c) (ha : IsAlgebraic ℚ c) :
    ∃ (m : ℕ) (g : Fin (m + 1) → ℚ) (l u : ℚ) (p : List ℚ) (s t : ℚ),
      SinSum.levelData g l u p s t c := by
  obtain ⟨m,g,l,u,h⟩ := OrderedRoot.exists_rootCertificate c ha
  obtain ⟨P,hP,hz⟩ := Mann.imaginary_algebraic ha
  obtain ⟨p,rfl⟩ := Mann.exists_coefficients P
  obtain ⟨s,t,sep⟩ := Grid.exists_isolates _ hP c hz
  exact ⟨m,g,l,u,p,s,t,levelData_iff.mpr ⟨hc,h,hz,sep⟩⟩

theorem SinSum.levelRoot {m : ℕ} {g : Fin (m + 1) → ℚ} {l u : ℚ} {p : List ℚ} {s t : ℚ}
    (h : ∃ c, SinSum.levelData g l u p s t c) : Mann.CertifiedRoot p s t := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨hp,_,hz,sep⟩ := levelData_iff.mp hc
  exact ⟨c,sep,hp.ne',hz⟩

def SinSum.levelArithmetic {m : ℕ} {g : Fin (m + 1) → ℚ} {l u : ℚ} {p : List ℚ} {s t : ℚ}
    (h : ∃ c, SinSum.levelData g l u p s t c) : RawLower.Arithmetic m :=
  ⟨g, l, u, fun v => decide (OrderedRoot.vectorSign g v l u
    (h.imp fun _ hc => (levelData_iff.mp hc).2.1) = .gt)⟩

private theorem levelArithmetic_valid {m : ℕ} {g : Fin (m + 1) → ℚ} {l u : ℚ}
    {p : List ℚ} {s t : ℚ} {c : ℝ} (h : SinSum.levelData g l u p s t c) :
    RawLower.Valid (levelArithmetic (g := g) (l := l) (u := u) (p := p) (s := s) (t := t)
      ⟨c,h⟩) c := by
  have cert := (levelData_iff.mp h).2.1
  have b := OrderedRoot.box_bounds g l u c cert 0
  refine ⟨cert.root, b.2.1, b.2.2.1, ?_,
    fun z hz => (OrderedRoot.complex_range g l u c cert).mpr hz⟩
  intro v
  simp only [levelArithmetic, decide_eq_true_eq, OrderedRoot.vectorSign_spec g v l u c cert,
    compare_gt_iff_gt]

/-- A finite test on rational and integer data. With no depth limit it runs to
dimension zero. With a limit it returns the fallback flag on premature exhaustion. -/
def SinSum.depth_check {m : ℕ} (g : Fin (m + 1) → ℚ) (l u : ℚ) (p : List ℚ) (s t : ℚ)
    (h : ∃ c, SinSum.levelData g l u p s t c) (n cap : ℕ) (flag : Bool)
    (limit : Option ℕ) (d : ℕ) (B : Matrix (Fin n) (Fin d) ℤ) : Bool :=
  match limit with
  | none => RawLower.bounded (levelArithmetic h) p s t (levelRoot h) cap d B
  | some f => RawLower.checkWithDepth (levelArithmetic h) p s t (levelRoot h) cap flag f d B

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
        (∀ i, 0 < b i) → c ≤ peak b := by
  have h : ∃ x, SinSum.levelData g l u p s t x := ⟨c,hc⟩
  have valid := levelArithmetic_valid hc
  obtain ⟨hp,_,hz,sep⟩ := levelData_iff.mp hc
  refine ⟨fun cap flag f d hf B => RawLower.checkWithDepth_eq_bounded hn (levelArithmetic h)
    p s t (levelRoot h) cap flag f d hf B,
    RawLower.lowerCheckDepth_iff hn valid hp.ne' p s t (levelRoot h) sep hz, ?_⟩
  intro d B
  have eqn (cap : ℕ) := RawLower.checkWithDepth_eq_bounded hn (levelArithmetic h) p s t
    (levelRoot h) cap false (d-1) d le_rfl B
  constructor
  · rintro ⟨cap,hcap⟩
    exact (RawLower.bounded_sound valid p s t (levelRoot h) sep hz cap B
      ((eqn cap).symm.trans hcap)).sound
  · intro hl
    obtain ⟨cap,hcap⟩ := RawLower.bounded_complete hn valid hp.ne' p s t (levelRoot h) sep hz B hl
    exact ⟨cap,(eqn cap).trans hcap⟩

/-- Local alternatives. One alternative succeeds if every child matrix in its
list succeeds. The empty list of children certifies a leaf. -/
def SinSum.finite_nodes {m : ℕ} (g : Fin (m + 1) → ℚ) (l u : ℚ) (p : List ℚ) (s t : ℚ)
    (h : ∃ c, SinSum.levelData g l u p s t c) (n cap d : ℕ)
    (B : Matrix (Fin n) (Fin (d + 1)) ℤ) : List (List (Matrix (Fin n) (Fin d) ℤ)) :=
  if Mann.torsionAvoidanceCheck B p s t (levelRoot h) = false then [[]] else
    (List.range cap).filterMap fun k =>
      (RawLower.checkedCode (levelArithmetic h) B k).map fun cuts =>
        cuts.map fun a => B * cutMatrix a.row a.pivot

private theorem node_step {m : ℕ} {g : Fin (m + 1) → ℚ} {l u : ℚ} {p : List ℚ} {s t : ℚ}
    (h : ∃ c, SinSum.levelData g l u p s t c) {n : ℕ} (cap : ℕ) {d : ℕ}
    (B : IMat n (d + 1)) (q : IMat n d → Bool) :
    RawLower.depthStep (levelArithmetic h) p s t (levelRoot h) cap B
      (fun a => q (B * cutMatrix a.row a.pivot)) =
    (SinSum.finite_nodes g l u p s t h n cap d B).any (fun L => L.all q) := by
  unfold RawLower.depthStep SinSum.finite_nodes
  split
  · rfl
  · induction List.range cap with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.any_cons, List.filterMap_cons]
      cases e : RawLower.checkedCode (levelArithmetic h) B b <;>
        simp [ih, List.all_map, Function.comp_def]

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
       Function.Injective (fun v : Fin d → ℝ => fun i => ∑ j, (C i j : ℝ) * v j)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f B
    cases f <;> rfl
  · intro f B
    have eqn := node_step h cap B (fun _ => true)
    have aux (L : List (IMat n 0)) : L.all (fun _ => true) = true := by simp
    simp only [aux] at eqn
    cases f <;> exact eqn
  · intro d B
    rfl
  · intro f d B
    exact node_step h cap B (SinSum.depth_check g l u p s t h n cap flag (some f) (d + 1))
  · intro d B L hL C hC
    unfold SinSum.finite_nodes at hL
    split at hL
    · obtain rfl := List.mem_singleton.mp hL
      simp at hC
    · obtain ⟨k,_,he⟩ := List.mem_filterMap.mp hL
      cases e : RawLower.checkedCode (levelArithmetic h) B k with
      | none => simp [e] at he
      | some cuts =>
        simp only [e, Option.map_some, Option.some.injEq] at he
        subst L
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hC
        refine ⟨a.row, fun hz => a.nz (congrFun hz a.pivot), ?_, ?_⟩
        · change Set.range (realize (B * cutMatrix a.row a.pivot)) =
            (realize B) '' {v | ∑ j, (a.row j : ℝ) * v j = 0}
          rw [← ManuscriptDepth.cut_range a, ← Set.range_comp]
          exact congrArg Set.range (funext <| realize_comp _ _)
        · change Function.Injective (realize B) →
            Function.Injective (realize (B * cutMatrix a.row a.pivot))
          intro hB x y hxy
          rw [realize_comp, realize_comp] at hxy
          exact ManuscriptDepth.cut_injective a (hB hxy)

/- Keep the witnesses that spaceCandidates projects away. -/
def SinSum.pairedSystems (n r : ℕ) : List (List (Fin n → ℤ) × (Fin n → ℕ)) :=
  ((tuples (height n r - 1) n).filter (fun b =>
    decide (score (boxFreq b) r ≤ ((2*r+1:ℕ):ℤ)^n * minimumScore n r))).map
      (fun b => (equations r (boxFreq b), boxFreq b))

private theorem pairedSystems_fst (n r : ℕ) :
    (pairedSystems n r).map Prod.fst = spaceCandidates n r := by
  rw [pairedSystems, List.map_map]
  rfl

private theorem pairedSystems_spec {n r : ℕ} (sol : List (Fin n → ℤ) × (Fin n → ℕ))
    (hs : sol ∈ pairedSystems n r) :
    (∀ i, 0 < sol.2 i) ∧ ∀ h ∈ sol.1, rowAt h (ofNat sol.2) = 0 := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
  refine ⟨fun _ => Nat.zero_lt_succ _, ?_⟩
  intro h hh
  rw [rowAt_ofNat, ((mem_equations (boxFreq b) h).mp hh).2, Int.cast_zero]

def SinSum.solverOrder (n : ℕ) (hn : 0 < n) : ℕ :=
  let r := FiniteOptimizer.solve n hn
  classificationOrder hn
    (SymbolicSolution.upperCheck Eliminant.annihilator Eliminant.annihilator_spec r.frequencies)
    (SymbolicSolution.upperCheck_correct Eliminant.annihilator Eliminant.annihilator_spec
      r.frequencies (FiniteOptimizer.solve_correct n hn).2.1)

/-- A single algorithm for all positive n. Each returned equation system comes
with its own positive integer solution. -/
def SinSum.exact_algorithm (n : ℕ) (hn : 0 < n) :
    (Fin n → ℕ) × List ℚ × ℚ × ℚ × List (List (Fin n → ℤ) × (Fin n → ℕ)) :=
  let r := FiniteOptimizer.solve n hn
  (r.frequencies, r.coefficients, r.lower, r.upper, pairedSystems n (solverOrder n hn))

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
      ∀ h ∈ s.1, ∑ i, (h i : ℝ) * (s.2 i : ℝ) = 0 := by
  let systems := pairedSystems n (solverOrder n hn)
  have hh := SymbolicSolution.classify_correct hn Eliminant.annihilator Eliminant.annihilator_spec
  obtain ⟨hb,hm,hp,hl,hu,hz,huq⟩ := hh.1
  have geom (a : Fin n → ℝ) (ha : Positive a) :
      peak a = M n ↔ ∃ s ∈ systems, ∀ h ∈ s.1, rowAt h a = 0 := by
    have eqn : peak a = M n ↔ accepted (systems.map Prod.fst) a := by
      rw [show systems.map Prod.fst = _ from pairedSystems_fst n (solverOrder n hn)]
      exact hh.2 a ha
    rw [eqn]
    constructor
    · rintro ⟨L,hL,h⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hL
      exact ⟨s,hs,h⟩
    · rintro ⟨s,hs,h⟩
      exact ⟨s.1,List.mem_map.mpr ⟨s,hs,rfl⟩,h⟩
  dsimp only [SinSum.exact_algorithm]
  rw [SinSum.rationalPoly_eq]
  refine ⟨hb,hm,hp,hl,hu,hz,huq,geom,?_⟩
  intro s hs
  obtain ⟨hpos,hrows⟩ := pairedSystems_spec s hs
  exact ⟨hpos, (geom (ofNat s.2) (fun i => Nat.cast_pos.mpr (hpos i))).mpr
    ⟨s,hs,hrows⟩, hrows⟩

/-- Decode successive positive entries by reversing the natural pairing function. -/
def SinSum.solverCandidate : (n : ℕ) → ℕ → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n + 1, k => Fin.cons (k.unpair.1 + 1) (SinSum.solverCandidate n k.unpair.2)

private theorem solverCandidate_eq (n k : ℕ) :
    SinSum.solverCandidate n k = decodeTuple n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [SinSum.solverCandidate, decodeTuple, ih]

/-- The optimizer's own local-cap test, with an optional edge budget. -/
def SinSum.solver_test (n : ℕ) (hn : 0 < n) (k cap : ℕ) (flag : Bool) (limit : Option ℕ) : Bool :=
  let a := decodeTuple n k
  let D := TuplePolynomial.peakCode a
  let cert := TorusGrid.LevelCode.certified (TuplePolynomial.peakCode_spec a)
    (FiniteOptimizer.positive_at hn k)
  match limit with
  | none => RawLower.lowerCheck n (FiniteOptimizer.arithmetic a) D.coeffs D.lower D.upper cert cap
  | some f => RawLower.checkWithDepth (FiniteOptimizer.arithmetic a) D.coeffs D.lower D.upper
      cert cap flag f n (1 : IMat n n)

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
      (SinSum.exact_algorithm n hn).1 = SinSum.solverCandidate n z.unpair.1 := by
  simp only [solverCandidate_eq]
  refine ⟨decodeTuple_pos n, fun b hb => exists_code b hb, ?_, ?_, ?_⟩
  · intro k cap flag f hf
    let a := decodeTuple n k
    let D := TuplePolynomial.peakCode a
    exact RawLower.checkWithDepth_eq_bounded hn (FiniteOptimizer.arithmetic a)
      D.coeffs D.lower D.upper (TorusGrid.LevelCode.certified (TuplePolynomial.peakCode_spec a)
        (FiniteOptimizer.positive_at hn k)) cap flag f n hf 1
  · intro k
    have le : M n ≤ peak (ofNat (decodeTuple n k)) :=
      M_le_peak (fun i => Nat.cast_pos.mpr (decodeTuple_pos n k i))
    exact (FiniteOptimizer.test_complete hn k).trans ⟨fun h => h.antisymm le, fun h => h.le⟩
  · have ex := OptimizerSearch.acceptance_exists n (FiniteOptimizer.test hn)
      (FiniteOptimizer.test_complete hn)
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_, rfl⟩
    intro j hj
    exact Bool.eq_false_iff.mpr (Nat.find_min ex hj)

end

section

open scoped BigOperators Matrix
open SinSum SinSum.Moments

/-- A path of k hyperplane restrictions from the n by n identity to an
n by e integer matrix. Each step eliminates a pivot p with nonzero coefficient.
The free coordinates are multiplied by the pivot coefficient to clear denominators. -/
def SinSum.matrixCutPath (n : ℕ) : (k e : ℕ) → Matrix (Fin n) (Fin e) ℤ → Prop
  | 0, e, C => e = n ∧ ∀ i j, C i j = if i.val = j.val then 1 else 0
  | k + 1, e, C =>
      ∃ B : Matrix (Fin n) (Fin (e + 1)) ℤ, SinSum.matrixCutPath n k (e + 1) B ∧
        ∃ (h : Fin (e + 1) → ℤ) (p : Fin (e + 1)), h p ≠ 0 ∧
          C = B * (show Matrix (Fin (e + 1)) (Fin e) ℤ from
            fun i j => if i = p then -h (p.succAbove j)
                       else if i = p.succAbove j then h p else 0)

private theorem matrixCutPath_iff {n e k : ℕ} (C : IMat n e) :
    SinSum.matrixCutPath n k e C ↔ ManuscriptDepth.CutPath (1 : IMat n n) C k := by
  constructor
  · induction k generalizing e with
    | zero =>
      rw [SinSum.matrixCutPath]
      rintro ⟨rfl,h⟩
      have he : C = 1 := by
        ext i j
        simpa only [Matrix.one_apply, Fin.ext_iff] using h i j
      subst C
      exact .root
    | succ k ih =>
      rw [SinSum.matrixCutPath]
      rintro ⟨B,hB,h,p,hp,rfl⟩
      exact (ih B hB).step ⟨h,p,hp⟩
  · intro path
    induction path with
    | root =>
      rw [SinSum.matrixCutPath]
      exact ⟨rfl,fun i j => by simp only [Matrix.one_apply, Fin.ext_iff]⟩
    | step _ a ih =>
      rw [SinSum.matrixCutPath]
      exact ⟨_,ih,a.row,a.pivot,a.nz,rfl⟩

/-- Each edge removes exactly one real dimension. An endpoint containing a
strictly positive tuple still has positive dimension. -/
theorem SinSum.matrix_cut_path {n e k : ℕ} (hn : 0 < n)
    (C : Matrix (Fin n) (Fin e) ℤ) (path : SinSum.matrixCutPath n k e C) :
    e + k = n ∧
    Function.Injective (fun v : Fin e → ℝ => fun i => ∑ j, (C i j : ℝ) * v j) ∧
    Module.finrank ℝ (LinearMap.range (C.map ((↑) : ℤ → ℝ)).mulVecLin) = e ∧
    ((∃ v : Fin e → ℝ, ∀ i, 0 < ∑ j, (C i j : ℝ) * v j) → 0 < e ∧ k ≤ n - 1) := by
  have p := (matrixCutPath_iff C).mp path
  have hi : Function.Injective (realize (1 : IMat n n)) := by
    intro a b h
    simpa only [realize_one] using h
  exact ⟨p.dimension_count,p.keeps_injectivity hi,p.root_finrank,
    fun h => ⟨ManuscriptDepth.dimension_pos hn C h,(ManuscriptDepth.root_depth_le hn p h).2⟩⟩

/-- Boolean upper test applied to every retained matrix, using the computed
integer optimum and the exact annihilator procedure. -/
def SinSum.classification_pass (n : ℕ) (hn : 0 < n) (r : ℕ) : Bool :=
  let a := FiniteOptimizer.solve n hn
  coverStop
    (SymbolicSolution.upperCheck Eliminant.annihilator Eliminant.annihilator_spec a.frequencies) r

/-- The positive order actually selected by the uniform classification algorithm. -/
def SinSum.classification_order (n : ℕ) (hn : 0 < n) : ℕ :=
  let a := FiniteOptimizer.solve n hn
  classificationOrder hn
    (SymbolicSolution.upperCheck Eliminant.annihilator Eliminant.annihilator_spec a.frequencies)
    (SymbolicSolution.upperCheck_correct Eliminant.annihilator Eliminant.annihilator_spec
      a.frequencies (FiniteOptimizer.solve_correct n hn).2.1)

/-- The computed order is the first positive order at which every retained
space passes the upper test, and the union at that order is exact on the positive
orthant. A box index j represents the frequency j+1. -/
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
    ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (P a = m ↔ U k a) := by
  intro P m H B f W C keep V U image spans upper pass k
  classical
  have hW (r) (b : B r) : W r b = score (boxFreq b) r := by
    change (-1 : ℤ) ^ r * (sineLaurent (boxFreq b) ^ (2*r)).coeff 0 = _
    rw [laurent_coefficient]
    rfl
  have hC (r) : C r = minimumScore n r := leastConstantTerm_eq n r
  have hkeep (r) (b : B r) :
      keep r b ↔ score (boxFreq b) r ≤ ((2*r+1:ℕ):ℤ)^n * minimumScore n r := by
    change W r b ≤ _ * C r ↔ _
    rw [hW, hC]
  have hV (r) (b : B r) (a) :
      V r b a ↔ ∀ h ∈ equations r (boxFreq b), rowAt h a = 0 := by
    simp only [mem_equations, and_imp]
    rfl
  have hU (r) (a) : U r a ↔ accepted (spaceCandidates n r) a := by
    simp only [accepted, spaceCandidates, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,ha⟩
      exact ⟨_, ⟨b, ⟨mem_tuples _, (hkeep r b).mp hb⟩, rfl⟩, (hV r b a).mp ha⟩
    · rintro ⟨_, ⟨b, ⟨_,hb⟩, rfl⟩, ha⟩
      exact ⟨b, (hkeep r b).mpr hb, (hV r b a).mpr ha⟩
  have span_exists (r) (b : B r) : ∃ K, spans r b n K := by
    refine ⟨Fiber.kernelMatrix (Fiber.rowsMatrix (equations r (boxFreq b))), fun a => ?_⟩
    exact (Fiber.rows_kernel _ a).trans (hV _ _ _).symm
  have space_test (r) (b : B r) (d) (K) (hK : spans r b d K) :
      upper d K ↔ ∀ a, V r b a → P a ≤ m := by
    constructor
    · intro h a ha
      obtain ⟨v,rfl⟩ := (hK a).mpr ha
      apply peak_le_iff.mpr
      intro x
      have he : image d K (fun j => v j * x) = fun i => image d K v i * x := by
        funext i
        simp only [image, Finset.sum_mul, mul_assoc]
      have h' := h (fun j => v j * x)
      rw [he] at h'
      exact h'
    · intro h v
      have hp : peak (image d K v) ≤ m := h _ ((hK _).mp ⟨v,rfl⟩)
      simpa only [wave,mul_one] using (peak_le_iff.mp hp 1)
  have hpass (r) : pass r ↔ upperTest (n := n) r (M n) := by
    rw [upperTest_iff]
    constructor
    · intro h a ha
      obtain ⟨b,hb,hVb⟩ := (hU _ _).mpr ha
      obtain ⟨K,hK⟩ := span_exists r b
      exact (space_test _ _ _ _ hK).mp (h _ hb _ _ hK) a hVb
    · intro h b hb d K hK
      exact (space_test _ _ _ _ hK).mpr fun a ha => h _ ((hU _ _).mp ⟨b,hb,ha⟩)
  have complete (r) (hr : 0 < r) (hp : pass r) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
      P a = m ↔ U r a :=
    (full_classification_at hr ((hpass _).mp hp) ha).trans (hU r a).symm
  let a := FiniteOptimizer.solve n hn
  let test := SymbolicSolution.upperCheck Eliminant.annihilator Eliminant.annihilator_spec a.frequencies
  have correct := SymbolicSolution.upperCheck_correct Eliminant.annihilator Eliminant.annihilator_spec
    a.frequencies (FiniteOptimizer.solve_correct n hn).2.1
  have ex := coverStop_exists hn test correct
  have iff_pass (r : ℕ) : coverStop test r = true ↔ pass r :=
    (coverStop_spec test correct).trans (hpass r).symm
  have first : IsLeast {r : ℕ | 0 < r ∧ pass r} k := by
    refine ⟨⟨Nat.zero_lt_succ (Nat.find ex), (iff_pass _).mp (Nat.find_spec ex)⟩, ?_⟩
    rintro (_ | r) ⟨hr,hp⟩
    · exact (lt_irrefl 0 hr).elim
    · exact Nat.succ_le_succ (Nat.find_min' ex ((iff_pass _).mpr hp))
  exact ⟨iff_pass, first, fun _ hr => first.unique hr, complete k first.1.1 first.1.2⟩

end

section

open scoped BigOperators Topology
open Filter SinSum SinSum.Moments

noncomputable section

namespace SinSum.Mean

private def e (u t : ℝ) : ℂ := Complex.exp (Complex.I * (u:ℂ) * t)

private def av (f : ℝ → ℂ) (T : ℝ) := (∫ t in (0:ℝ)..T, f t) / T

private theorem char_limit (u : ℝ) :
    Tendsto (av (e u)) atTop (𝓝 (if u = 0 then 1 else 0)) := by
  by_cases hu : u = 0
  · subst u
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    simp [av, e, Complex.real_smul, hT.ne']
  rw [ite_eq_right hu, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    ((tendsto_const_nhds (x := (2:ℝ) / ‖Complex.I * u‖)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hc : Complex.I * (u:ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu)
  unfold av e
  rw [integral_exp_mul_complex hc, norm_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by simp [Complex.norm_exp]; norm_num)

private theorem sum_limit {n : ℕ} (c : Fin n → ℂ) (u : Fin n → ℝ) :
    Tendsto (av fun t => ∑ j, c j * e (u j) t) atTop
      (𝓝 (∑ j, if u j = 0 then c j else 0)) := by
  have h (j : Fin n) : Tendsto (fun T => c j * av (e (u j)) T) atTop
      (𝓝 (if u j = 0 then c j else 0)) := by
    simpa [mul_ite] using (char_limit (u j)).const_mul (c j)
  apply (tendsto_finsetSum Finset.univ (fun j _ => h j)).congr
  intro T
  have hcont (j : Fin n) : Continuous (fun t => c j * e (u j) t) := by unfold e; fun_prop
  unfold av
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable _ _),
    Finset.sum_div]
  simp only [intervalIntegral.integral_const_mul, mul_div_assoc]

private def twist {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (u t : ℝ) : ℂ :=
  (wave a t : ℂ)^k * e u t

private theorem twist_step {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (u : ℝ) :
    twist a (k+1) u = fun t => ∑ i, (Complex.I/2) *
      (twist a k (u - a i) t - twist a k (u + a i) t) := by
  funext t
  change (wave a t : ℂ)^(k+1) * e u t = _
  have he : (wave a t : ℂ) = ∑ i, (Complex.I/2) * (e (-a i) t - e (a i) t) := by
    unfold wave
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul]
    unfold e
    rw [Complex.ofReal_neg, show -(↑(a i) * (t:ℂ)) * Complex.I =
      Complex.I * -↑(a i) * (t:ℂ) by ring, show ↑(a i) * (t:ℂ) * Complex.I =
      Complex.I * ↑(a i) * (t:ℂ) by ring]
    ring
  rw [pow_succ,he,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← he]
  simp only [twist, e, sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_neg,
    mul_add, add_mul, Complex.exp_add]
  ring

private theorem av_step {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (u T : ℝ) :
    av (twist a (k+1) u) T = ∑ i, (Complex.I/2) *
      (av (twist a k (u - a i)) T - av (twist a k (u + a i)) T) := by
  have hc (v) : Continuous (twist a k v) := by unfold twist e wave; fun_prop
  have hi (i : Fin n) : Continuous (fun t => (Complex.I/2) *
      (twist a k (u - a i) t - twist a k (u + a i) t)) :=
    continuous_const.mul ((hc _).sub (hc _))
  unfold av
  rw [twist_step, intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable _ _),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _), mul_div_assoc, sub_div]

private theorem step_dot {n : ℕ} (a : Fin n → ℝ) (h : Fin n → ℤ) (i : Fin n) (c : ℤ) :
    rowAt (stepForm h i c) a = rowAt h a + c * a i := by
  simp [rowAt, stepForm, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem step_int {n : ℕ} (b : Fin n → ℕ) (h : Fin n → ℤ) (i : Fin n) (c : ℤ) :
    relationDot (stepForm h i c) b = relationDot h b + c * b i := by
  simp [relationDot, stepForm, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem step_len {n : ℕ} (h : Fin n → ℤ) (i : Fin n) (c : ℤ) :
    ∑ j, |stepForm h i c j| ≤ (∑ j, |h j|) + |c| := by
  calc
    _ ≤ ∑ j, (|h j| + |if j=i then c else 0|) := Finset.sum_le_sum (fun j _ => abs_add_le ..)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [apply_ite]

private def agree {n : ℕ} (r : ℕ) (a : Fin n → ℝ) (b : Fin n → ℕ) : Prop :=
  ∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ ((2*r:ℕ):ℤ) →
    (rowAt h a = 0 ↔ relationDot h b = 0)

private theorem twist_limit {n r : ℕ} {a : Fin n → ℝ} {b : Fin n → ℕ} (hab : agree r a b)
    (k : ℕ) (h : Fin n → ℤ) (hk : (∑ i, |h i|) + (k:ℤ) ≤ ((2*r:ℕ):ℤ)) :
    Tendsto (av (twist a k (rowAt h a))) atTop
      (𝓝 ((Complex.I/2)^k * (signedWalk b k (relationDot h b) : ℂ))) := by
  induction k generalizing h with
  | zero =>
    rw [show twist a 0 (rowAt h a) = e (rowAt h a) by funext t; simp [twist]]
    simpa [signedWalk, hab h (by simpa using hk), apply_ite] using char_limit (rowAt h a)
  | succ k ih =>
    have hi (i : Fin n) : Tendsto (fun T => (Complex.I/2) *
        (av (twist a k (rowAt h a - a i)) T - av (twist a k (rowAt h a + a i)) T)) atTop
        (𝓝 ((Complex.I/2)^(k+1) *
          ((signedWalk b k (relationDot h b - b i) : ℂ) -
          (signedWalk b k (relationDot h b + b i) : ℂ)))) := by
      have hm := ih (stepForm h i (-1)) (by have := step_len h i (-1); norm_num at this; omega)
      have hp := ih (stepForm h i 1) (by have := step_len h i 1; norm_num at this; omega)
      simp only [step_dot, step_int, Int.cast_neg, Int.cast_one, neg_one_mul, one_mul,
        ← sub_eq_add_neg] at hm hp
      rw [pow_succ', mul_assoc, mul_sub ((Complex.I/2)^k)]
      exact (hm.sub hp).const_mul _
    simp only [signedWalk, Int.cast_sum, Int.cast_sub, Finset.mul_sum]
    apply (tendsto_finsetSum Finset.univ (fun i _ => hi i)).congr
    intro T
    exact (av_step _ _ _ _).symm

private def avg {n : ℕ} (r : ℕ) (a : Fin n → ℝ) (T : ℝ) :=
  (∫ t in (0:ℝ)..T, (wave a t)^(2*r)) / T

private def mean {n : ℕ} (r : ℕ) (a : Fin n → ℝ) := atTop.limUnder (avg r a)

private def normR {n : ℕ} (r : ℕ) (a : Fin n → ℝ) := mean r a ^ (((2*r:ℕ):ℝ)⁻¹)

private theorem mean_limit {n r : ℕ} {a : Fin n → ℝ} {b : Fin n → ℕ} (hab : agree r a b) :
    Tendsto (avg r a) atTop (𝓝 (evenMoment b r)) := by
  have h := twist_limit hab (2*r) (fun _ => 0) (by simp)
  simp only [rowAt, Int.cast_zero, zero_mul, Finset.sum_const_zero, relationDot] at h
  have he : (Complex.I / 2) ^ (2*r) * (signedWalk b (2*r) 0 : ℂ) = (evenMoment b r : ℂ) := by
    rw [evenMoment_eq_signedWalk, pow_mul, div_pow, Complex.I_sq]
    push_cast
    norm_num
  rw [he] at h
  have hav : av (twist a (2*r) 0) = fun T => (avg r a T : ℂ) := by
    funext T
    unfold av avg
    rw [Complex.ofReal_div, ← intervalIntegral.integral_ofReal]
    simp [twist, e]
  rw [hav] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h

private theorem mean_eq {n r : ℕ} {a : Fin n → ℝ} {b : Fin n → ℕ} (hab : agree r a b) :
    mean r a = evenMoment b r := (mean_limit hab).limUnder_eq

private theorem norm_eq {n r : ℕ} {a : Fin n → ℝ} {b : Fin n → ℕ} (hab : agree r a b) :
    normR r a = momentNorm b r := by rw [normR, mean_eq hab, momentNorm]

private theorem self_agree {n : ℕ} (r : ℕ) (b : Fin n → ℕ) :
    agree r (ofNat b) b := by
  intro h _
  rw [rowAt_ofNat, Int.cast_eq_zero]

private theorem agree_mono {n r R : ℕ} {a : Fin n → ℝ} {b : Fin n → ℕ}
    (h : agree R a b) (hr : r ≤ R) : agree r a b :=
  fun k hk => h k (by omega)

private theorem choose_integer {n : ℕ} {a : Fin n → ℝ} (ha : Positive a) (R : ℕ) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧ agree R a b := by
  let H := equations R (fun _ : Fin n => 0)
  let E := H.filter (fun h => decide (rowAt h a = 0))
  let W : Flat n := ⟨n, Fiber.kernelMatrix (Fiber.rowsMatrix E)⟩
  have hw : a ∈ W.space := (Fiber.rows_kernel E a).mpr
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  obtain ⟨b,hb,hW,havoid⟩ := approximate_in_flat W ha hw H
  refine ⟨b,hb,?_⟩
  intro h hh
  have hmem : h ∈ H := by
    apply (mem_equations _ _).mpr
    refine ⟨?_,by simp [relationDot]⟩
    have h' : ((∑ i, (h i).natAbs : ℕ) : ℤ) ≤ ((2*R:ℕ):ℤ) := by
      simpa only [Nat.cast_sum, Int.natCast_natAbs] using hh
    exact_mod_cast h'
  refine ⟨?_, havoid h hmem⟩
  intro hz
  have hi := (Fiber.rows_kernel E _).mp hW h (List.mem_filter.mpr ⟨hmem,decide_eq_true hz⟩)
  rwa [rowAt_ofNat, Int.cast_eq_zero] at hi

private theorem choose_box {n r : ℕ} {a : Fin n → ℝ} (ha : Positive a) (hr : 0 < r) :
    ∃ u : MomentBox n r, agree r a (boxFreq u) := by
  obtain ⟨b,hb,h⟩ := choose_integer ha r
  obtain ⟨u,_,hu⟩ := sharp_box_with_relations hr b hb
  exact ⟨u,fun k hk => (h k hk).trans (hu k hk).symm⟩

/- For a fixed threshold, finitely many short equations determine
membership in its closed sublevel set, on all real frequencies. -/
private theorem transfer (n : ℕ) (c : ℝ) :
    ∃ R : ℕ, ∀ (a : Fin n → ℝ) (b : Fin n → ℕ), agree R a b →
      (peak a ≤ c ↔ peak (ofNat b) ≤ c) := by
  obtain ⟨F,_,_,hs⟩ := finite_rational_sublevels n c
  obtain ⟨R,hR⟩ := Flat.exists_uniform_equations F
  refine ⟨R,fun a b hab => ?_⟩
  rw [(hs a).2, (hs (ofNat b)).2]
  apply exists_congr
  intro W
  apply and_congr_right
  intro hW
  obtain ⟨S,hS,he⟩ := hR W hW
  rw [he,he]
  apply forall_congr'
  intro h
  apply forall_congr'
  intro hh
  change rowAt h a = 0 ↔ rowAt h (ofNat b) = 0
  rw [rowAt_ofNat, Int.cast_eq_zero]
  apply hab
  have hl : ((∑ i, (h i).natAbs : ℕ) : ℤ) ≤ (R : ℤ) := by exact_mod_cast hS h hh
  rw [Nat.cast_sum] at hl
  simp only [Int.natCast_natAbs] at hl
  omega

private theorem bounds {n r : ℕ} {a : Fin n → ℝ} (ha : Positive a) (hr : 0 < r) :
    mean r a ≤ peak a ^ (2*r) ∧ peak a ^ (2*r) ≤ ((2*r+1:ℕ):ℝ)^n * mean r a ∧
    normR r a ≤ peak a ∧ peak a ≤ factor n r * normR r a := by
  obtain ⟨R,hR⟩ := transfer n (peak a)
  obtain ⟨S,hS⟩ := transfer n (factor n r * normR r a)
  obtain ⟨b,_,hb⟩ := choose_integer ha (R+S+r)
  have h := agree_mono hb (show r ≤ R+S+r by omega)
  have hlo := (hR a b (agree_mono hb (by omega))).mp le_rfl
  have hup : peak a ≤ factor n r * normR r a := by
    apply (hS a b (agree_mono hb (by omega))).mpr
    rw [norm_eq h]
    exact (momentNorm_bounds _ hr).2
  refine ⟨?_,?_,?_,hup⟩
  · rw [mean_eq h]
    exact (evenMoment_bounds _ _).1.trans <| pow_le_pow_left₀ (peak_nonneg _) hlo _
  · have hm : 0 ≤ mean r a := by
      rw [mean_eq h]
      exact MeasureTheory.integral_nonneg (fun _ => by positivity)
    apply (pow_le_pow_left₀ (peak_nonneg _) hup (2*r)).trans
    rw [mul_pow, normR, Real.rpow_inv_natCast_pow hm (by omega), factor,
      ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  · rw [norm_eq h]
    exact (momentNorm_bounds _ hr).1.trans hlo

private theorem scaled {r n : ℕ} (hr : 0 < r) (b : Fin n → ℕ) :
    momentNorm b r = (1/2:ℝ) * (score b r : ℝ) ^ (((2*r:ℕ):ℝ)⁻¹) := by
  rw [momentNorm, moment_eq_score, Real.mul_rpow (by positivity) (by exact_mod_cast score_nonneg _ _)]
  congr 1
  have h : ((1 / 4 : ℝ)^r) = (1 / 2 : ℝ)^(2*r) := by rw [pow_mul]; norm_num
  rw [h,Real.pow_rpow_inv_natCast (by norm_num) (by omega)]

private theorem least {n r : ℕ} (hr : 0 < r) :
    IsLeast (mean r '' {a : Fin n → ℝ | Positive a}) ((1/4:ℝ)^r * (minimumScore n r : ℝ)) ∧
    IsLeast (normR r '' {a : Fin n → ℝ | Positive a}) (L n r) := by
  let b := boxFreq (winner n r)
  have hb : Positive (ofNat b) := by intro i; dsimp [b, ofNat, boxFreq]; positivity
  constructor
  · refine ⟨⟨ofNat b,hb,?_⟩,?_⟩
    · rw [mean_eq (self_agree r b), moment_eq_score]; rfl
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨u,hu⟩ := choose_box ha hr
      rw [mean_eq hu, moment_eq_score]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast winner_le u) (by positivity)
  · refine ⟨⟨ofNat b,hb,?_⟩,?_⟩
    · rw [norm_eq (self_agree r b)]
      exact winner_moment _ _
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨u,hu⟩ := choose_box ha hr
      rw [norm_eq hu]
      exact Finset.inf'_le _ (Finset.mem_univ u)

end SinSum.Mean

open SinSum.Mean

/-- Continuous time averaging extracts exactly the zero frequency. Repetitions
are allowed, and there is no commensurability hypothesis on the frequencies. -/
theorem SinSum.finite_fourier_mean {m : ℕ} (c : Fin m → ℂ) (u : Fin m → ℝ) :
    Tendsto (fun T : ℝ =>
      (∫ t in (0:ℝ)..T, ∑ j, c j * Complex.exp (Complex.I * (u j:ℂ) * t)) / (T:ℂ))
      atTop (𝓝 (∑ j, if u j = 0 then c j else 0)) := by
  exact sum_limit c u

/-- The real-frequency even moment exists as an ordinary time average.
The box preserves its value and all short zero relations. The minimum of
each of the mean and its root is attained, with the indicated Laurent
coefficient formulas. Box coordinates are represented by shifting up by one. -/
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
    IsLeast (N '' U) ((1/2:ℝ) * (C:ℝ)^(((2*r:ℕ):ℝ)⁻¹)) := by
  intro S P avg μ N ρ H B f W C U
  have hW (b : Fin n → ℕ) : W b = score b r := by
    change (-1:ℤ)^r * (sineLaurent b ^ (2*r)).coeff 0 = _
    rw [laurent_coefficient]
    rfl
  have hC : C = minimumScore n r := leastConstantTerm_eq n r
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb⟩ := choose_box ha hr
    obtain ⟨hp₁,hp₂,hn₁,hn₂⟩ := bounds ha hr
    have hμ : μ a = evenMoment (f b) r := mean_eq hb
    have hN : N a = momentNorm (f b) r := norm_eq hb
    refine ⟨?_,hp₁,hp₂,hn₁,hn₂,b,?_,hb,?_,?_,?_,?_,?_⟩
    · rw [hμ]; exact mean_limit hb
    · intro i
      have hh : 0 < H := by unfold H; positivity
      have hi : (b i).val < H-1+1 := (b i).isLt
      unfold f
      omega
    · rw [hW, ← moment_eq_score]
      exact mean_limit hb
    · exact hμ.trans (mean_eq (self_agree r (f b))).symm
    · rw [hμ, hW, moment_eq_score]
    · exact hN.trans (norm_eq (self_agree r (f b))).symm
    · rw [hN, hW, scaled hr]
  · intro b
    rw [hW]
    constructor
    · rw [← moment_eq_score]
      exact mean_limit (self_agree r b)
    · exact (norm_eq (self_agree r b)).trans (scaled hr b)
  · rw [hC, ← L_eq_integer_formula n r hr]
    exact least hr

end

end
