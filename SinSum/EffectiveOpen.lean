module

public import SinSum.RawPowers
public import SinSum.RealOpen
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

open scoped BigOperators ComplexConjugate Topology
open Set Filter UnitAddTorus

namespace SinSum.EffectiveOpen
open RawLower OrderedRoot MomentCuts

variable {m d r : ℕ}

private theorem parts {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im := by
  let K := algebraicClosure ℚ ℂ
  have hz' : z ∈ K := mem_algebraicClosure_iff.mpr hz
  have hc : conj z ∈ K := mem_algebraicClosure_iff.mpr
    (hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)
  have h₂ : (2:ℂ) ∈ K := by simp
  have hI : Complex.I ∈ K := mem_algebraicClosure_iff'.mpr (Complex.isIntegral_I ℚ)
  have hR (t : ℝ) (ht : (t : ℂ) ∈ K) : IsAlgebraic ℚ t :=
    (isAlgebraic_algHom_iff (Complex.ofRealAm.restrictScalars ℚ)
      (Complex.ofRealAm.restrictScalars ℚ).injective).mp (mem_algebraicClosure_iff.mp ht)
  constructor
  · apply hR
    have e : (z.re:ℂ) = (z + conj z) / 2 := by
      rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    exact e.symm ▸ K.div_mem (K.add_mem hz' hc) h₂
  · apply hR
    have e : (z.im:ℂ) = (z - conj z) / (2 * Complex.I) := by
      rw [Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp
    exact e.symm ▸ K.div_mem (K.sub_mem hz' hc) (K.mul_mem h₂ hI)

/-- The real and imaginary parts of any finite list of algebraic Fourier
coefficients admit one common real power basis and one isolating interval. -/
theorem encode (b : Fin r → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j)) :
    ∃ (m : ℕ) (g : Vec m) (l u : ℚ) (x : ℝ) (c : Fin r → Pair m),
      RootCertificate g l u x ∧ ∀ j, pairValue (c j) x = b j := by
  let S := Set.range (fun i => (b i).re) ∪ Set.range (fun i => (b i).im)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let := hS.fintype
  let K := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact (parts (hb j)).1.isIntegral
    · exact (parts (hb j)).2.isIntegral)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ K
  have hK : IntermediateField.adjoin ℚ ({(x:ℝ)} : Set ℝ) = K := by
    have he := congrArg (IntermediateField.map K.val) hx
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.map_top,
      IntermediateField.fieldRange_val] at he
    exact he
  have ha : IsAlgebraic ℚ (x:ℝ) := (IsAlgebraic.of_finite ℚ x).algHom K.val
  obtain ⟨m, g, l, u, cert⟩ := exists_rootCertificate _ ha
  have represent (j : Fin r) : ∃ a : Pair m, pairValue a x = b j := by
    have h {t : ℝ} (ht : t ∈ S) : ∃ v : Vec m, value v (x:ℝ) = t := by
      rw [real_range g l u _ cert, hK]
      exact IntermediateField.subset_adjoin ℚ S ht
    obtain ⟨a, ha⟩ := h (Or.inl ⟨j, rfl⟩)
    obtain ⟨c, hc⟩ := h (Or.inr ⟨j, rfl⟩)
    exact ⟨(a,c), Complex.ext ha hc⟩
  choose c hc using represent
  exact ⟨m, g, l, u, x, c, cert, hc⟩

/-- All numerical inputs to the power test are rational. The certificate is
only used to prove termination of interval bisection. -/
def fieldData (g : Vec m) (l u : ℚ) (cert : ∃ x, RootCertificate g l u x) :
    Arithmetic m := ⟨g, l, u, positiveValue g l u cert⟩

theorem fieldData_valid (g : Vec m) (l u : ℚ) (x : ℝ) (cert : RootCertificate g l u x) :
    Valid (fieldData g l u ⟨x, cert⟩) x := by
  obtain ⟨_, hl, hu, _⟩ := box_bounds g l u x cert 0
  exact ⟨cert.root, hl, hu, positiveValue_spec g l u x cert,
    fun _ hz => (complex_range g l u x cert).mpr hz⟩

def terms (h : Fin r → Direction d) (c : Fin r → Pair m) : Rows m d :=
  List.ofFn fun j => (h j, c j)

theorem eval_terms (h : Fin r → Direction d) (c : Fin r → Pair m) (x : ℝ)
    (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (poly x (terms h c)) =
      ∑ j, pairValue (c j) x * mFourier (h j) θ := by
  simp [poly, terms, interp, ScalarRows.polynomial, List.map_ofFn,
    List.sum_ofFn, map_sum, ev_single]

/-- The same rows that detect every integral direction missing a positive
margin detect every real velocity missing the open positive set. -/
private theorem transfer (f : C(UnitAddTorus (Fin d), ℝ)) (s : Finset (Fin d → ℤ))
    (c : ℝ) (hbc : 0 < c)
    (hInt : ∀ z : Fin d → ℤ, (∀ t, f (integerCircle z t) ≤ c) →
      ∃ m ∈ s, ∑ i, m i * z i = 0)
    (v : Fin d → ℝ) (hmiss : ∀ t : ℝ, f (fun i => ((v i * t : ℝ) : UnitAddCircle)) ≤ 0) :
    ∃ m ∈ s, ∑ i, (m i : ℝ) * v i = 0 := by
  classical
  by_contra! hnon
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hu c hbc
  have hstable : ∀ᶠ w : Fin d → ℝ in 𝓝 v, ∀ m ∈ s, ∑ i, (m i : ℝ)*w i ≠ 0 := by
    apply (eventually_all_finset s).mpr
    intro m hm
    exact (show Continuous (fun w : Fin d → ℝ => ∑ i, (m i : ℝ)*w i) by
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
      ).continuousAt.eventually_ne (hnon m hm)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hstable
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ hr)
  obtain ⟨t, ht, z, hz'⟩ := simultaneous_round v (N+1) (by omega)
  have hz (i) : |t*v i - z i| < min δ r := by
    have h₁ : |t*v i - z i| < 1/((N:ℝ)+1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hz' i
    exact h₁.trans hN
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let w : Fin d → ℝ := fun i => (z i : ℝ)/t
  have hw : w ∈ Metric.ball v r := by
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    have he : w i - v i = -((t*v i - z i)/t) := by dsimp [w]; field_simp; ring
    rw [he, abs_neg, abs_div, abs_of_pos ht0]
    apply (div_lt_iff₀ ht0).mpr
    exact ((hz i).trans_le (min_le_right ..)).trans_le (by nlinarith)
  have hcircle (u : UnitAddCircle) : f (fun i => z i • u) ≤ c := by
    obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico u
    let p : UnitAddTorus (Fin d) := fun i => z i • (y : UnitAddCircle)
    let q : UnitAddTorus (Fin d) := fun i => ((v i * (t*y) : ℝ) : UnitAddCircle)
    have hd : dist p q < δ := by
      apply (dist_pi_lt_iff hδ).mpr
      intro i
      change dist (z i • (y : UnitAddCircle)) ((v i * (t*y) : ℝ) : UnitAddCircle) < δ
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, dist_eq_norm, ← AddCircle.coe_sub]
      have hh : ‖((((z i : ℝ)*y - v i*(t*y) : ℝ)) : UnitAddCircle)‖ ≤
          |(z i : ℝ)*y - v i*(t*y)| := QuotientAddGroup.norm_mk_le_norm
      apply hh.trans_lt
      rw [show (z i : ℝ)*y - v i*(t*y) = -(t*v i - z i)*y by ring,
        abs_mul, abs_neg, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy.2.le).trans_lt
        ((hz i).trans_le (min_le_left ..))
    have hd' := huc hd
    rw [Real.dist_eq] at hd'
    have hq : f q ≤ 0 := hmiss (t*y)
    have hp : f p - f q < c := (le_abs_self _).trans_lt hd'
    change f p ≤ c
    linarith
  obtain ⟨m, hm, hdot⟩ := hInt z hcircle
  apply hball hw m hm
  change ∑ i, (m i : ℝ)*((z i : ℝ)/t) = 0
  simp only [← mul_div_assoc, ← Finset.sum_div]
  have he : (∑ i, (m i : ℝ)*(z i : ℝ)) = 0 := by exact_mod_cast hdot
  simp [he]

private theorem margin {R T : ℝ} {k : ℕ} (ht : R^k < T) :
    ∃ c : ℝ, 0 < c ∧ (R+c)^k < T := by
  have hc : Continuous (fun c : ℝ => (R+c)^k) := by fun_prop
  have h : {c : ℝ | (R+c)^k < T} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt hc continuous_const).mem_nhds (by simpa using ht)
  obtain ⟨δ, hδ, ball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2, half_pos hδ, ball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  linarith

/-- Correctness on real flows of every successful rational constant-term test. -/
theorem sound (a : Arithmetic m) (x : ℝ) (valid : Valid a x)
    (p : Rows m d) (f : C(UnitAddTorus (Fin d), ℝ))
    (rep : ∀ θ, ev (RingHom.id ℂ) θ (poly x p) = (f θ:ℂ))
    (k : ℕ) (check : powerTest a p k = true) (v : Fin d → ℝ)
    (avoid : ∀ h ∈ cutsOf a.g a.l a.u p k, (∑ i, (h i:ℝ) * v i) ≠ 0) :
    ∃ t : ℝ, 0 < f (fun i => ((v i * t : ℝ) : UnitAddCircle)) := by
  by_contra! no
  let E := cutsOf a.g a.l a.u p k
  let F := offset p a.l a.u f
  let P := poly x (shiftedRows a.l a.u p)
  let R : ℝ := shift a.l a.u p
  have hf (θ) : 0 ≤ F θ := by
    have h := shift_bounds a x valid p θ
    rw [rep, Complex.norm_real, Real.norm_eq_abs] at h
    change 0 ≤ (shift a.l a.u p:ℝ) + f θ
    linarith [(abs_le.mp h).1]
  have he (θ) : ev (RingHom.id ℂ) θ P = (F θ:ℂ) := by
    simp [P, F, shiftedRows, offset, poly_cons, ev_single, pairValue_rat, mFourier_zero, rep]
  obtain ⟨c, hc, ht⟩ := margin ((powerTest_iff a x valid p k).mp check)
  have integer (z : Fin d → ℤ) (miss : ∀ t, f (integerCircle z t) ≤ c) :
      ∃ h ∈ E.toFinset, ∑ i, h i * z i = 0 := by
    have bound (t) : F (integerCircle z t) ≤ R + c := add_le_add le_rfl (miss t)
    obtain ⟨b, hb, hne, hd⟩ := power_forces_cut F hf (RingHom.id ℂ) P he k ht z bound
    have mem : b ∈ (poly x (power a.g (shiftedRows a.l a.u p) k)).coeff.support := by
      simpa only [P, poly, interp_power a.g x valid.root, ScalarRows.polynomial_power] using hb
    have hrow := ScalarRows.row_mem _ mem
    refine ⟨b, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,by simpa using hne⟩), hd⟩
    simpa [interp, List.map_map, Function.comp_def] using hrow
  obtain ⟨h, hm, hz⟩ := transfer f E.toFinset c hc integer v no
  exact avoid h (List.mem_toFinset.mp hm) hz

end SinSum.EffectiveOpen
