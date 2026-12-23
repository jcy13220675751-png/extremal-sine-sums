module

public import SinSum.EffectiveOpen
public import SinSum.SmoothSign
public import SinSum.HermitianUnit
public import SinSum.StrictSlice
public import SinSum.PhaseField
public import SinSum.NormalizeCode
public import SinSum.AlgebraicFactor
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

section

open scoped BigOperators
open SinSum

/-- A finite exact Fourier input. The monic polynomial with lower coefficients
g has its selected root x in [l,u]. Each pair in c gives the real and imaginary
coordinates of a Fourier coefficient in the power basis of x. -/
def SinSum.fourier_code {d r m : ℕ} (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
    (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (x : ℝ) (f : C(UnitAddTorus (Fin d), ℝ)) : Prop :=
  let P (t : ℝ) := t^(m+1) + ∑ i, (g i : ℝ) * t^i.val
  let p (t : ℚ) := t^(m+1) + ∑ i, g i * t^i.val
  let val (v : Fin (m+1) → ℚ) := ∑ i, (v i : ℝ) * x^i.val
  ((minpoly ℚ x).natDegree = m+1 ∧ P x = 0 ∧ l ≤ u ∧ p l * p u ≤ 0 ∧
    ∀ y : ℝ, (l:ℝ) ≤ y → y ≤ (u:ℝ) → P y = 0 → y = x) ∧
  ∀ θ, (∑ j, (⟨val (c j).1, val (c j).2⟩ : ℂ) * UnitAddTorus.mFourier (h j) θ) = (f θ : ℂ)

/-- Every real trigonometric polynomial with algebraic complex Fourier
coefficients admits such a rational input. Frequencies need not be distinct. -/
theorem SinSum.algebraic_fourier_encoding {d r : ℕ} (h : Fin r → Fin d → ℤ)
    (b : Fin r → ℂ) (hb : ∀ j, IsAlgebraic ℚ (b j)) (f : C(UnitAddTorus (Fin d), ℝ))
    (rep : ∀ θ, (∑ j, b j * UnitAddTorus.mFourier (h j) θ) = (f θ : ℂ)) :
    ∃ (m : ℕ) (g : Fin (m+1) → ℚ) (l u : ℚ)
      (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ)) (x : ℝ),
      SinSum.fourier_code h g l u c x f ∧
      ∀ j, (⟨∑ i, ((c j).1 i : ℝ) * x^i.val, ∑ i, ((c j).2 i : ℝ) * x^i.val⟩ : ℂ) = b j := by
  obtain ⟨m,g,l,u,x,c,cert,e⟩ := EffectiveOpen.encode b hb
  refine ⟨m,g,l,u,c,x,⟨⟨cert.degree, cert.root, cert.ordered, cert.crosses, cert.unique⟩,?_⟩,e⟩
  intro θ
  change (∑ j, OrderedRoot.pairValue (c j) x * UnitAddTorus.mFourier (h j) θ) = _
  simp only [e, rep]

/-- Compute exceptional rows by testing successive powers. The promise of
validity and a positive excursion is a proposition erased at runtime. -/
def SinSum.fourier_rows {d r m : ℕ} (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
    (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (ok : ∃ x f, SinSum.fourier_code h g l u c x f ∧ ∃ θ, 0 < f θ) :
    List (Fin d → ℤ) :=
  let a := EffectiveOpen.fieldData g l u (by
    obtain ⟨x, _, code, _⟩ := ok
    exact ⟨x, code.1.1, code.1.2.1, code.1.2.2.1, code.1.2.2.2.1, code.1.2.2.2.2⟩)
  let p := EffectiveOpen.terms h c
  let k := Nat.find (show ∃ k, RawLower.powerTest a p k = true from by
    obtain ⟨x, f, code, hi⟩ := ok
    have cert : OrderedRoot.RootCertificate g l u x :=
      ⟨code.1.1, code.1.2.1, code.1.2.2.1, code.1.2.2.2.1, code.1.2.2.2.2⟩
    apply RawLower.positive_complete a x (EffectiveOpen.fieldData_valid g l u x cert) p f _ hi
    intro θ
    exact (EffectiveOpen.eval_terms h c x θ).trans (code.2 θ))
  RawLower.cutsOf g l u p k

/-- Off the computed finite family of proper rational hyperplanes, every
real velocity reaches a positive point of the input polynomial. -/
theorem SinSum.algebraic_fourier_rows_correct {d r m : ℕ} (h : Fin r → Fin d → ℤ)
    (g : Fin (m+1) → ℚ) (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (x : ℝ) (f : C(UnitAddTorus (Fin d), ℝ)) (code : SinSum.fourier_code h g l u c x f)
    (hi : ∃ θ, 0 < f θ) :
    let E := SinSum.fourier_rows h g l u c ⟨x,f,code,hi⟩
    (∀ b ∈ E, b ≠ 0) ∧ ∀ v : Fin d → ℝ, (∀ b ∈ E, ∑ i, (b i : ℝ) * v i ≠ 0) →
      ∃ t : ℝ, 0 < f (fun i => ((v i * t : ℝ) : UnitAddCircle)) := by
  have cert : OrderedRoot.RootCertificate g l u x :=
    ⟨code.1.1, code.1.2.1, code.1.2.2.1, code.1.2.2.2.1, code.1.2.2.2.2⟩
  let p := EffectiveOpen.terms h c
  let a := EffectiveOpen.fieldData g l u ⟨x,cert⟩
  have valid := EffectiveOpen.fieldData_valid g l u x cert
  have rep : ∀ θ, MomentCuts.ev (RingHom.id ℂ) θ (RawLower.poly x p) = (f θ : ℂ) :=
    fun θ => (EffectiveOpen.eval_terms h c x θ).trans (code.2 θ)
  have search := RawLower.positive_complete a x valid p f rep hi
  exact ⟨fun _ hb => RawLower.cut_proper g l u p (Nat.find search) hb,
    EffectiveOpen.sound a x valid p f rep _ (Nat.find_spec search)⟩

end

section

open scoped BigOperators
open UnitAddTorus
open SinSum SinSum.MomentCuts SinSum.Elimination SinSum.Descent SinSum.OrderedRoot

/-- The matrix wave in turns. -/
noncomputable def SinSum.nodeWave {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i, ((AddCircle.toCircle (∑ j, B i j • x j) : Circle) : ℂ).im

/-- Laurent evaluation on the unit torus. -/
noncomputable def SinSum.onUnit {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ D.coeff.support, D.coeff k * mFourier k x

/-- The value of the logarithmic derivative zᵢ ∂ᵢD. -/
noncomputable def SinSum.logPartial {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (x : UnitAddTorus (Fin d)) (i : Fin d) : ℂ :=
  ∑ k ∈ D.coeff.support, (k i : ℂ) * D.coeff k * mFourier k x

/-- D generates the radical of the principal Laurent ideal of the level.
The first identity specifies the trigonometric polynomial F uniquely. -/
def SinSum.reducedLevel {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (u : ℝ)
    (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) : Prop :=
  ∃ F : AddMonoidAlgebra ℂ (Fin d → ℤ),
    (∀ θ, SinSum.onUnit F θ = ((u - SinSum.nodeWave B θ : ℝ) : ℂ)) ∧
    D ∣ F ∧ (∃ k : ℕ, 0 < k ∧ F ∣ D ^ k) ∧ Squarefree D

/-- A rational power basis for the nonzero coefficients of D, in arbitrary order. -/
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

theorem SinSum.onUnit_eq {d : ℕ} (D : Laurent ℂ d) (θ : UnitAddTorus (Fin d)) :
    onUnit D θ = ev (RingHom.id ℂ) θ D := by
  simp only [onUnit,ev_eq,RingHom.id_apply]

theorem SinSum.factor_encoding {d : ℕ} (D : AddMonoidAlgebra ℂ (Fin d → ℤ))
    (alg : ∀ k, IsAlgebraic ℚ (D.coeff k)) :
    ∃ (r m : ℕ) (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ)
      (l u : ℚ) (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ)) (x : ℝ),
      SinSum.factorCode h g l u c x D := by
  let T := D.coeff.support
  let r := Fintype.card ↥T
  let e : Fin r ≃ ↥T := (Fintype.equivFin ↥T).symm
  let h (i : Fin r) := (e i).val
  obtain ⟨m,g,l,u,x,c,cert,he⟩ := EffectiveOpen.encode (fun i => D.coeff (h i)) (fun _ => alg _)
  refine ⟨r,m,h,g,l,u,c,x,⟨cert.degree,cert.root,cert.ordered,cert.crosses,cert.unique⟩,
    fun _ _ h' => e.injective (Subtype.ext h'),fun k => ⟨fun hk => ?_,?_⟩,he⟩
  · obtain ⟨i,hi⟩ := e.surjective ⟨k,hk⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨j,rfl⟩
    exact (e j).property

theorem SinSum.factorCode_specs {d r m : ℕ} {h : Fin r → Fin d → ℤ} {g : Vec m}
    {l u : ℚ} {c : Fin r → Pair m} {x : ℝ} {D : Laurent ℂ d}
    (code : factorCode h g l u c x D) :
    RootCertificate g l u x ∧ RawLower.poly x (EffectiveOpen.terms h c) = D ∧
    ∀ k, ∃ p : Pair m, pairValue p x = D.coeff k := by
  obtain ⟨⟨deg,rt,ord,cross,uniq⟩,inj,supp,coe⟩ := code
  refine ⟨⟨deg,rt,ord,cross,uniq⟩,ev_ext (RingHom.id ℂ) (fun θ => ?_),?_⟩
  · rw [EffectiveOpen.eval_terms,ev_eq]
    apply Finset.sum_bij (fun i _ => h i)
    · exact fun i _ => (supp _).mpr ⟨i,rfl⟩
    · exact fun _ _ _ _ he => inj he
    · intro a ha
      obtain ⟨i,hi⟩ := (supp _).mp ha
      exact ⟨i,Finset.mem_univ _,hi⟩
    · exact fun i _ => congrArg (fun w => w * mFourier (h i) θ) (coe i)
  · intro k
    by_cases hk : k ∈ D.coeff.support
    · obtain ⟨i,rfl⟩ := (supp _).mp hk
      exact ⟨c i,coe i⟩
    · refine ⟨(0,0),?_⟩
      rw [Finsupp.notMem_support_iff.mp hk]
      apply Complex.ext <;> simp [pairValue,value]

theorem SinSum.reduced_data {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℤ} {u : ℝ}
    {D : Laurent ℂ d} (hu : 0 < u) (hd : reducedLevel B u D) :
    D ≠ 0 ∧ (∀ θ, ev (RingHom.id ℂ) θ D = 0 ↔ torusWave B θ = u) ∧
    ∃ F : Laurent ℂ d, F ≠ 0 ∧ D ∣ F ∧ (∃ k : ℕ, 0 < k ∧ F ∣ D ^ k) ∧ IsRadical D ∧
      ∀ θ, (ev (RingHom.id ℂ) θ F).im = 0 := by
  obtain ⟨F,hF,hdv,hpow,rad⟩ := hd
  have evalF (θ) : ev (RingHom.id ℂ) θ F = ((u-torusWave B θ:ℝ):ℂ) :=
    (onUnit_eq F θ).symm.trans (hF θ)
  have hne : F ≠ 0 := by
    intro h
    have e := hF 0
    simp [onUnit,nodeWave,h] at e
    exact hu.ne' (Complex.ofReal_eq_zero.mp e.symm)
  refine ⟨fun h => hne (zero_dvd_iff.mp (h ▸ hdv)),?_,F,hne,hdv,hpow,laurent_radical D rad,
    fun θ => by rw [evalF]; rfl⟩
  intro θ
  have h0 : ev (RingHom.id ℂ) θ F = 0 ↔ torusWave B θ = u := by
    rw [evalF, Complex.ofReal_eq_zero, sub_eq_zero,eq_comm]
  constructor
  · intro hd
    apply h0.mp
    obtain ⟨w,hw⟩ := hdv
    rw [hw,map_mul,hd,zero_mul]
  · intro hh
    obtain ⟨k,_,w,hw⟩ := hpow
    apply eq_zero_of_pow_eq_zero (n:=k)
    rw [←map_pow,hw,map_mul,h0.mpr hh,zero_mul]

/-- A reduced ordinary equation on the full complex torus exists after
the denominators in the Laurent polynomial have been cleared. -/
theorem SinSum.squarefree_torus_equation {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    {u : ℝ} (hu : u ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℂ, Squarefree P ∧
      ∀ z : Fin d → ℂ, (∀ i, z i ≠ 0) →
      (MvPolynomial.eval z P = 0 ↔
        (∑ i, ((∏ j, z j ^ (B i j)) - (∏ j, z j ^ (-B i j)))) =
          2 * Complex.I * (u:ℂ)) := by
  exact cleared_level B hu

/-- Strong form of strict improvement. The singular locus of any squarefree
polynomial containing all maximizers suffices. No factorization is supplied
to the direction search. -/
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
      sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * w j : ℤ):ℝ) * t)) < u := by
  obtain ⟨w,hw,b,hb,hall⟩ := singular_improvement B hu.ne'
    (fun θ => hmax.2 ⟨θ,rfl⟩) P hp hs v hv avoid
  exact ⟨w,hw,(circle_upper B w b hall).trans_lt hb⟩

/-- A smooth unit point of the reduced level is specified by a nonzero
logarithmic partial of its Laurent equation. -/
def SinSum.smoothLevel {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (u : ℝ)
    (D : AddMonoidAlgebra ℂ (Fin d → ℤ)) : Prop :=
  0 < u ∧ IsGreatest (Set.range (SinSum.nodeWave B)) u ∧
  SinSum.reducedLevel B u D ∧ (∀ k, IsAlgebraic ℚ (D.coeff k)) ∧
  ∃ θ, SinSum.onUnit D θ = 0 ∧ ∃ i, SinSum.logPartial D θ i ≠ 0

theorem SinSum.smooth_data {n d r m : ℕ} {B : Matrix (Fin n) (Fin d) ℤ} {u : ℝ}
    {h : Fin r → Fin d → ℤ} {g : Vec m} {l a : ℚ} {c : Fin r → Pair m}
    {x : ℝ} {D : Laurent ℂ d} (code : factorCode h g l a c x D) (hs : smoothLevel B u D) :
    RootCertificate g l a x ∧ NormalizeCode.AdmitsPhase m (RawLower.poly x (EffectiveOpen.terms h c)) x ∧
      NormalizeCode.Signs (RawLower.poly x (EffectiveOpen.terms h c)) := by
  obtain ⟨hu,_,hd,alg,θ,hz,i,hn⟩ := hs
  obtain ⟨cert,eq,hcoeff⟩ := factorCode_specs code
  obtain ⟨hne,_,F,hF,hdv,hpow,rad,hreal⟩ := reduced_data hu hd
  obtain ⟨b,s,_,hs,h⟩ := hermitian_unit_of_isRadical D F hF hdv hpow rad hreal alg
  rw [eq]
  rw [onUnit_eq] at hz
  exact ⟨cert,phase_in_field cert D hne hcoeff ⟨b,s,hs,h⟩,
    fun a z hz' real => smooth_sign D a z hz' real θ hz i hn⟩

/-- Only the integer exponents and rational coefficient data of the
squarefree part are needed at runtime. No smooth point is supplied. -/
def SinSum.smooth_rows {n d r m : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (h : Fin r → Fin d → ℤ) (g : Fin (m+1) → ℚ) (l a : ℚ)
    (c : Fin r → (Fin (m+1) → ℚ) × (Fin (m+1) → ℚ))
    (ok : ∃ x u D, SinSum.factorCode h g l a c x D ∧ SinSum.smoothLevel B u D) :
    List (Fin d → ℤ) :=
  NormalizeCode.rows h g l a c (by
    obtain ⟨x,u,D,code,hs⟩ := ok
    exact ⟨x,smooth_data code hs⟩)

/-- Smooth case. Every admissible integer direction outside the computed
hyperplanes attains the ambient maximum. The zero is obtained even for real
directions that avoid the same hyperplanes. -/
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
      sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * v j : ℤ):ℝ) * t)) = u := by
  intro E
  obtain ⟨cert,phase,signs⟩ := smooth_data code hs
  obtain ⟨proper,force⟩ := NormalizeCode.rows_correct h g l a c x cert phase signs
  have he := (factorCode_specs code).2.1
  have hit (v : Fin d → ℝ) (hv : ∀ b ∈ E, (∑ i,(b i:ℝ)*v i) ≠ 0) :
      ∃ t : ℝ, torusWave B (fun i => ((v i*t:ℝ):UnitAddCircle)) = u := by
    obtain ⟨t,ht⟩ := force v hv
    rw [he] at ht
    exact ⟨t,((reduced_data hs.1 hs.2.2.1).2.1 _).mp ht⟩
  refine ⟨proper,hit,?_⟩
  intro v _ hv
  obtain ⟨t,ht⟩ := hit (fun i => (v i:ℝ)) (fun b hb => by exact_mod_cast hv b hb)
  rw [torusWave_line,← intFreq_eq] at ht
  exact le_antisymm (circle_upper B v u (fun t => hs.2.1.2 ⟨_,rfl⟩))
    (ht.ge.trans (wave_le_peak _ _))

/-- Singular case. The hypothesis concerns the reduced hypersurface, not
the derivatives of the unreduced objective. The output is a strictly better
admissible integer circle. -/
theorem SinSum.singular_strict_improvement {n d : ℕ} (B : Matrix (Fin n) (Fin (d+1)) ℤ)
    {u : ℝ} (hu : 0 < u) (hmax : IsGreatest (Set.range (SinSum.nodeWave B)) u)
    (D : AddMonoidAlgebra ℂ (Fin (d+1) → ℤ)) (hd : SinSum.reducedLevel B u D)
    (singular : ∀ θ, SinSum.nodeWave B θ = u → ∀ i, SinSum.logPartial D θ i = 0)
    (v : Fin (d+1) → ℤ) (hv : ∀ i, 0 < ∑ j, B i j * v j)
    (avoid : ∀ t : UnitAddCircle, (∃ q : ℕ, 0 < q ∧ (q:ℤ) • t = 0) →
      SinSum.nodeWave B (fun i => v i • t) ≠ u) :
    ∃ w : Fin (d+1) → ℤ, (∀ i, 0 < ∑ j, B i j * w j) ∧
      sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * w j : ℤ):ℝ) * t)) < u := by
  obtain ⟨hne,hlevel,_,_,_,_,rad,_⟩ := reduced_data hu hd
  obtain ⟨P,hP,hp⟩ := laurent_singular_polynomial D rad hne
  exact strict_improvement B hu hmax P hP
    (fun θ e => hp θ ((hlevel θ).mpr e) (singular θ e)) v hv avoid

theorem SinSum.reduced_level_exists {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (u : ℝ) (hu : 0 < u) :
    ∃ D : AddMonoidAlgebra ℂ (Fin d → ℤ), SinSum.reducedLevel B u D := by
  let F : Laurent ℂ d := AddMonoidAlgebra.single 0 (u:ℂ) - wavePoly Complex.I B
  have hf (θ : UnitAddTorus (Fin d)) : onUnit F θ = ((u-nodeWave B θ:ℝ):ℂ) := by
    rw [onUnit_eq]
    simp only [F,map_sub,ev_single,
      mFourier_zero,one_apply,mul_one,RingHom.id_apply,Complex.ofReal_sub]
    exact congrArg (fun v => (u:ℂ) - v) (ev_wavePoly (RingHom.id ℂ) Complex.I rfl B θ)
  have hn : F ≠ 0 := by
    intro he
    have e := hf 0
    simp [he,onUnit,nodeWave] at e
    exact hu.ne' (Complex.ofReal_eq_zero.mp e.symm)
  obtain ⟨D,sq,h₁,h₂⟩ := laurent_squarefree_part F hn
  exact ⟨D,F,hf,h₁,h₂,sq⟩

/-- The maximum is strictly positive at any node admitting a positive
integer direction. Hence the positive-level convention is automatic. -/
theorem SinSum.admissible_max_positive {n d : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin d) ℤ) {u : ℝ} (hmax : IsGreatest (Set.range (SinSum.nodeWave B)) u)
    (v : Fin d → ℤ) (hv : ∀ i, 0 < ∑ j, B i j * v j) : 0 < u := by
  have hp : Positive (intFreq B v) := fun i =>
    (Int.cast_pos.mpr (hv i) : (0:ℝ) < ((Matrix.mulVec B v) i:ℝ))
  exact (peak_strictly_positive hn hp).trans_le (circle_upper B v u (fun _ => hmax.2 ⟨_,rfl⟩))

/-- An actual finite list from a smooth zero of a given squarefree part.
The conclusion includes an input representing D and specifies the output
of the executable on that input. -/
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
        sSup (Set.range fun t : ℝ => ∑ i, Real.sin (((∑ j, B i j * v j : ℤ):ℝ) * t)) = u := by
  obtain ⟨r,m,h,g,l,a,c,x,code⟩ := factor_encoding D alg
  have res := smooth_hyperplanes B h g l a c x u D code ⟨hu,hmax,hd,alg,smooth⟩
  exact ⟨r,m,h,g,l,a,c,x,code,res.1,res.2.2⟩

theorem SinSum.level_coefficients {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    {u : ℝ} (halg : IsAlgebraic ℚ u) (k : Fin d → ℤ) :
    IsAlgebraic ℚ ((AddMonoidAlgebra.single 0 (u:ℂ) - wavePoly Complex.I B : Laurent ℂ d).coeff k) := by
  classical
  let K := algebraicClosure ℚ ℂ
  have hI : Complex.I ∈ K := mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  have hu : (u:ℂ) ∈ K := mem_algebraicClosure_iff.mpr (halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
  have sing (h : Fin d → ℤ) (z : ℂ) (hz : z ∈ K) :
      (AddMonoidAlgebra.single h z).coeff k ∈ K := by
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split
    · exact hz
    · exact K.zero_mem
  have hw : (1/(2*Complex.I)) ∈ K := K.div_mem K.one_mem (K.mul_mem (by simp) hI)
  apply mem_algebraicClosure_iff.mp
  rw [AddMonoidAlgebra.coeff_sub,sub_apply,wavePoly,AddMonoidAlgebra.coeff_sum]
  apply K.sub_mem (sing _ _ hu)
  change FunLike.evalAddMonoidHom ((Fin d → ℤ) →₀ ℂ) k (∑ i, (sinePoly Complex.I (B i)).coeff) ∈ K
  rw [map_sum]
  simp only [FunLike.evalAddMonoidHom_apply]
  apply K.sum_mem
  intro i _
  rw [sinePoly,AddMonoidAlgebra.coeff_sub,sub_apply]
  exact K.sub_mem (sing _ _ hw) (sing _ _ hw)

theorem SinSum.algebraic_reduced_level {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ)
    (u : ℝ) (hu : 0 < u) (ha : IsAlgebraic ℚ u) :
    ∃ D : AddMonoidAlgebra ℂ (Fin d → ℤ), SinSum.reducedLevel B u D ∧ ∀ k, IsAlgebraic ℚ (D.coeff k) := by
  let F : Laurent ℂ d := AddMonoidAlgebra.single 0 (u:ℂ) - wavePoly Complex.I B
  have hf (θ : UnitAddTorus (Fin d)) : onUnit F θ = ((u-nodeWave B θ:ℝ):ℂ) := by
    rw [onUnit_eq]
    simp only [F,map_sub,ev_single,
      mFourier_zero,one_apply,mul_one,RingHom.id_apply,Complex.ofReal_sub]
    exact congrArg (fun v => (u:ℂ) - v) (ev_wavePoly (RingHom.id ℂ) Complex.I rfl B θ)
  have hn : F ≠ 0 := by
    intro he
    have e := hf 0
    simp [he,onUnit,nodeWave] at e
    exact hu.ne' (Complex.ofReal_eq_zero.mp e.symm)
  obtain ⟨D,sq,h₁,h₂,alg⟩ := laurent_algebraic_squarefree_part F hn (level_coefficients B ha)
  exact ⟨D,⟨F,hf,h₁,h₂,sq⟩,alg⟩

end

section

open scoped BigOperators

/-- On an integer circle of nonzero direction, a point is torsion exactly
when its parameter is torsion. No primitivity is required. -/
theorem SinSum.torsion_parameter_iff {d : ℕ} (v : Fin d → ℤ) (hv : v ≠ 0)
    (t : UnitAddCircle) :
    (∃ q : ℕ, 0 < q ∧ (q : ℤ) • t = 0) ↔
      ∃ q : ℕ, 0 < q ∧ (q : ℤ) • (fun i => v i • t : UnitAddTorus (Fin d)) = 0 := by
  constructor
  · rintro ⟨q,hq,ht⟩
    refine ⟨q,hq,?_⟩
    funext i
    change (q : ℤ) • (v i • t) = 0
    rw [smul_comm,ht,smul_zero]
  · rintro ⟨q,hq,ht⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    let z := (q : ℤ) * v j
    have hz : z ≠ 0 := mul_ne_zero (Int.ofNat_ne_zero.mpr hq.ne') hj
    have he : z • t = 0 := by
      rw [show z = (q : ℤ) * v j from rfl,mul_smul]
      exact congrFun ht j
    refine ⟨z.natAbs,Int.natAbs_pos.mpr hz,?_⟩
    rw [Int.natCast_natAbs]
    rcases abs_choice z with h | h <;> rw [h] <;> simp [he]

/-- A point of a finite product of circles has a common positive torsion
order if and only if each multiplicative coordinate is a root of unity. -/
theorem SinSum.torus_torsion_iff {d : ℕ} (x : UnitAddTorus (Fin d)) :
    (∃ q : ℕ, 0 < q ∧ (q : ℤ) • x = 0) ↔
      ∀ j, ∃ k : ℕ, 0 < k ∧ ((AddCircle.toCircle (x j) : Circle) : ℂ) ^ k = 1 := by
  have coord (a : UnitAddCircle) (k : ℕ) :
      (k : ℤ) • a = 0 ↔ ((AddCircle.toCircle a : Circle) : ℂ) ^ k = 1 := by
    rw [natCast_zsmul, ← (AddCircle.injective_toCircle one_ne_zero).eq_iff,
      AddCircle.toCircle_nsmul, AddCircle.toCircle_zero]
    exact Subtype.ext_iff
  constructor
  · rintro ⟨q,hq,h⟩ j
    exact ⟨q,hq,(coord _ _).mp (congrFun h j)⟩
  · intro h
    choose k hk he using h
    refine ⟨∏ j, k j, Finset.prod_pos (fun j _ => hk j), ?_⟩
    funext j
    change ((∏ i, k i : ℕ) : ℤ) • x j = 0
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ j)
    rw [hm,mul_comm,Int.natCast_mul,mul_smul,(coord _ _).mpr (he j),smul_zero]

end
