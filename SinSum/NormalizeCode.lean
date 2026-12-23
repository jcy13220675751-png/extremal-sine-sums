module

public import SinSum.EffectiveOpen
public import SinSum.PowerSigns
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

/-! Computing the exceptional hyperplanes directly from the Laurent factor.
The search takes its integer exponents and rational codes for the coefficients.
The phase and both power orders are found internally. -/

open scoped BigOperators ComplexConjugate
open UnitAddTorus

namespace SinSum.NormalizeCode
open OrderedRoot RawLower MomentCuts
open EffectiveOpen (terms fieldData fieldData_valid)

variable {m d r : ℕ}

/-- The scalar needed to make the doubled and shifted factor real lies in the
same complex number field as the given coefficients. -/
def AdmitsPhase (m : ℕ) (D : Laurent ℂ d) (x : ℝ) : Prop :=
  ∃ (b : Fin d → ℤ) (s : Pair m), pairValue s x ≠ 0 ∧
    ∀ θ : UnitAddTorus (Fin d),
      (pairValue s x * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0

/-- Every nonzero real-valued normalization takes both signs. -/
def Signs (D : Laurent ℂ d) : Prop :=
  ∀ (b : Fin d → ℤ) (s : ℂ), s ≠ 0 →
    (∀ θ : UnitAddTorus (Fin d),
      (s * mFourier b θ * ev (RingHom.id ℂ) ((2:ℤ) • θ) D).im = 0) →
    (∃ t : UnitAddTorus (Fin d), 0 < (s * mFourier b t * ev (RingHom.id ℂ) ((2:ℤ) • t) D).re) ∧
    (∃ t : UnitAddTorus (Fin d), (s * mFourier b t * ev (RingHom.id ℂ) ((2:ℤ) • t) D).re < 0)

def frequencies (h : Fin r → Direction d) (b : Direction d) (j : Fin r) : Direction d :=
  b + (h j + h j)

def coefficients (g : Vec m) (c : Fin r → Pair m) (s : Pair m) (j : Fin r) : Pair m :=
  pairMul g s (c j)

def phaseRows (h : Fin r → Direction d) (g : Vec m) (c : Fin r → Pair m)
    (q : Direction d × Pair m) : Rows m d :=
  terms (frequencies h q.1) (coefficients g c q.2)

theorem evaluate (h : Fin r → Direction d) (g : Vec m) (c : Fin r → Pair m)
    (q : Direction d × Pair m) (x : ℝ) (hx : defining g x = 0) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (poly x (phaseRows h g c q)) =
      pairValue q.2 x * mFourier q.1 θ *
        ev (RingHom.id ℂ) ((2:ℤ) • θ) (poly x (terms h c)) := by
  rw [phaseRows,EffectiveOpen.eval_terms,EffectiveOpen.eval_terms,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have twice : mFourier (h j) ((2:ℤ) • θ) = mFourier (h j + h j) θ := by
    simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, two_zsmul,
      Pi.add_apply, add_smul, smul_add]
  rw [frequencies,coefficients,pairValue_mul g _ _ x hx,twice,mFourier_add]
  ring

def phaseTest (a : Arithmetic m) (h : Fin r → Direction d) (c : Fin r → Pair m)
    (q : Direction d × Pair m) : Bool :=
  let p := phaseRows h a.g c q
  !(samePair a q.2 0) && samePoly a p (adjoint p)

theorem phaseTest_iff (a : Arithmetic m) (x : ℝ) (valid : Valid a x)
    (h : Fin r → Direction d) (c : Fin r → Pair m) (q : Direction d × Pair m) :
    phaseTest a h c q = true ↔ pairValue q.2 x ≠ 0 ∧
      ∀ θ : UnitAddTorus (Fin d), (pairValue q.2 x * mFourier q.1 θ *
        ev (RingHom.id ℂ) ((2:ℤ) • θ) (poly x (terms h c))).im = 0 := by
  have zero : pairValue (0 : Pair m) x = 0 := by
    apply Complex.ext <;> simp [pairValue,value]
  simp only [phaseTest,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    samePair_spec valid,samePoly_spec valid,zero]
  refine and_congr_right fun _ => ?_
  constructor
  · intro eq θ
    have e := congrArg (ev (RingHom.id ℂ) θ) eq.symm
    rw [eval_adjoint,evaluate h a.g c q x valid.root θ] at e
    exact Complex.conj_eq_iff_im.mp e
  · intro hi
    apply ev_ext (RingHom.id ℂ)
    intro θ
    rw [eval_adjoint,evaluate h a.g c q x valid.root θ]
    exact (Complex.conj_eq_iff_im.mpr (hi θ)).symm

def proposal (d m k : ℕ) : Direction d × Pair m :=
  (Encodable.decode (α := Direction d × Pair m) k).getD (0,0)

theorem proposal_exists (h : Fin r → Direction d) (g : Vec m) (l u : ℚ) (c : Fin r → Pair m)
    (ok : ∃ x, RootCertificate g l u x ∧ AdmitsPhase m (poly x (terms h c)) x) :
    ∃ k, phaseTest (fieldData g l u (ok.imp fun _ a => a.1)) h c (proposal d m k) = true := by
  obtain ⟨x,cert,b,s,hs,hreal⟩ := ok
  refine ⟨Encodable.encode (b,s), ?_⟩
  rw [phaseTest_iff _ x (fieldData_valid g l u x cert)]
  simpa [proposal] using And.intro hs hreal

/-- Search over the integer shift and the power-basis code of the scalar. -/
def normalize (h : Fin r → Direction d) (g : Vec m) (l u : ℚ) (c : Fin r → Pair m)
    (ok : ∃ x, RootCertificate g l u x ∧ AdmitsPhase m (poly x (terms h c)) x) :
    Direction d × Pair m :=
  proposal d m (Nat.find (proposal_exists h g l u c ok))

theorem normalize_spec (h : Fin r → Direction d) (g : Vec m) (l u : ℚ) (c : Fin r → Pair m)
    (x : ℝ) (cert : RootCertificate g l u x) (phase : AdmitsPhase m (poly x (terms h c)) x) :
    let q := normalize h g l u c ⟨x,cert,phase⟩
    pairValue q.2 x ≠ 0 ∧ ∀ θ : UnitAddTorus (Fin d), (pairValue q.2 x * mFourier q.1 θ *
      ev (RingHom.id ℂ) ((2:ℤ) • θ) (poly x (terms h c))).im = 0 :=
  (phaseTest_iff _ x (fieldData_valid g l u x cert) h c _).mp
    (Nat.find_spec (proposal_exists h g l u c ⟨x,cert,phase⟩))

def Both (a : Arithmetic m) (p : Rows m d) : Prop :=
  (∃ k, powerTest a p k = true) ∧ (∃ k, powerTest a (neg p) k = true)

noncomputable def asReal (x : ℝ) (p : Rows m d) : C(UnitAddTorus (Fin d),ℝ) :=
  ⟨fun θ => (ev (RingHom.id ℂ) θ (poly x p)).re,
    Complex.continuous_re.comp (evaluation_continuous x p)⟩

theorem asReal_spec (x : ℝ) (p : Rows m d)
    (real : ∀ θ, (ev (RingHom.id ℂ) θ (poly x p)).im = 0) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (poly x p) = (asReal x p θ : ℂ) :=
  Complex.ext rfl (real θ)

theorem both_complete (a : Arithmetic m) (x : ℝ) (valid : Valid a x) (p : Rows m d)
    (real : ∀ θ, (ev (RingHom.id ℂ) θ (poly x p)).im = 0)
    (pos : ∃ θ, 0 < (ev (RingHom.id ℂ) θ (poly x p)).re)
    (neg' : ∃ θ, (ev (RingHom.id ℂ) θ (poly x p)).re < 0) : Both a p := by
  have rep := asReal_spec x p real
  refine ⟨positive_complete a x valid p (asReal x p) rep pos,
    positive_complete a x valid (neg p) (-asReal x p) ?_ ?_⟩
  · intro θ
    simp [poly_neg,rep]
  · obtain ⟨θ,hθ⟩ := neg'
    exact ⟨θ,neg_pos.mpr hθ⟩

def findCuts (a : Arithmetic m) (p : Rows m d) (ok : Both a p) : List (Direction d) :=
  cutsOf a.g a.l a.u p (Nat.find ok.1) ++ cutsOf a.g a.l a.u (neg p) (Nat.find ok.2)

theorem findCuts_correct (a : Arithmetic m) (x : ℝ) (valid : Valid a x) (p : Rows m d)
    (real : ∀ θ, (ev (RingHom.id ℂ) θ (poly x p)).im = 0) (ok : Both a p) :
    let E := findCuts a p ok
    (∀ b ∈ E, b ≠ 0) ∧ ∀ v : Fin d → ℝ, (∀ b ∈ E, ∑ i, (b i : ℝ) * v i ≠ 0) →
      ∃ t : ℝ, ev (RingHom.id ℂ) (fun i => ((v i * t : ℝ) : UnitAddCircle)) (poly x p) = 0 := by
  intro E
  constructor
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact cut_proper _ _ _ _ _ hb
    · exact cut_proper _ _ _ _ _ hb
  · intro v avoid
    let f := asReal x p
    have rep (θ) : ev (RingHom.id ℂ) θ (poly x p) = (f θ:ℂ) := asReal_spec x p real θ
    obtain ⟨t₁,h₁⟩ := EffectiveOpen.sound a x valid p f rep _ (Nat.find_spec ok.1) v
      (fun b hb => avoid b (List.mem_append_left _ hb))
    obtain ⟨t₂,h₂⟩ := EffectiveOpen.sound a x valid (neg p) (-f)
      (fun θ => by simp [poly_neg,rep]) _ (Nat.find_spec ok.2) v
      (fun b hb => avoid b (List.mem_append_right _ hb))
    let flow (t : ℝ) : UnitAddTorus (Fin d) := fun i => ((v i*t:ℝ):UnitAddCircle)
    have lo : f (flow t₂) < 0 := neg_pos.mp h₂
    have hi : 0 < f (flow t₁) := h₁
    have hc : Continuous flow := by
      apply continuous_pi
      intro i
      exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id)
    obtain ⟨t,ht⟩ := intermediate_value_univ t₂ t₁ (f.continuous.comp hc) ⟨lo.le,hi.le⟩
    refine ⟨t,?_⟩
    change ev (RingHom.id ℂ) (flow t) (poly x p) = 0
    rw [rep,show f (flow t) = 0 from ht,Complex.ofReal_zero]

theorem signs_for_code (h : Fin r → Direction d) (g : Vec m) (l u : ℚ)
    (c : Fin r → Pair m)
    (ok : ∃ x, RootCertificate g l u x ∧ AdmitsPhase m (poly x (terms h c)) x ∧
      Signs (poly x (terms h c))) :
    let a := fieldData g l u (ok.imp fun _ hx => hx.1)
    let q := normalize h g l u c (ok.imp fun _ hx => ⟨hx.1,hx.2.1⟩)
    Both a (phaseRows h g c q) := by
  obtain ⟨x,cert,phase,signs⟩ := ok
  intro a q
  have spec := normalize_spec h g l u c x cert phase
  obtain ⟨hi,lo⟩ := signs q.1 (pairValue q.2 x) spec.1 spec.2
  apply both_complete a x (fieldData_valid g l u x cert)
  · intro θ
    rw [evaluate h g c q x cert.root]
    exact spec.2 θ
  · simpa only [evaluate h g c q x cert.root] using hi
  · simpa only [evaluate h g c q x cert.root] using lo

/-- Compute the finite family of exceptional rows from the exponent and
coefficient arrays of D. Only proven promises are erased at runtime. -/
def rows (h : Fin r → Direction d) (g : Vec m) (l u : ℚ) (c : Fin r → Pair m)
    (ok : ∃ x, RootCertificate g l u x ∧ AdmitsPhase m (poly x (terms h c)) x ∧
      Signs (poly x (terms h c))) : List (Direction d) :=
  let a := fieldData g l u (ok.imp fun _ hx => hx.1)
  let q := normalize h g l u c (ok.imp fun _ hx => ⟨hx.1,hx.2.1⟩)
  findCuts a (phaseRows h g c q) (signs_for_code h g l u c ok)

/-- Every velocity outside the computed proper hyperplanes reaches a zero of D. -/
theorem rows_correct (h : Fin r → Direction d) (g : Vec m) (l u : ℚ) (c : Fin r → Pair m)
    (x : ℝ) (cert : RootCertificate g l u x) (phase : AdmitsPhase m (poly x (terms h c)) x)
    (signs : Signs (poly x (terms h c))) :
    let E := rows h g l u c ⟨x,cert,phase,signs⟩
    (∀ b ∈ E, b ≠ 0) ∧ ∀ v : Fin d → ℝ, (∀ b ∈ E, ∑ i, (b i : ℝ) * v i ≠ 0) →
      ∃ t : ℝ, ev (RingHom.id ℂ) (fun i => ((v i * t : ℝ) : UnitAddCircle))
        (poly x (terms h c)) = 0 := by
  let a := fieldData g l u ⟨x,cert⟩
  let q := normalize h g l u c ⟨x,cert,phase⟩
  let p := phaseRows h g c q
  have spec := normalize_spec h g l u c x cert phase
  have real (θ) : (ev (RingHom.id ℂ) θ (poly x p)).im = 0 := by
    rw [show p = phaseRows h g c q from rfl, evaluate h g c q x cert.root]
    exact spec.2 θ
  have result := findCuts_correct a x (fieldData_valid g l u x cert) p real
    (signs_for_code h g l u c ⟨x,cert,phase,signs⟩)
  refine ⟨result.1,?_⟩
  intro v avoid
  obtain ⟨t,ht⟩ := result.2 v avoid
  let θ : UnitAddTorus (Fin d) := fun i => ((v i * t : ℝ) : UnitAddCircle)
  have hchar : mFourier q.1 θ ≠ 0 := by
    intro he
    have hh : mFourier (q.1 + -q.1) θ = mFourier q.1 θ * mFourier (-q.1) θ := mFourier_add
    simp [he,mFourier_zero] at hh
  have hd : (fun i => ((v i * (2*t) : ℝ) : UnitAddCircle)) = (2:ℤ) • θ := by
    funext i
    change ((v i * (2*t) : ℝ) : UnitAddCircle) = (2:ℤ) • ((v i * t : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_ofNat]
    congr 1
    ring
  refine ⟨2*t,?_⟩
  rw [hd]
  change ev (RingHom.id ℂ) θ (poly x (phaseRows h g c q)) = 0 at ht
  rw [evaluate h g c q x cert.root] at ht
  exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero spec.1 hchar)

end SinSum.NormalizeCode
