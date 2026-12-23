module

public import SinSum.ReferencePower
public import SinSum.RationalTree

@[expose] public section

/-! All branches of the finite lower-bound proof use polynomial, coefficient,
or modular checks. The tree applies to any supplied exact algebraic level field. -/
open scoped BigOperators Matrix Polynomial
open Polynomial
namespace SinSum.Descent
open Elimination MomentCuts Mann
variable {K F : Type*} [Field K] [Field F] {n d : ℕ}

/-- All usable pivot choices can be listed using just tests of integer coordinates. -/
def pivotRows (S : List (Fin (d+1) → ℤ)) : List (Cut d) :=
  S.flatMap fun h => (List.finRange (d+1)).filterMap fun i =>
    if nz : h i ≠ 0 then some ⟨h,i,nz⟩ else none

theorem pivotRows_complete {S : List (Fin (d+1) → ℤ)} {h : Fin (d+1) → ℤ}
    (hh : h∈S) (hn : h≠0) : ∃ k∈pivotRows S, k.row=h := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change h i≠0 at hi
  refine ⟨⟨h,i,hi⟩,List.mem_flatMap.mpr ⟨h,hh,List.mem_filterMap.mpr ⟨i,by simp,?_⟩⟩,rfl⟩
  simp [hi]

inductive PowerSplit (φ : F →+* ℂ) (η : K →+* F) (j : F) (c : K) (B : IMat n (d+1)) :
    List (Cut d) → Prop where
  | openLevel (w : PowerCheck φ (waveLevel η j B c)) : PowerSplit φ η j c B (pivotRows w.rows)
  | signs (v : Fin (d+1) → ℤ) (adm : ∀ i, 0<∑ k,B i k*v k)
      (w : SignCertificate φ η j (augmented B v) c) :
      PowerSplit φ η j c B (pivotRows (projectRows w.rows))

private theorem cover_of_hits {B : IMat n (d+1)} {y : ℝ} (S : List (Fin (d+1) → ℤ))
    (proper : ∀ h∈S,h≠0) (hits : ∀ z, (∀ h∈S,(∑ i,h i*z i)≠0) →
      ∃ t,y≤torusWave B (integerCircle z t)) : CoversBelow B y (pivotRows S) := by
  intro z _ low
  by_contra! no
  obtain ⟨t,ht⟩ := hits z (fun h hh => by
    obtain ⟨k,hk,rfl⟩ := pivotRows_complete hh (proper h hh)
    exact no k hk)
  exact low.not_ge (ht.trans (circle_bound B z t))

theorem PowerSplit.cover (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F)
    (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I)
    {B : IMat n (d+1)} {c : K} {cuts : List (Cut d)} (w : PowerSplit φ η j c B cuts) :
    CoversBelow B (ψ c) cuts := by
  cases w with
  | openLevel w =>
    apply cover_of_hits _ (fun _ hh => w.proper hh)
    intro z hz
    obtain ⟨t,hh⟩ := open_power_hits φ ψ η hη j hj B c w z hz
    exact ⟨t,hh.le⟩
  | signs v hv w =>
    apply cover_of_hits _ (fun _ hh => projectRows_proper hh)
    intro z hz
    obtain ⟨t,hh⟩ := w.projected_hits φ ψ η hη j hj B v hv z hz
    exact ⟨t,hh.ge⟩

abbrev PowerTree (φ : F →+* ℂ) (η : K →+* F) (j : F) (c : K)
    (cs : List ℚ) (l u : ℚ) (h : CertifiedRoot cs l u) (B : IMat n d) :=
  RationalTree cs l u h (fun _ A cuts => PowerSplit φ η j c A cuts) B

theorem PowerTree.sound (φ : F →+* ℂ) (ψ : K →+* ℝ) (η : K →+* F)
    (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I) {c : K}
    {cs : List ℚ} {l u : ℚ} (h : CertifiedRoot cs l u)
    (sep : Grid.Isolates (coefficientPolynomial cs) (ψ c) l u)
    (hy : aeval (imaginaryValue (ψ c)) (coefficientPolynomial cs)=0)
    {B : IMat n d} (tree : PowerTree φ η j c cs l u h B) : LowerTree (ψ c) B := by
  induction tree with
  | @modular d A leaf =>
    apply LowerTree.hit
    intro z hz
    have hp (i) : 0<(A *ᵥ z) i := by
      have hh : (0:ℝ)<((A *ᵥ z) i:ℝ) := hz i
      exact_mod_cast hh
    obtain ⟨t,_,ht⟩ := (torsionAvoidanceCheck_all A cs l u h sep hy).mp leaf z hp
    exact ⟨t,ht⟩
  | split cuts accepted children ih => exact .branch cuts (PowerSplit.cover φ ψ η hη j hj accepted) ih

theorem PowerTree.complete [CharZero K] (hn : 0<n) (φ : F →+* ℂ) (ψ : K →+* ℝ)
    (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I)
    {c : K} (hc : c≠0) {cs : List ℚ} {l u : ℚ} (h : CertifiedRoot cs l u)
    (sep : Grid.Isolates (coefficientPolynomial cs) (ψ c) l u)
    (hy : aeval (imaginaryValue (ψ c)) (coefficientPolynomial cs)=0)
    (B : IMat n d) (lower : ∀ z, Positive (intFreq B z) → ψ c≤peak (intFreq B z)) :
    PowerTree φ η j c cs l u h B := by
  classical
  induction d with
  | zero =>
    apply RationalTree.modular
    apply (torsionAvoidanceCheck_all B cs l u h sep hy).mpr
    intro z hz
    have hh := hz ⟨0,hn⟩
    simp [Matrix.mulVec,dotProduct] at hh
  | succ d ih =>
    by_cases leaf : torsionAvoidanceCheck B cs l u h=false
    · exact RationalTree.modular leaf
    obtain ⟨v,hv,avoid⟩ := (torsionAvoidanceCheck_correct B cs l u h sep hy).mp (by simpa using leaf)
    have haveSplit : ∃ cuts,PowerSplit φ η j c B cuts := by
      by_cases hmax : ∀ t,torusWave B t≤ψ c
      · have href (t : UnitAddCircle) (ht : ∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) :
            torusWave B (fun i => v i • t)≠ψ c := fun he => avoid ⟨t,ht,he⟩
        rcases reference_power_cases (Nat.zero_lt_succ _) φ ψ η hη j hj B v hv hc hmax href with witness|improves
        · obtain ⟨w⟩ := witness
          exact ⟨_,.signs v hv w⟩
        · obtain ⟨z,hz,b,hb,hall⟩ := improves
          have hp : Positive (intFreq B z) := fun i => (Int.cast_pos.mpr (hz i) : (0:ℝ)<((B *ᵥ z) i:ℝ))
          exact (hb.not_ge ((lower z hp).trans (circle_upper B z b hall))).elim
      · push_neg at hmax
        obtain ⟨w⟩ := open_power_exists φ ψ η hη j hj B c hmax
        exact ⟨_,.openLevel w⟩
    obtain ⟨cuts,w⟩ := haveSplit
    refine RationalTree.split cuts w (fun k _ => ih _ ?_)
    intro z hp
    have he : intFreq (B*cutMatrix k.row k.pivot) z = intFreq B (cutMatrix k.row k.pivot *ᵥ z) := by
      funext i; simp [intFreq,Matrix.mulVec_mulVec]
    rw [he] at hp ⊢
    exact lower _ hp

/-- A finite tree using coefficient inequalities, identities of Laurent polynomials,
and executable modular leaves characterizes precisely the true lower bounds. -/
theorem power_tree_iff_lower [CharZero K] (hn : 0<n) (φ : F →+* ℂ) (ψ : K →+* ℝ)
    (η : K →+* F) (hη : ∀ a,φ (η a)=(ψ a:ℂ)) (j : F) (hj : φ j=Complex.I)
    {c : K} (hc : c≠0) {cs : List ℚ} {l u : ℚ} (h : CertifiedRoot cs l u)
    (sep : Grid.Isolates (coefficientPolynomial cs) (ψ c) l u)
    (hy : aeval (imaginaryValue (ψ c)) (coefficientPolynomial cs)=0) :
    PowerTree φ η j c cs l u h (1 : IMat n n) ↔ ψ c≤M n :=
  ⟨fun tree => lower_bound (PowerTree.sound φ ψ η hη j hj h sep hy tree),
   fun hl => PowerTree.complete hn φ ψ η hη j hj hc h sep hy _ (fun z hz => hl.trans (M_le_peak hz))⟩

end SinSum.Descent
