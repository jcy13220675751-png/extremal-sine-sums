module

public import SinSum.RawBranch

@[expose] public section

/-! A bounded, executable search for an entire finite lower-bound certificate.
The cap bounds natural witness codes at every node. Strict dimension descent
makes each individual Boolean check terminate regardless of its answer. -/
open scoped BigOperators Matrix Polynomial
open Polynomial
namespace SinSum.RawLower
open Mann Descent
variable {m n d : ℕ}

def bounded (a : Arithmetic m) (cs : List ℚ) (l u : ℚ) (cert : CertifiedRoot cs l u) (cap : ℕ) :
    (d : ℕ) → IMat n d → Bool
  | 0,B => !(torsionAvoidanceCheck B cs l u cert)
  | d+1,B => if torsionAvoidanceCheck B cs l u cert = false then true else
    (List.range cap).any fun code => match checkedCode a B code with
      | none => false
      | some cuts => cuts.all fun c => bounded a cs l u cert cap d (B*cutMatrix c.row c.pivot)

private theorem succ_test (a : Arithmetic m) (cs : List ℚ) (l u : ℚ) (cert : CertifiedRoot cs l u)
    (cap : ℕ) (B : IMat n (d+1)) : bounded a cs l u cert cap (d+1) B=true ↔
    torsionAvoidanceCheck B cs l u cert=false ∨ ∃ code<cap,∃ cuts,checkedCode a B code=some cuts ∧
      ∀ c∈cuts,bounded a cs l u cert cap d (B*cutMatrix c.row c.pivot)=true := by
  by_cases leaf : torsionAvoidanceCheck B cs l u cert=false
  · simp [bounded,leaf]
  · have yes : torsionAvoidanceCheck B cs l u cert=true := by simpa using leaf
    simp [bounded,yes,List.any_eq_true] 
    constructor
    · rintro ⟨code,hb,hcheck⟩
      cases he : checkedCode a B code with
      | none => simp [he] at hcheck
      | some cuts => exact ⟨code,hb,cuts,he,by simpa [he] using hcheck⟩
    · rintro ⟨code,hb,cuts,he,all⟩
      exact ⟨code,hb,by simpa [he] using all⟩

theorem bounded_mono (a : Arithmetic m) (cs : List ℚ) (l u : ℚ) (cert : CertifiedRoot cs l u)
    {c C : ℕ} (hc : c≤C) (B : IMat n d) :
    bounded a cs l u cert c d B=true → bounded a cs l u cert C d B=true := by
  induction d with
  | zero => exact id
  | succ d ih =>
    rw [succ_test,succ_test]
    rintro (leaf|⟨code,hi,cuts,he,hc'⟩)
    · exact Or.inl leaf
    · exact Or.inr ⟨code,hi.trans_le hc,cuts,he,fun k hk => ih _ (hc' k hk)⟩

private theorem finite_cap {A : Type*} (S : List A) (P : A → ℕ → Prop)
    (mono : ∀ a c C,c≤C → P a c → P a C) (hex : ∀ a∈S,∃ c,P a c) :
    ∃ C,∀ a∈S,P a C := by
  induction S with
  | nil => exact ⟨0,by simp⟩
  | cons a S ih =>
    obtain ⟨c,hc⟩ := hex a (by simp)
    obtain ⟨C,hC⟩ := ih (fun b hb => hex b (by simp [hb]))
    refine ⟨max c C,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with e|e
    · subst b; exact mono a _ _ (le_max_left ..) hc
    · exact mono b _ _ (le_max_right ..) (hC b e)

theorem bounded_sound {a : Arithmetic m} {x : ℝ} (valid : Valid a x)
    (cs : List ℚ) (l u : ℚ) (cert : CertifiedRoot cs l u)
    (sep : Grid.Isolates (coefficientPolynomial cs) x l u)
    (root : aeval (imaginaryValue x) (coefficientPolynomial cs)=0)
    (cap : ℕ) (B : IMat n d) (accepted : bounded a cs l u cert cap d B=true) : LowerTree x B := by
  have leaf {q : ℕ} (A : IMat n q) (hl : torsionAvoidanceCheck A cs l u cert=false) : LowerTree x A := by
    apply LowerTree.hit
    intro z hz
    have hp (i) : 0<(A *ᵥ z) i := by have hh := hz i; change (0:ℝ)<((A *ᵥ z) i:ℝ) at hh; exact_mod_cast hh
    obtain ⟨t,_,ht⟩ := (torsionAvoidanceCheck_all A cs l u cert sep root).mp hl z hp
    exact ⟨t,ht⟩
  induction d with
  | zero => exact leaf B (by simpa [bounded] using accepted)
  | succ d ih =>
    rcases (succ_test ..).mp accepted with hleaf|⟨code,_,cuts,check,hc⟩
    · exact leaf _ hleaf
    · exact .branch cuts (checkedCode_sound valid B code cuts check) (fun k hk => ih _ (hc k hk))

theorem bounded_complete (hn : 0<n) {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (hx : x≠0)
    (cs : List ℚ) (l u : ℚ) (cert : CertifiedRoot cs l u)
    (sep : Grid.Isolates (coefficientPolynomial cs) x l u)
    (root : aeval (imaginaryValue x) (coefficientPolynomial cs)=0)
    (B : IMat n d) (lower : ∀ z,Positive (intFreq B z) → x≤peak (intFreq B z)) :
    ∃ cap,bounded a cs l u cert cap d B=true := by
  classical
  induction d with
  | zero =>
    refine ⟨0,?_⟩
    have leaf : torsionAvoidanceCheck B cs l u cert=false := by
      apply (torsionAvoidanceCheck_all B cs l u cert sep root).mpr
      intro z hz
      have hh := hz ⟨0,hn⟩
      simp [Matrix.mulVec,dotProduct] at hh
    simp [bounded,leaf]
  | succ d ih =>
    by_cases leaf : torsionAvoidanceCheck B cs l u cert=false
    · exact ⟨0,(succ_test ..).mpr (Or.inl leaf)⟩
    obtain ⟨v,hv,avoid⟩ := (torsionAvoidanceCheck_correct B cs l u cert sep root).mp (by simpa using leaf)
    obtain ⟨code,cuts,he⟩ := checkedCode_complete valid hx B lower v hv avoid
    let child (k : Cut d) := B*cutMatrix k.row k.pivot
    have children (k : Cut d) : ∃ cap,bounded a cs l u cert cap d (child k)=true := by
      apply ih (child k)
      intro z hp
      have heq : intFreq (child k) z=intFreq B (cutMatrix k.row k.pivot *ᵥ z) := by
        funext i; simp [child,intFreq,Matrix.mulVec_mulVec]
      rw [heq] at hp ⊢
      exact lower _ hp
    obtain ⟨C,hC⟩ := finite_cap cuts (fun k c => bounded a cs l u cert c d (child k)=true)
      (fun k _ _ h => bounded_mono a cs l u cert h (child k)) (fun k _ => children k)
    refine ⟨max (code+1) C,(succ_test ..).mpr (Or.inr ⟨code,?_,cuts,he,?_⟩)⟩
    · exact (Nat.lt_succ_self code).trans_le (le_max_left ..)
    · exact fun k hk => bounded_mono a cs l u cert (le_max_right ..) _ (hC k hk)

def lowerCheck (n : ℕ) (a : Arithmetic m) (cs : List ℚ) (l u : ℚ) (h : CertifiedRoot cs l u) (cap : ℕ) :=
  bounded a cs l u h cap n (1 : IMat n n)

/-- For a nonzero isolated algebraic level, this sequence of rational
Boolean checks succeeds at a finite stage exactly when the proposed lower bound is true. -/
theorem lowerCheck_iff (hn : 0<n) {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (hx : x≠0)
    (cs : List ℚ) (l u : ℚ) (cert : CertifiedRoot cs l u)
    (sep : Grid.Isolates (coefficientPolynomial cs) x l u)
    (root : aeval (imaginaryValue x) (coefficientPolynomial cs)=0) :
    (∃ cap,lowerCheck n a cs l u cert cap=true) ↔ x≤M n := by
  constructor
  · rintro ⟨c,hc⟩; exact lower_bound (bounded_sound valid cs l u cert sep root c _ hc)
  · intro h
    exact bounded_complete hn valid hx cs l u cert sep root _ (fun _ hpos => h.trans (M_le_peak hpos))

end SinSum.RawLower
