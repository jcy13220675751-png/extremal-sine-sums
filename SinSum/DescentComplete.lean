module

public import SinSum.FiniteDescent
public import SinSum.ReferenceBranch
public import SinSum.TorsionDecision
public import SinSum.CriticalValues

@[expose] public section

/-! Completeness of finite lower-bound trees with modular leaves and
hyperplane splits. Every node is an integer matrix and the dimension
strictly decreases along every branch. -/
open scoped BigOperators Matrix
namespace SinSum.Descent
open Elimination Mann LocalDigits

def Generic {n d : ℕ} (B : IMat n (d+1)) (c : ℝ) (cuts : List (Cut d)) : Prop :=
  ∀ v : Fin (d+1) → ℝ, (∀ h ∈ cuts, (∑ i, (h.row i:ℝ)*v i) ≠ 0) →
    ∃ t : ℝ, c ≤ torusWave B (fun i => ((v i*t:ℝ):UnitAddCircle))

private theorem generic_cover {n d : ℕ} {B : IMat n (d+1)} {c : ℝ} {cuts : List (Cut d)}
    (hg : Generic B c cuts) : CoversBelow B c cuts := by
  intro z _ hz
  by_contra! hno
  obtain ⟨t,ht⟩ := hg (fun i => (z i:ℝ)) (fun h hh => by
    change (∑ i, (h.row i:ℝ)*(z i:ℝ)) ≠ 0
    exact_mod_cast hno h hh)
  rw [torusWave_line,← intFreq_eq] at ht
  exact hz.not_ge (ht.trans (wave_le_peak _ _))

private theorem generic_of_rows {n d : ℕ} (B : IMat n (d+1)) (c : ℝ)
    (S : Finset (Fin (d+1) → ℤ)) (hs : ∀ h ∈ S, h ≠ 0)
    (hg : ∀ v : Fin (d+1) → ℝ, (∀ h ∈ S, (∑ i, (h i:ℝ)*v i) ≠ 0) →
      ∃ t : ℝ, c ≤ torusWave B (fun i => ((v i*t:ℝ):UnitAddCircle))) :
    ∃ cuts, Generic B c cuts := by
  obtain ⟨cuts,hcuts⟩ := cut_list S hs
  refine ⟨cuts,fun v hv => hg v (fun h hh => ?_)⟩
  obtain ⟨k,hk,rfl⟩ := hcuts h hh
  exact hv _ hk

theorem circle_upper {n d : ℕ} (B : IMat n d) (w : Fin d → ℤ) (b : ℝ)
    (hb : ∀ t : UnitAddCircle, torusWave B (fun i => w i • t) ≤ b) : peak (intFreq B w) ≤ b := by
  apply peak_le_iff.mpr
  intro x
  let t := x/(2*Real.pi)
  have hh := hb (t : UnitAddCircle)
  have he : (fun i => w i • (t:UnitAddCircle)) = fun i => (((w i:ℝ)*t:ℝ):UnitAddCircle) := by
    funext i; rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
  rw [he,torusWave_line,← intFreq_eq,show 2*Real.pi*t=x by dsimp [t]; field_simp] at hh
  exact hh

/-- The only leaves accepted here are false Boolean avoidance tests on the
finite arithmetic catalogue. A branch carries one finite generic level witness. -/
inductive ArithmeticTree {n : ℕ} (c : ℝ) : {d : ℕ} → IMat n d → Prop where
  | modular {d} {B : IMat n d}
      (leaf : coneListCheck B (sineCatalogue B (sineMinpoly c) c) = false) : ArithmeticTree c B
  | split {d} {B : IMat n (d+1)} (cuts : List (Cut d)) (generic : Generic B c cuts)
      (children : ∀ h ∈ cuts, ArithmeticTree c (B*cutMatrix h.row h.pivot)) : ArithmeticTree c B

theorem ArithmeticTree.toLowerTree {n d : ℕ} {B : IMat n d} {c : ℝ}
    (hc : c ≠ 0) (ha : IsAlgebraic ℚ c) (tree : ArithmeticTree c B) : LowerTree c B := by
  induction tree with
  | @modular d B leaf =>
    apply LowerTree.hit
    intro z hz
    have hp (i) : 0 < (B *ᵥ z) i := by
      have hi : (0:ℝ) < ((B *ᵥ z) i:ℝ) := hz i
      exact_mod_cast hi
    obtain ⟨t,_,ht⟩ := (all_circles_hit_iff B c hc ha).mp leaf z hp
    exact ⟨t,ht⟩
  | split cuts generic children ih => exact .branch cuts (generic_cover generic) ih

theorem ArithmeticTree.complete {n : ℕ} (hn : 0<n) {c : ℝ} (hc : c ≠ 0)
    (ha : IsAlgebraic ℚ c) {d : ℕ} (B : IMat n d)
    (lower : ∀ z, Positive (intFreq B z) → c ≤ peak (intFreq B z)) : ArithmeticTree c B := by
  classical
  induction d with
  | zero =>
    apply ArithmeticTree.modular
    apply (all_circles_hit_iff B c hc ha).mpr
    intro z hz
    have h := hz ⟨0,hn⟩
    simp [Matrix.mulVec,dotProduct] at h
  | succ d ih =>
    by_cases leaf : coneListCheck B (sineCatalogue B (sineMinpoly c) c) = false
    · exact .modular leaf
    have htrue : coneListCheck B (sineCatalogue B (sineMinpoly c) c) = true := by simpa using leaf
    obtain ⟨v,hv,avoid⟩ := (catalogueCheck_correct B _ (sineMinpoly_ne_zero ha) c hc
      (minpoly.aeval _ _)).mp htrue
    have cutExists : ∃ cuts, Generic B c cuts := by
      by_cases hmax : ∀ x, torusWave B x ≤ c
      · have href (t : UnitAddCircle) (ht : ∃ q : ℕ, 0<q ∧ (q:ℤ) • t=0) :
            torusWave B (fun i => v i • t) ≠ c := fun h => avoid ⟨t,ht,h⟩
        rcases reference_branch (Nat.zero_lt_succ _) (RingHom.id ℝ) B v hv hc hmax href with hits|improves
        · obtain ⟨S,hs,hg⟩ := hits
          apply generic_of_rows B c S hs
          intro u hu
          obtain ⟨t,ht⟩ := hg u hu
          exact ⟨t,ht.ge⟩
        · obtain ⟨w,hw,b,hb,hall⟩ := improves
          have hp : Positive (intFreq B w) := fun i =>
            (Int.cast_pos.mpr (hw i) : (0:ℝ)<((B *ᵥ w) i:ℝ))
          exact (hb.not_ge ((lower w hp).trans (circle_upper B w b hall))).elim
      · push_neg at hmax
        obtain ⟨S,hs,hforce⟩ := exists_finite_real_open_level (torusWave B) c hmax
        apply generic_of_rows B c S hs
        intro u hu
        by_contra! hno
        obtain ⟨h,hm,hd⟩ := hforce u (fun t => (hno t).le)
        exact hu h hm hd
    obtain ⟨cuts,hgeneric⟩ := cutExists
    refine .split cuts hgeneric (fun h _ => ih _ ?_)
    intro u hp
    have he : intFreq (B*cutMatrix h.row h.pivot) u =
        intFreq B (cutMatrix h.row h.pivot *ᵥ u) := by
      funext i; simp only [intFreq,Matrix.mulVec_mulVec]
    rw [he] at hp ⊢
    exact lower _ hp

/-- A finite arithmetic descent characterizes **every nonzero algebraic**
lower bound of the original extremal problem. -/
theorem tree_iff_lower {n : ℕ} (hn : 0<n) {c : ℝ} (hc : c≠0) (ha : IsAlgebraic ℚ c) :
    ArithmeticTree c (1 : IMat n n) ↔ c ≤ M n := by
  refine ⟨fun t => lower_bound (t.toLowerTree hc ha),fun hl => ArithmeticTree.complete hn hc ha _ ?_⟩
  exact fun z hz => hl.trans (M_le_peak hz)

theorem peak_strictly_positive {n : ℕ} (hn : 0<n) {a : Fin n → ℝ} (ha : Positive a) :
    0 < peak a := by
  let j : Fin n := ⟨0,hn⟩
  let s := ∑ i, a i
  have hs : 0 < s := Finset.sum_pos' (fun i _ => (ha i).le) ⟨j,Finset.mem_univ _,ha j⟩
  let x := Real.pi/(2*s)
  have hx : 0 < x := div_pos Real.pi_pos (by positivity)
  have hsin (i) : 0 < Real.sin (a i*x) := by
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (ha i) hx)
    have hi : a i ≤ s := Finset.single_le_sum (fun k _ => (ha k).le) (Finset.mem_univ i)
    have he : s*x = Real.pi/2 := by dsimp [x]; field_simp
    exact (mul_le_mul_of_nonneg_right hi hx.le).trans_lt (he ▸ (by linarith [Real.pi_pos]))
  exact (Finset.sum_pos' (fun i _ => (hsin i).le) ⟨j,Finset.mem_univ _,hsin j⟩).trans_le
    (wave_le_peak a x)

/-- An exact finite algebraic specification of all integer optimizing tuples.
The existence of the finite tree is an independently verified lower-bound
condition; its univariate root value supplies the matching upper bound. -/
theorem optimizer_iff_tree {n : ℕ} (hn : 0<n) (b : Fin n → ℕ) (hb : ∀ i, 0<b i) :
    peak (ofNat b) = M n ↔ ArithmeticTree (rootFormula b) (1 : IMat n n) := by
  have hpos : Positive (ofNat b) := fun i => (Nat.cast_pos.mpr (hb i) : (0:ℝ)<(b i:ℝ))
  have h := peak_strictly_positive hn hpos
  rw [rootFormula_eq_peak (a := b) ⟨⟨0,hn⟩,hb _⟩,tree_iff_lower hn h.ne' (integer_peak_isAlgebraic b)]
  exact ⟨Eq.le,fun hl => le_antisymm hl (M_le_peak hpos)⟩

theorem exact_tree_exists {n : ℕ} (hn : 0<n) :
    ∃ b : Fin n → ℕ, (∀ i, 0<b i) ∧ M n = rootFormula b ∧
      ArithmeticTree (rootFormula b) (1 : IMat n n) := by
  obtain ⟨b,hb,hbM⟩ := integer_optimizer_exists n
  exact ⟨b,hb,hbM.symm.trans (rootFormula_eq_peak (a := b) ⟨⟨0,hn⟩,hb _⟩).symm,
    (optimizer_iff_tree hn b hb).mp hbM⟩

end SinSum.Descent
