module

public import SinSum.SignSplit
public import SinSum.PositiveTranslate
public import SinSum.AssignedPrimes

@[expose] public section

/-! Sound finite descent certificates for lower bounds on the original real infimum. -/
open scoped Matrix BigOperators
namespace SinSum.Descent
open LocalDigits

def intFreq {n d : ℕ} (B : IMat n d) (z : Fin d → ℤ) : Fin n → ℝ :=
  fun i => ((B *ᵥ z) i : ℝ)

theorem intFreq_eq {n d : ℕ} (B : IMat n d) (z : Fin d → ℤ) :
    intFreq B z = realize B (fun i => (z i:ℝ)) := by
  funext i
  simp [intFreq,realize,Matrix.mulVec,dotProduct]

theorem circle_bound {n d : ℕ} (B : IMat n d) (z : Fin d → ℤ) (t : UnitAddCircle) :
    torusWave B (integerCircle z t) ≤ peak (intFreq B z) := by
  obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico t
  have he : integerCircle z (x : UnitAddCircle) = fun i => (((z i:ℝ)*x:ℝ):UnitAddCircle) := by
    funext i
    change z i • (x : UnitAddCircle) = _
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
  rw [he,torusWave_line,intFreq_eq]
  exact wave_le_peak _ _

/-- An arithmetic leaf. If the digit graph finds no admissible avoiding
direction, every admissible integer circle hits a fiber of the specified level. -/
theorem digit_leaf {n d m g : ℕ} {s : Fin m → ℕ} (B : IMat n d)
    (p : Fin g → ℕ) (hp : ∀ l, (p l).Prime)
    (hc : Pairwise (fun l t => (p l).Coprime (p t))) (k : Fin g → Fin m → ℕ)
    (A : (j : Fin m) → IMat (s j) d) (u : (j : Fin m) → IntVector (s j))
    (w : IntVector d) (hw : ∀ i, 0 < mulRows B w i) {c : ℝ} (hc0 : c ≠ 0)
    (inhab : ∀ j, ∃ x, Fiber.torusMap (A j) x = fun i => Torsion.phase (∏ l, (p l)^(k l j)) (u j i))
    (level : ∀ j x, Fiber.torusMap (A j) x = (fun i => Torsion.phase (∏ l, (p l)^(k l j)) (u j i)) →
        torusWave B x = c)
    (check : familyCheck p (fun l => (hp l).pos) k A u = false) :
    ∀ z, Positive (intFreq B z) → ∃ t : UnitAddCircle, torusWave B (integerCircle z t) = c := by
  intro z hz
  have hpos (i) : 0 < mulRows B z i := by
    have hi : (0:ℝ) < ((mulRows B z i:ℤ):ℝ) := hz i
    exact_mod_cast hi
  have hnon (j) : mulRows (A j) z ≠ 0 := by
    obtain ⟨x,hx⟩ := inhab j
    exact Fiber.nonzero_image_of_constant_fiber B (A j) z (fun i => (hpos i).ne') x hc0
      (fun y hy => level j y (hy.trans hx))
  have hhit : ∃ j, Torsion.Hits (mulRows (A j) z) (∏ l, (p l)^(k l j)) (u j) := by
    by_contra! h
    have he := (familyCheck_correct p hp hc k A u B w hw).mpr ⟨z,hpos,fun j => ⟨hnon j,h j⟩⟩
    simp [check] at he
  obtain ⟨j,t,ht⟩ := hhit
  refine ⟨t,level j _ (funext fun i => ?_)⟩
  change ∑ l, A j i l • (z l • t) = _
  simpa only [mulRows,Finset.sum_smul,mul_smul] using ht i

private theorem cut_int {d : ℕ} (h z : Fin (d+1) → ℤ) (j : Fin (d+1))
    (hz : ∑ i, h i*z i = 0) :
    cutMatrix h j *ᵥ (fun k => h j*z (j.succAbove k)) = (h j)^2 • z := by
  funext i
  refine j.succAboveCases ?_ (fun k => ?_) i
  · simp only [cutMatrix,Matrix.mulVec,dotProduct,if_true,neg_mul,← mul_assoc,
      Pi.smul_apply,smul_eq_mul]
    rw [Fin.sum_univ_succAbove (fun i => h i*z i) j] at hz
    rw [Finset.sum_neg_distrib]
    have e : (∑ k : Fin d, h (j.succAbove k) * h j * z (j.succAbove k)) =
        h j * ∑ k : Fin d, h (j.succAbove k)*z (j.succAbove k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e]
    linear_combination -(h j)*hz
  · simp [cutMatrix,Matrix.mulVec,dotProduct,Fin.succAbove_ne,ite_mul,pow_two,mul_assoc]

structure Cut (d : ℕ) where
  row : Fin (d+1) → ℤ
  pivot : Fin (d+1)
  nz : row pivot ≠ 0

theorem cut_list {d : ℕ} (S : Finset (Fin (d+1) → ℤ)) (hs : ∀ h ∈ S, h ≠ 0) :
    ∃ cuts : List (Cut d), ∀ h ∈ S, ∃ k ∈ cuts, k.row = h := by
  classical
  have hp (h : ↥S) : ∃ j, h.val j ≠ 0 := Function.ne_iff.mp (hs _ h.property)
  choose pivot nz using hp
  let mkCut (h : ↥S) : Cut d := ⟨h.val,pivot h,nz h⟩
  refine ⟨Finset.univ.toList.map mkCut,fun h hh => ?_⟩
  exact ⟨mkCut ⟨h,hh⟩,List.mem_map.mpr ⟨⟨h,hh⟩,by simp,rfl⟩,rfl⟩

def CoversBelow {n d : ℕ} (B : IMat n (d+1)) (c : ℝ) (cuts : List (Cut d)) : Prop :=
  ∀ z, Positive (intFreq B z) → peak (intFreq B z) < c → ∃ h ∈ cuts, ∑ i, h.row i*z i = 0

/-- A single point strictly above the threshold suffices for a finite split. -/
theorem open_cuts {n d : ℕ} (B : IMat n (d+1)) {c : ℝ} (above : ∃ x, c < torusWave B x) :
    ∃ cuts, CoversBelow B c cuts := by
  obtain ⟨S,hs,hforce⟩ := exists_finite_real_open_level (torusWave B) c above
  obtain ⟨cuts,hcuts⟩ := cut_list S hs
  refine ⟨cuts,fun z _ hz => ?_⟩
  obtain ⟨h,hm,hd⟩ := hforce (fun i => (z i:ℝ)) (fun t => by
    rw [torusWave_line,← intFreq_eq]
    exact (wave_le_peak _ _).trans hz.le)
  obtain ⟨k,hk,rfl⟩ := hcuts h hm
  exact ⟨k,hk,by exact_mod_cast hd⟩

/-- If a signed continuous divisor vanishes only on the level, crossing it
gives the same finite split even when the level is a torus maximum. -/
theorem signed_cuts {n d : ℕ} (B : IMat n (d+1)) (g : C(UnitAddTorus (Fin (d+1)),ℝ))
    {c : ℝ} (hp : ∃ x, 0 < g x) (hn : ∃ x, g x < 0)
    (level : ∀ x, g x = 0 → torusWave B x = c) : ∃ cuts, CoversBelow B c cuts := by
  classical
  obtain ⟨S,hs,hforce⟩ := sign_split g (torusWave B) c hp hn level
  obtain ⟨cuts,hcuts⟩ := cut_list S hs
  refine ⟨cuts,fun z _ hz => ?_⟩
  by_contra! hno
  have hmiss (h) (hm : h ∈ S) : (∑ i, (h i:ℝ)*(z i:ℝ)) ≠ 0 := by
    obtain ⟨k,hk,rfl⟩ := hcuts h hm
    exact_mod_cast hno k hk
  obtain ⟨t,ht⟩ := hforce (fun i => (z i:ℝ)) hmiss
  rw [torusWave_line,← intFreq_eq] at ht
  exact hz.not_ge (ht ▸ wave_le_peak _ _)

/-- Each branch contains finitely many lower-dimensional children. The cover
field is discharged by a strict torus sample or a sign-changing divisor. -/
inductive LowerTree {n : ℕ} (c : ℝ) : {d : ℕ} → IMat n d → Prop where
  | empty {d} {B : IMat n d} (h : ∀ z, ¬Positive (intFreq B z)) : LowerTree c B
  | hit {d} {B : IMat n d} (h : ∀ z, Positive (intFreq B z) →
      ∃ t : UnitAddCircle, torusWave B (integerCircle z t) = c) : LowerTree c B
  | branch {d} {B : IMat n (d+1)} (cuts : List (Cut d))
      (cover : CoversBelow B c cuts)
      (children : ∀ h ∈ cuts, LowerTree c (B*cutMatrix h.row h.pivot)) : LowerTree c B

theorem LowerTree.sound {n d : ℕ} {B : IMat n d} {c : ℝ} (tree : LowerTree c B) :
    ∀ z, Positive (intFreq B z) → c ≤ peak (intFreq B z) := by
  induction tree with
  | empty h => exact fun z hz => (h z hz).elim
  | @hit d B h =>
    intro z hz
    obtain ⟨t,ht⟩ := h z hz
    exact ht ▸ circle_bound B z t
  | @branch d B cuts cover children ih =>
    intro z hz
    by_contra! hlt
    obtain ⟨h,hm,hd⟩ := cover z hz hlt
    let u := fun k => h.row h.pivot*z (h.pivot.succAbove k)
    let a := (h.row h.pivot : ℝ)^2
    have ha : 0 < a := sq_pos_of_ne_zero (by exact_mod_cast h.nz)
    have he : intFreq (B*cutMatrix h.row h.pivot) u = fun i => a * intFreq B z i := by
      funext i
      simp only [intFreq,← Matrix.mulVec_mulVec,show cutMatrix h.row h.pivot *ᵥ u = _ from cut_int _ _ _ hd,
        Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_pow,a]
    have hpos : Positive (intFreq (B*cutMatrix h.row h.pivot) u) := by
      rw [he]; exact fun i => mul_pos ha (hz i)
    have hc := ih h hm u hpos
    rw [he,peak_scale _ ha.ne'] at hc
    exact hlt.not_ge hc

theorem lower_bound {n : ℕ} {c : ℝ} (tree : LowerTree c (1 : IMat n n)) : c ≤ M n := by
  rw [real_eq_integer]
  apply le_MI_iff.mpr
  intro b hb
  have he : intFreq (1 : IMat n n) (fun i => (b i:ℤ)) = ofNat b := by
    funext i; simp [intFreq,ofNat]
  rw [← he]
  apply tree.sound
  rw [he]
  intro i
  change (0:ℝ)<(b i:ℝ)
  exact_mod_cast hb i

theorem exact_of_tree {n : ℕ} {c : ℝ} (tree : LowerTree c (1 : IMat n n))
    (b : Fin n → ℕ) (hb : ∀ i, 0 < b i) (attains : peak (ofNat b) = c) : M n = c := by
  have hp : Positive (ofNat b) := fun i => (Nat.cast_pos.mpr (hb i) : (0:ℝ)<(b i:ℝ))
  exact le_antisymm ((M_le_peak hp).trans attains.le) (lower_bound tree)

end SinSum.Descent
