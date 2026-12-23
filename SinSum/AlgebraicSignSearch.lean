import SinSum.IsolateRoot
import SinSum.CoefficientCodes
import SinSum.RationalDivision

/-! A sign test at a selected root of an arbitrary rational annihilator.
Zero is certified by a common factor whose complementary factor misses the selected root. -/
open scoped Polynomial Topology
open Polynomial Set Filter
namespace SinSum.RootInterval
open Mann Coeffs

private def positiveBox (q : List ℚ) (I : ℚ×ℚ) : Bool := decide (0<(rangeValue I.1 I.2 q).1)
private def negativeBox (q : List ℚ) (I : ℚ×ℚ) : Bool := decide ((rangeValue I.1 I.2 q).2<0)

private theorem box_imp {q : List ℚ} {I : ℚ×ℚ} {x : ℝ} (hx : (I.1:ℝ)≤x ∧ x≤(I.2:ℝ)) :
    (positiveBox q I=true → 0<aeval x (coefficientPolynomial q)) ∧
    (negativeBox q I=true → aeval x (coefficientPolynomial q)<0) := by
  obtain ⟨hl,hu⟩ := range_bounds q I.1 I.2 x hx
  rw [← (range_cast q I.1 I.2).1] at hl
  rw [← (range_cast q I.1 I.2).2] at hu
  constructor
  · intro hh
    have e : 0<(rangeValue I.1 I.2 q).1 := of_decide_eq_true hh
    exact (show (0:ℝ)<((rangeValue I.1 I.2 q).1:ℝ) by exact_mod_cast e).trans_le hl
  · intro hh
    have e : (rangeValue I.1 I.2 q).2<0 := of_decide_eq_true hh
    exact hu.trans_lt (show ((rangeValue I.1 I.2 q).2:ℝ)<0 by exact_mod_cast e)

private theorem boxes_detect (q : List ℚ) {W : ℕ→ℚ×ℚ} {x : ℝ} (hw : Approximates W x) :
    (0<aeval x (coefficientPolynomial q) → ∃ k,positiveBox q (W k)=true) ∧
    (aeval x (coefficientPolynomial q)<0 → ∃ k,negativeBox q (W k)=true) := by
  let v := aeval x (coefficientPolynomial q)
  have lim : Tendsto (fun k => rangeValue ((W k).1:ℝ) ((W k).2:ℝ) q) atTop (𝓝 (v,v)) := by
    rw [show (v,v)=rangeValue x x q from (range_point q x).symm]
    exact ((range_continuous q).tendsto (x,x)).comp (hw.left.prodMk_nhds hw.right)
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (((continuous_fst.tendsto (v,v)).comp lim).eventually (Ioi_mem_nhds h)).exists
    change 0<(rangeValue ((W k).1:ℝ) ((W k).2:ℝ) q).1 at hk
    rw [← (range_cast q _ _).1] at hk
    exact ⟨k,decide_eq_true (by exact_mod_cast hk)⟩
  · intro h
    obtain ⟨k,hk⟩ := (((continuous_snd.tendsto (v,v)).comp lim).eventually (Iio_mem_nhds h)).exists
    change (rangeValue ((W k).1:ℝ) ((W k).2:ℝ) q).2<0 at hk
    rw [← (range_cast q _ _).2] at hk
    exact ⟨k,decide_eq_true (by exact_mod_cast hk)⟩

private abbrev SignWitness := ℕ × List ℚ × List ℚ × List ℚ
private def witnessAt (i : ℕ) : SignWitness := (Encodable.decode (α:=SignWitness) i).getD default

private def testSign (s q : List ℚ) (W : ℕ→ℚ×ℚ) (w : SignWitness) : Option Bool :=
  let (k,a,b,h) := w
  let I := W k
  if positiveBox q I then some true else if negativeBox q I then some false
  else if equal (mul a b) s && equal (mul a h) q && (positiveBox b I || negativeBox b I)
    then some false else none

private theorem sign_sound (s q : List ℚ) {W : ℕ→ℚ×ℚ} {x : ℝ} (hw : Approximates W x)
    (hs : aeval x (coefficientPolynomial s)=0) (w : SignWitness)
    (known : (testSign s q W w).isSome) :
    (testSign s q W w).getD false=true ↔ 0<aeval x (coefficientPolynomial q) := by
  obtain ⟨k,a,b,h⟩ := w
  have imp (L : List ℚ) := box_imp (q:=L) ⟨(hw.bounds k).1.le,(hw.bounds k).2.le⟩
  unfold testSign at *
  dsimp only at *
  split
  · rename_i hp
    simp [(imp q).1 hp]
  split
  · rename_i hn
    simp [not_lt.mpr ((imp q).2 hn).le]
  split
  · rename_i he
    simp only [Bool.and_eq_true,Bool.or_eq_true,equal_spec,mul_spec] at he
    obtain ⟨⟨he₁,he₂⟩,hz⟩ := he
    have hb : aeval x (coefficientPolynomial b) ≠ 0 :=
      hz.elim (fun e => ((imp b).1 e).ne') (fun e => ((imp b).2 e).ne)
    rw [← he₁,map_mul] at hs
    have hzero := (mul_eq_zero.mp hs).resolve_right hb
    simp [←he₂,map_mul,hzero]
  simp_all

private theorem sign_terminates (s q : List ℚ) {W : ℕ→ℚ×ℚ} {x : ℝ} (hw : Approximates W x)
    (hs : aeval x (coefficientPolynomial s)=0) (hder : aeval x (coefficientPolynomial s).derivative≠0) :
    ∃ i, (testSign s q W (witnessAt i)).isSome := by
  have hit (w : SignWitness) (h : (testSign s q W w).isSome) : ∃ i,(testSign s q W (witnessAt i)).isSome :=
    ⟨Encodable.encode w,by simpa only [witnessAt,Encodable.encodek,Option.getD_some] using h⟩
  rcases lt_trichotomy 0 (aeval x (coefficientPolynomial q)) with hpos | hz | hneg
  · obtain ⟨k,hk⟩ := (boxes_detect q hw).1 hpos
    exact hit (k,[],[],[]) (by simp [testSign,hk])
  · obtain ⟨B,hB⟩ := minpoly.dvd ℚ x hs
    obtain ⟨H,hH⟩ := minpoly.dvd ℚ x hz.symm
    have hBx : aeval x B≠0 := by
      intro he
      apply hder
      simp [hB,derivative_mul,map_add,map_mul,minpoly.aeval,he]
    obtain ⟨a,ha⟩ := exists_coefficients (minpoly ℚ x)
    obtain ⟨b,hb⟩ := exists_coefficients B
    obtain ⟨h,hh⟩ := exists_coefficients H
    have v : equal (mul a b) s=true ∧ equal (mul a h) q=true := by
      simp [equal_spec,mul_spec,ha,hb,hh,hB,hH]
    rw [←hb] at hBx
    obtain ⟨k,hk⟩ : ∃ k,positiveBox b (W k)=true ∨ negativeBox b (W k)=true := by
      rcases lt_or_gt_of_ne hBx with hn|hp
      · obtain ⟨k,hk⟩ := (boxes_detect b hw).2 hn; exact ⟨k,Or.inr hk⟩
      · obtain ⟨k,hk⟩ := (boxes_detect b hw).1 hp; exact ⟨k,Or.inl hk⟩
    apply hit (k,a,b,h)
    have ha' : (positiveBox b (W k) || negativeBox b (W k))=true := by simpa only [Bool.or_eq_true] using hk
    simp [testSign,v.1,v.2,ha']
    split <;> rfl
  · obtain ⟨k,hk⟩ := (boxes_detect q hw).2 hneg
    apply hit (k,[],[],[])
    simp [testSign,hk]
    split <;> rfl

/-- Only rational polynomial coefficients and rational intervals are runtime inputs. -/
private def fastWitness (s q : List ℚ) (k : ℕ) : SignWitness :=
  let a := (euclid s q).1
  (k,a,(divide s a).1,(divide q a).1)

private def trial (s q : List ℚ) (W : ℕ→ℚ×ℚ) (k : ℕ) : Option Bool :=
  match testSign s q W (fastWitness s q k) with
  | some result => some result
  | none => testSign s q W (witnessAt k)

private theorem trial_exists (s q : List ℚ) (W : ℕ→ℚ×ℚ)
    (h : ∃ i,(testSign s q W (witnessAt i)).isSome) : ∃ i,(trial s q W i).isSome := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  unfold trial; split
  · rfl
  · exact hi

private theorem trial_sound (s q : List ℚ) (W : ℕ→ℚ×ℚ) {x : ℝ} (hw : Approximates W x)
    (hs : aeval x (coefficientPolynomial s)=0) (i : ℕ) (hi : (trial s q W i).isSome) :
    (trial s q W i).getD false=true ↔ 0<aeval x (coefficientPolynomial q) := by
  unfold trial at *
  split
  · rename_i b hb
    have hknown : (testSign s q W (fastWitness s q i)).isSome := by simp [hb]
    simpa only [hb] using sign_sound s q hw hs (fastWitness s q i) hknown
  · rename_i hb
    rw [hb] at hi
    exact sign_sound s q hw hs _ hi

/-- The gcd proposes a common-factor certificate at each precision.
The same rational identity tests validate both calculated and enumerated proposals. -/
def positiveAt (f q : List ℚ) (W : ℕ→ℚ×ℚ) (hf : coefficientPolynomial f≠0)
    (valid : ∃ x, Approximates W x ∧ aeval x (coefficientPolynomial f)=0) : Bool :=
  let s := squarefreePart f hf
  let h : ∃ i,(testSign s q W (witnessAt i)).isSome := by
    obtain ⟨x,hw,hx⟩ := valid
    have he := (squarefree_eval f hf x).1.mpr hx
    exact sign_terminates s q hw he ((squarefree_eval f hf x).2 he)
  (trial s q W (Nat.find (trial_exists s q W h))).getD false

theorem positiveAt_spec (f q : List ℚ) (W : ℕ→ℚ×ℚ) (hf : coefficientPolynomial f≠0)
    {x : ℝ} (hw : Approximates W x) (hx : aeval x (coefficientPolynomial f)=0) :
    positiveAt f q W hf ⟨x,hw,hx⟩=true ↔ 0<aeval x (coefficientPolynomial q) := by
  let s := squarefreePart f hf
  have he := (squarefree_eval f hf x).1.mpr hx
  have ex := sign_terminates s q hw he ((squarefree_eval f hf x).2 he)
  exact trial_sound s q W hw he (Nat.find (trial_exists s q W ex)) (Nat.find_spec (trial_exists s q W ex))

end SinSum.RootInterval
