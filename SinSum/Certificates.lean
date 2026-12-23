module

public import Mathlib.Topology.Algebra.Polynomial

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-! Exact critical-point certificates for two fixed sine sums. The root count is
the ordinary degree bound; every numerical inequality is proved over rationals
or reals by the kernel. No numerical oracle is used. -/

namespace SinSum.Certificates

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

open Set Polynomial

/-- Odd sine harmonics satisfy a recurrence with coefficients in sin²(t). -/
private theorem odd_step (t a : ℝ) :
    Real.sin ((a + 2) * t) =
      2 * (1 - 2 * Real.sin t ^ 2) * Real.sin (a*t) - Real.sin ((a - 2) * t) := by
  rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub, Real.cos_two_mul']
  linear_combination Real.sin (a*t) * 2 * (Real.sin_sq_add_cos_sq t)

def qThreePos {A : Type*} [CommRing A] (y : A) := 11 + 112*y^2
def qThreeNeg {A : Type*} [CommRing A] (y : A) := 60*y + 64*y^3
def qFourPos {A : Type*} [CommRing A] (y : A) :=
  28 + 11536*y^2 + 239360*y^4 + 487424*y^6 + 65536*y^8
def qFourNeg {A : Type*} [CommRing A] (y : A) :=
  876*y + 71872*y^3 + 452608*y^5 + 278528*y^7

/-- Odd polynomial values in the coordinate u = sin(t). -/
def valueThree (u : ℝ) := u * (qThreePos (u^2) - qThreeNeg (u^2))
def valueFour (u : ℝ) := u * (qFourPos (u^2) - qFourNeg (u^2))

private theorem harm (t : ℝ) (n : ℕ) :
    Real.sin (((n:ℝ)+4)*t) =
      2*(1-2*Real.sin t^2)*Real.sin (((n:ℝ)+2)*t) - Real.sin ((n:ℝ)*t) := by
  convert odd_step t ((n:ℝ)+2) using 2 <;> ring_nf

theorem sineThree_eq (t : ℝ) :
    Real.sin t + Real.sin (3*t) + Real.sin (7*t) = valueThree (Real.sin t) := by
  have h5 := harm t 1
  have h7 := harm t 3
  norm_num at h5 h7
  rw [h7, h5, Real.sin_three_mul]
  unfold valueThree qThreePos qThreeNeg
  ring

theorem sineFour_eq (t : ℝ) :
    Real.sin t + Real.sin (3*t) + Real.sin (7*t) + Real.sin (17*t) =
      valueFour (Real.sin t) := by
  have h5 := harm t 1
  have h7 := harm t 3
  have h9 := harm t 5
  have h11 := harm t 7
  have h13 := harm t 9
  have h15 := harm t 11
  have h17 := harm t 13
  norm_num at h5 h7 h9 h11 h13 h15 h17
  rw [h17, h15, h13, h11, h9, h7, h5, Real.sin_three_mul]
  unfold valueFour qFourPos qFourNeg
  ring

/-- A complete list of n distinct roots of a nonzero polynomial of degree at
most n contains every real root. -/
private theorem exhaust {n : ℕ} (p : ℝ[X]) (f : Fin n → ℝ)
    (hinj : Function.Injective f) (hp : p ≠ 0) (hd : p.natDegree ≤ n)
    (hr : ∀ i, p.eval (f i) = 0) {x : ℝ} (hx : p.eval x = 0) :
    ∃ i, f i = x := by
  classical
  let S := Finset.univ.image f
  by_contra! h
  have hn : x ∉ S := by simpa [S] using h
  have hc : S.card = n := by simp [S, Finset.card_image_of_injective _ hinj]
  have hsub : (insert x S).val ⊆ p.roots := by
    intro z hz
    have hz' : z ∈ insert x S := hz
    rcases Finset.mem_insert.mp hz' with rfl | hzs
    · exact (Polynomial.mem_roots hp).2 hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzs
      exact (Polynomial.mem_roots hp).2 (hr i)
  have hh := (Polynomial.card_le_degree_of_subset_roots hsub).trans hd
  rw [Finset.card_insert_of_notMem hn, hc] at hh
  omega

def lo (k : ℕ) : ℝ := k / 1000000000
def hi (k : ℕ) : ℝ := (k+1) / 1000000000

/-- Data for the polynomial u (A(u²) - B(u²)) on [-1,1]. The monotone
split A-B allows signed coefficients and rational interval enclosures. -/
structure Certificate (n : ℕ) where
  A : ℝ → ℝ
  B : ℝ → ℝ
  Amono : MonotoneOn A (Ici 0)
  Bmono : MonotoneOn B (Ici 0)
  R : ℝ[X]
  degree : R.natDegree ≤ n
  deriv : ∀ u, HasDerivAt (fun t => t*(A (t^2)-B (t^2))) (R.eval (u^2)) u
  idx : Fin n → ℕ
  win : Fin n
  th : ℝ
  th_pos : 0 < th
  ends : |A 1 - B 1| < th
  ordered : StrictMono idx
  inside : ∀ i, 0 < lo (idx i) ∧ hi (idx i) < 1
  crosses : ∀ i, R.eval (lo (idx i)) * R.eval (hi (idx i)) < 0
  strong : 0 < A (lo (idx win)) - B (hi (idx win)) ∧
    th^2 < lo (idx win) * (A (lo (idx win)) - B (hi (idx win)))^2
  weak : ∀ i, i ≠ win →
    hi (idx i) * max ((A (lo (idx i)) - B (hi (idx i)))^2)
      ((A (hi (idx i)) - B (lo (idx i)))^2) < th^2

private theorem Certificate.exact {n : ℕ} (c : Certificate n) :
    ∃ y ∈ Ioo (lo (c.idx c.win)) (hi (c.idx c.win)),
      c.R.eval y = 0 ∧
      (∀ z ∈ Ioo (lo (c.idx c.win)) (hi (c.idx c.win)), c.R.eval z = 0 → z = y) ∧
      IsGreatest (Set.range (fun t : ℝ =>
        Real.sin t * (c.A ((Real.sin t)^2) - c.B ((Real.sin t)^2))))
        (Real.sqrt y * (c.A y - c.B y)) := by
  classical
  have gap (k : ℕ) : lo k < hi k := by simp only [lo, hi]; linarith
  have roots (i : Fin n) : ∃ z ∈ Ioo (lo (c.idx i)) (hi (c.idx i)), c.R.eval z = 0 := by
    have h := c.crosses i
    have hz : (0:ℝ) ∈ c.R.eval '' Icc (lo (c.idx i)) (hi (c.idx i)) := by
      rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact intermediate_value_Icc' (gap _).le c.R.continuous.continuousOn ⟨h₂.le,h₁.le⟩
      · exact intermediate_value_Icc (gap _).le c.R.continuous.continuousOn ⟨h₁.le,h₂.le⟩
    obtain ⟨z, ⟨hl,hu⟩, he⟩ := hz
    refine ⟨z, ⟨lt_of_le_of_ne hl ?_, lt_of_le_of_ne hu ?_⟩, he⟩
    · intro hh; subst z; simp [he] at h
    · intro hh; subst z; simp [he] at h
  choose f hf he using roots
  have sep {i j : Fin n} (h : i < j) : hi (c.idx i) ≤ lo (c.idx j) := by
    have h' : c.idx i + 1 ≤ c.idx j := c.ordered h
    unfold hi lo
    exact div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num)
  have inc : StrictMono f := fun i j hij => (hf i).2.trans_le ((sep hij).trans (hf j).1.le)
  have hp : c.R ≠ 0 := by
    intro h
    have h' := c.crosses c.win
    simp [h] at h'
  have allroots {z : ℝ} (hz : c.R.eval z = 0) : ∃ i, f i = z :=
    exhaust c.R f inc.injective hp c.degree he hz
  let w := f c.win
  let P := fun t : ℝ => t*(c.A (t^2)-c.B (t^2))
  have positive (i : Fin n) : 0 < f i := (c.inside i).1.trans (hf i).1
  have unit (i : Fin n) : f i < 1 := (hf i).2.trans (c.inside i).2
  have bracket (i : Fin n) :
      c.A (lo (c.idx i)) - c.B (hi (c.idx i)) ≤ c.A (f i) - c.B (f i) ∧
      c.A (f i) - c.B (f i) ≤ c.A (hi (c.idx i)) - c.B (lo (c.idx i)) := by
    have hl : lo (c.idx i) ∈ Ici (0:ℝ) := (c.inside i).1.le
    have hm : f i ∈ Ici (0:ℝ) := (positive i).le
    have hu : hi (c.idx i) ∈ Ici (0:ℝ) := (positive i).le.trans (hf i).2.le
    exact ⟨sub_le_sub (c.Amono hl hm (hf i).1.le) (c.Bmono hm hu (hf i).2.le),
      sub_le_sub (c.Amono hm hu (hf i).2.le) (c.Bmono hl hm (hf i).1.le)⟩
  have hq := (bracket c.win).1
  have qpos : 0 < c.A w - c.B w := c.strong.1.trans_le hq
  have hs : (Real.sqrt w)^2 = w := Real.sq_sqrt (positive _).le
  have hlow : c.th < Real.sqrt w * (c.A w-c.B w) := by
    have hsq := calc c.th^2 < _ := c.strong.2
          _ ≤ w*(c.A w-c.B w)^2 := mul_le_mul (hf c.win).1.le
            (pow_le_pow_left₀ c.strong.1.le hq 2) (by positivity) (positive _).le
    have hnon := mul_nonneg (Real.sqrt_nonneg w) qpos.le
    nlinarith only [hsq, hnon, c.th_pos, mul_self_nonneg (Real.sqrt w*(c.A w-c.B w)-c.th),
      show (Real.sqrt w*(c.A w-c.B w))^2 = w*(c.A w-c.B w)^2 by rw [mul_pow, hs]]
  have unique (z : ℝ) (hz : z ∈ Ioo (lo (c.idx c.win)) (hi (c.idx c.win)))
      (hr : c.R.eval z = 0) : z = w := by
    obtain ⟨j,rfl⟩ := allroots hr
    rcases lt_trichotomy j c.win with h | rfl | h
    · exact ((hf j).2.not_ge ((sep h).trans hz.1.le)).elim
    · rfl
    · exact (hz.2.not_ge ((sep h).trans (hf j).1.le)).elim
  refine ⟨w, hf _, he _, unique, ?_⟩
  have sr : Real.sqrt w ∈ Icc (-1:ℝ) 1 := ⟨by linarith [Real.sqrt_nonneg w],
    by nlinarith [unit c.win, Real.sqrt_nonneg w]⟩
  refine ⟨⟨Real.arcsin (Real.sqrt w), by simp only [Real.sin_arcsin' sr, hs]⟩, ?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (-1:ℝ) 1).Nonempty from ⟨0, by constructor <;> norm_num⟩)
      (f := P) (continuous_iff_continuousAt.mpr (fun x => (c.deriv x).continuousAt)).continuousOn
  have peakAt : P (Real.sqrt w) = Real.sqrt w*(c.A w-c.B w) := by simp [P,hs]
  have above : c.th < P u := lt_of_lt_of_le (by rwa [peakAt]) ((isMaxOn_iff.mp hm) _ sr)
  have aends := abs_lt.mp c.ends
  have inner : u ∈ Ioo (-1:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩
    · rintro rfl; norm_num [P] at above; linarith
    · rintro rfl; norm_num [P] at above; linarith
  have hder := (hm.isLocalMax (Icc_mem_nhds inner.1 inner.2)).deriv_eq_zero
  obtain ⟨i, hiu⟩ := allroots ((c.deriv u).deriv.symm.trans hder)
  have iw : i = c.win := by
    by_contra hne
    have hb := bracket i
    have bound : (c.A (f i)-c.B (f i))^2 ≤
        max ((c.A (lo (c.idx i))-c.B (hi (c.idx i)))^2)
          ((c.A (hi (c.idx i))-c.B (lo (c.idx i)))^2) := by
      rcases le_total 0 (c.A (f i)-c.B (f i)) with hq | hq
      · exact (pow_le_pow_left₀ hq hb.2 2).trans (le_max_right _ _)
      · apply le_trans _ (le_max_left _ _)
        nlinarith only [mul_nonneg (sub_nonneg.mpr hb.1)
          (show 0 ≤ -(c.A (lo (c.idx i))-c.B (hi (c.idx i)))-(c.A (f i)-c.B (f i)) by linarith)]
    have hw := (mul_le_mul (hf i).2.le bound (sq_nonneg _) ((positive i).le.trans (hf i).2.le)).trans_lt (c.weak i hne)
    have p2 : (P u)^2 = f i*(c.A (f i)-c.B (f i))^2 := by simp [P,hiu,mul_pow]
    nlinarith only [p2,hw, mul_pos (sub_pos.mpr above) (add_pos (c.th_pos.trans above) c.th_pos)]
  subst i
  have peq : (P u)^2 = (Real.sqrt w*(c.A w-c.B w))^2 := by
    simp only [P,mul_pow,hs]; rw [← hiu]
  have hle : P u ≤ Real.sqrt w*(c.A w-c.B w) := by
    by_contra! hgt
    nlinarith only [peq,mul_pos (sub_pos.mpr hgt) (add_pos (c.th_pos.trans above) (c.th_pos.trans hlow))]
  exact ((isMaxOn_iff.mp hm) _ ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩).trans hle
def criticalThree {A : Type*} [CommRing A] (y : A) :=
  11 - 180*y + 560*y^2 - 448*y^3
def indexThree : Fin 3 → ℕ := ![79542620, 401358756, 769098622]

def certificateThree : Certificate 3 where
  A := qThreePos
  B := qThreeNeg
  Amono := by intro x hx y hy h; unfold qThreePos; gcongr <;> exact hx
  Bmono := by intro x hx y hy h; unfold qThreeNeg; gcongr <;> exact hx
  R := criticalThree X
  degree := by unfold criticalThree; compute_degree
  deriv := by
    intro u
    convert (X * (qThreePos (X^2) - qThreeNeg (X^2)) : ℝ[X]).hasDerivAt u using 1
    · funext t; simp [qThreePos,qThreeNeg]
    · simp [qThreePos,qThreeNeg,criticalThree, Polynomial.derivative_pow]; ring
  idx := indexThree
  win := 0
  th := 19/10
  th_pos := by norm_num
  ends := by norm_num [qThreePos,qThreeNeg]
  ordered := by
    have h : ∀ i j : Fin 3, i < j → indexThree i < indexThree j := by decide
    exact fun i j hij => h i j hij
  inside := by intro i; fin_cases i <;> norm_num [indexThree,lo,hi]
  crosses := by intro i; fin_cases i <;> norm_num [indexThree,lo,hi,criticalThree]
  strong := by norm_num [indexThree,lo,hi,qThreePos,qThreeNeg]
  weak := by
    intro i h
    fin_cases i <;> first | exact (h rfl).elim | norm_num [indexThree,lo,hi,qThreePos,qThreeNeg,max_def]

/-- Exact maximum on the real line for the specified candidate frequencies;
the maximizing algebraic parameter is uniquely isolated. -/
theorem threeFrequencyCandidate_exact :
    ∃ y ∈ Ioo ((79542620:ℝ)/1000000000) (79542621/1000000000),
      criticalThree y = 0 ∧
      (∀ z ∈ Ioo ((79542620:ℝ)/1000000000) (79542621/1000000000),
        criticalThree z = 0 → z = y) ∧
      IsGreatest (Set.range (fun t : ℝ => Real.sin t + Real.sin (3*t) + Real.sin (7*t)))
        (valueThree (Real.sqrt y)) := by
  obtain ⟨y,hy,he,huniq,hbest⟩ := certificateThree.exact
  have hI : Ioo (lo (indexThree 0)) (hi (indexThree 0)) =
      Ioo ((79542620:ℝ)/1000000000) (79542621/1000000000) := by
    norm_num [lo,hi,indexThree]
  change y ∈ Ioo (lo (indexThree 0)) (hi (indexThree 0)) at hy
  rw [hI] at hy
  have hy0 : 0 ≤ y := by linarith [hy.1]
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · simpa [certificateThree,criticalThree] using he
  · intro z hz hzRoot
    apply huniq z
    · change z ∈ Ioo (lo (indexThree 0)) (hi (indexThree 0)); rwa [hI]
    · simpa [certificateThree,criticalThree] using hzRoot
  · simp_rw [sineThree_eq]
    simpa [valueThree,certificateThree,Real.sq_sqrt hy0] using hbest

def criticalFour {A : Type*} [CommRing A] (y : A) :=
  28 - 2628*y + 57680*y^2 - 503104*y^3 + 2154240*y^4 - 4978688*y^5 + 6336512*y^6 - 4177920*y^7 + 1114112*y^8
def indexFour : Fin 8 → ℕ := ![14971392, 73882373, 183805633, 367784101, 562753617, 714788762, 856782401, 975231717]

@[simp] private theorem fourthWinnerIndex : indexFour 6 = 856782401 := rfl

def certificateFour : Certificate 8 where
  A := qFourPos
  B := qFourNeg
  Amono := by intro x hx y hy h; unfold qFourPos; gcongr <;> exact hx
  Bmono := by intro x hx y hy h; unfold qFourNeg; gcongr <;> exact hx
  R := criticalFour X
  degree := by unfold criticalFour; compute_degree
  deriv := by
    intro u
    convert (X * (qFourPos (X^2) - qFourNeg (X^2)) : ℝ[X]).hasDerivAt u using 1
    · funext t; simp [qFourPos,qFourNeg]
    · simp [qFourPos,qFourNeg,criticalFour, Polynomial.derivative_pow]; ring
  idx := indexFour
  win := 6
  th := 239/100
  th_pos := by norm_num
  ends := by norm_num [qFourPos,qFourNeg]
  ordered := by
    have h : ∀ i j : Fin 8, i < j → indexFour i < indexFour j := by decide
    exact fun i j hij => h i j hij
  inside := by intro i; fin_cases i <;> norm_num [indexFour,lo,hi]
  crosses := by intro i; fin_cases i <;> norm_num [indexFour,lo,hi,criticalFour]
  strong := by rw [fourthWinnerIndex]; norm_num [lo,hi,qFourPos,qFourNeg]
  weak := by
    intro i h
    fin_cases i <;> first | exact (h rfl).elim | norm_num [indexFour,lo,hi,qFourPos,qFourNeg,max_def]

/-- Exact maximum on the real line for the specified candidate frequencies;
the maximizing algebraic parameter is uniquely isolated. -/
theorem fourFrequencyCandidate_exact :
    ∃ y ∈ Ioo ((856782401:ℝ)/1000000000) (856782402/1000000000),
      criticalFour y = 0 ∧
      (∀ z ∈ Ioo ((856782401:ℝ)/1000000000) (856782402/1000000000),
        criticalFour z = 0 → z = y) ∧
      IsGreatest (Set.range (fun t : ℝ => Real.sin t + Real.sin (3*t) + Real.sin (7*t) + Real.sin (17*t)))
        (valueFour (Real.sqrt y)) := by
  obtain ⟨y,hy,he,huniq,hbest⟩ := certificateFour.exact
  have hI : Ioo (lo (indexFour 6)) (hi (indexFour 6)) =
      Ioo ((856782401:ℝ)/1000000000) (856782402/1000000000) := by
    rw [fourthWinnerIndex]; norm_num [lo,hi]
  change y ∈ Ioo (lo (indexFour 6)) (hi (indexFour 6)) at hy
  rw [hI] at hy
  have hy0 : 0 ≤ y := by linarith [hy.1]
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · simpa [certificateFour,criticalFour] using he
  · intro z hz hzRoot
    apply huniq z
    · change z ∈ Ioo (lo (indexFour 6)) (hi (indexFour 6)); rwa [hI]
    · simpa [certificateFour,criticalFour] using hzRoot
  · simp_rw [sineFour_eq]
    simpa [valueFour,certificateFour,Real.sq_sqrt hy0] using hbest

private theorem Certificate.strictUpper {n : ℕ} (c : Certificate n) (K : ℝ)
    (hK : 0 < K)
    (hbound : hi (c.idx c.win) * (c.A (hi (c.idx c.win)) - c.B (lo (c.idx c.win)))^2 < K^2)
    (t : ℝ) :
    Real.sin t * (c.A ((Real.sin t)^2) - c.B ((Real.sin t)^2)) < K := by
  obtain ⟨y,hy,_,_,hmax⟩ := c.exact
  let U := c.A (hi (c.idx c.win)) - c.B (lo (c.idx c.win))
  have hlo : 0 ≤ lo (c.idx c.win) := (c.inside c.win).1.le
  have hy0 : 0 ≤ y := hlo.trans hy.1.le
  have hhi : 0 ≤ hi (c.idx c.win) := hy0.trans hy.2.le
  have hq : c.A y - c.B y ≤ U :=
    sub_le_sub (c.Amono hy0 hhi hy.2.le) (c.Bmono hlo hy0 hy.1.le)
  have sq : (Real.sqrt y * U)^2 < K^2 := by
    rw [mul_pow, Real.sq_sqrt hy0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy.2.le (sq_nonneg U)) hbound
  have hb : Real.sqrt y * U < K := by
    by_contra! h
    nlinarith only [sq,K,hK,mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hK.le.trans h) hK.le)]
  exact lt_of_le_of_lt (hmax.2 ⟨t,rfl⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg y)) hb)

theorem threeFrequencyCandidate_lt_two (t : ℝ) :
    Real.sin t + Real.sin (3*t) + Real.sin (7*t) < 2 := by
  rw [sineThree_eq]
  exact certificateThree.strictUpper 2 (by norm_num)
    (by norm_num [certificateThree,indexThree,lo,hi,qThreePos,qThreeNeg]) t

theorem fourFrequencyCandidate_lt_twelve_fifths (t : ℝ) :
    Real.sin t + Real.sin (3*t) + Real.sin (7*t) + Real.sin (17*t) < 12/5 := by
  rw [sineFour_eq]
  exact certificateFour.strictUpper (12/5) (by norm_num)
    (by norm_num [certificateFour,lo,hi,qFourPos,qFourNeg]) t


end

end SinSum.Certificates
