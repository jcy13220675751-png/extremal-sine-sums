import SinSum.ProjectiveChart
import SinSum.MatrixModel
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
open scoped BigOperators
open MvPolynomial Set
namespace SinSum.Chart
variable {d : ℕ} {K : Type*} [Field K]

abbrev Poly (d : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin d) K
abbrev DegreeBound (P : Poly d K) (b : Fin d → ℕ) : Prop := ∀ i, P.degreeOf i ≤ b i

/-- Evaluation in an arbitrary multidegree bounding all degrees of the given polynomial. -/
def pad (φ : K →+* ℝ) (P : Poly d K) (b : Fin d → ℕ) (x y : Fin d → ℝ) :=
  (∏ i, y i ^ (b i-P.degreeOf i)) * homValue φ P x y

theorem pad_chart (φ : K →+* ℝ) (P : Poly d K) (b : Fin d → ℕ)
    (hb : DegreeBound P b) (x y : Fin d → ℝ) (hy : ∀ i, y i≠0) :
    pad φ P b x y = (∏ i, y i^b i)*P.eval₂ φ (fun i => x i/y i) := by
  rw [pad, homValue_chart _ _ _ _ hy, ←mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; apply Finset.prod_congr rfl; intro i _
  rw [←pow_add,Nat.sub_add_cancel (hb i)]

theorem pad_cont (φ : K →+* ℝ) (P : Poly d K) (b : Fin d → ℕ) (x : Fin d → ℝ) :
    Continuous (pad φ P b x) := by
  apply Continuous.mul
  · exact continuous_finset_prod _ fun i _ => (continuous_apply i).pow _
  · exact homValue_cont φ P (fun _ => x) id (fun _ => continuous_const) (fun i => continuous_apply i)

private theorem extend_poles (F G : (Fin d → ℝ) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (h : ∀ y, (∀ i, y i≠0) → F y=G y) (y : Fin d → ℝ) : F y=G y := by
  let Y (t : ℝ) (i : Fin d) := if y i=0 then t else y i
  have cY : Continuous Y := continuous_pi fun i => by by_cases hi : y i=0 <;> simp [Y,hi,continuous_const,continuous_id']
  have e : ({0}ᶜ : Set ℝ) ⊆ {t | F (Y t)=G (Y t)} := by
    intro t ht; exact h _ fun i => by by_cases hi : y i=0 <;> simp [Y,hi,show t≠0 from ht]
  have hz : (0:ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by rw [closure_compl_singleton]; trivial
  have eqzero := closure_minimal e (isClosed_eq (hF.comp cY) (hG.comp cY)) hz
  have hy0 : Y 0 = y := by funext i; by_cases hi : y i=0 <;> simp [Y,hi]
  simpa only [Set.mem_setOf_eq,hy0] using eqzero

private theorem bound_mul {P Q : Poly d K} {b c : Fin d → ℕ} (hp : DegreeBound P b)
    (hq : DegreeBound Q c) : DegreeBound (P*Q) (b+c) :=
  fun i => (degreeOf_mul_le i P Q).trans (Nat.add_le_add (hp i) (hq i))

private theorem bound_add {P Q : Poly d K} {b : Fin d → ℕ} (hp : DegreeBound P b)
    (hq : DegreeBound Q b) : DegreeBound (P+Q) b :=
  fun i => (degreeOf_add_le i P Q).trans (max_le (hp i) (hq i))

theorem pad_mul (φ : K →+* ℝ) (P Q : Poly d K) {b c : Fin d → ℕ}
    (hb : DegreeBound P b) (hc : DegreeBound Q c) (x y : Fin d → ℝ) :
    pad φ (P*Q) (b+c) x y = pad φ P b x y * pad φ Q c x y := by
  apply extend_poles _ _ (pad_cont ..) ((pad_cont ..).mul (pad_cont ..)) _ y
  intro y hy
  rw [pad_chart _ _ _ (bound_mul hb hc) _ _ hy,pad_chart _ _ _ hb _ _ hy,pad_chart _ _ _ hc _ _ hy,
    MvPolynomial.eval₂_mul]
  simp only [Pi.add_apply,pow_add,Finset.prod_mul_distrib]; ring

theorem pad_add (φ : K →+* ℝ) (P Q : Poly d K) {b : Fin d → ℕ}
    (hb : DegreeBound P b) (hc : DegreeBound Q b) (x y : Fin d → ℝ) :
    pad φ (P+Q) b x y = pad φ P b x y + pad φ Q b x y := by
  apply extend_poles _ _ (pad_cont ..) ((pad_cont ..).add (pad_cont ..)) _ y
  intro y hy
  rw [pad_chart _ _ _ (bound_add hb hc) _ _ hy,pad_chart _ _ _ hb _ _ hy,pad_chart _ _ _ hc _ _ hy,
    MvPolynomial.eval₂_add,mul_add]

private def budget (b : Fin d → ℕ) (i : Fin d) := 2*b i
private def delta (j i : Fin d) := if i=j then 1 else 0
private def den (b : Fin d → ℕ) : Poly d K := ∏ i, (1+MvPolynomial.X i^2)^b i

private theorem bound_sq (j : Fin d) : DegreeBound ((MvPolynomial.X j : Poly d K)^2) (budget (delta j)) := by
  intro i; simpa [budget,delta,degreeOf_X] using degreeOf_pow_le i (MvPolynomial.X j : Poly d K) 2

private theorem bound_const (c : K) (b : Fin d → ℕ) : DegreeBound (MvPolynomial.C c) b := by simp [DegreeBound]

private theorem bound_den (b : Fin d → ℕ) : DegreeBound (den b : Poly d K) (budget b) := by
  classical
  intro i
  have hbase j : DegreeBound (1+(MvPolynomial.X j : Poly d K)^2) (budget (delta j)) :=
    bound_add (bound_const 1 _) (bound_sq j)
  have h (j : Fin d) := (degreeOf_pow_le i (1+(MvPolynomial.X j : Poly d K)^2) (b j)).trans
    (Nat.mul_le_mul_left _ (hbase j i))
  apply (degreeOf_prod_le i Finset.univ _).trans
  apply (Finset.sum_le_sum (fun j _ => h j)).trans_eq
  simp [budget,delta,Finset.sum_ite_eq,mul_comm]

private theorem pad_den (φ : K →+* ℝ) (b : Fin d → ℕ) (x y : Fin d → ℝ) :
    pad φ (den b) (budget b) x y = ∏ i, (y i^2+x i^2)^(b i) := by
  apply extend_poles _ _ (pad_cont ..) (continuous_finset_prod _ fun i _ =>
    (((continuous_apply i).pow 2).add continuous_const).pow _) _ y
  intro y hy
  rw [pad_chart _ _ _ (bound_den b) _ _ hy]
  simp only [den,eval₂_prod,eval₂_pow,eval₂_add,eval₂_one,eval₂_X,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [budget,pow_mul,← mul_pow]
  congr 1; field_simp [hy i]

abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)
def cr (t : Tor d) (i : Fin d) := ((AddCircle.toCircle (t i) : Circle) : ℂ).re
def sn (t : Tor d) (i : Fin d) := ((AddCircle.toCircle (t i) : Circle) : ℂ).im

private theorem coord_norm (t : Tor d) (i : Fin d) : cr t i ^ 2 + sn t i ^ 2 = 1 := by
  simpa [cr,sn,Complex.normSq_apply,pow_two] using Circle.normSq_coe (AddCircle.toCircle (t i))

/-- A bounded real Cayley numerator evaluates correctly at every phase, including poles. -/
def Representable (φ : K →+* ℝ) (f : Tor d → ℝ) := ∃ (b : Fin d → ℕ) (P : Poly d K),
  DegreeBound P (budget b) ∧ ∀ z, f z = pad φ P (budget b) (sn z) (cr z)

private theorem rep_const (φ : K →+* ℝ) (c : K) : Representable (d:=d) φ (fun _ => φ c) := by
  refine ⟨0,MvPolynomial.C c,bound_const _ _,fun z => ?_⟩
  symm; apply extend_poles _ _ (pad_cont ..) continuous_const _ (cr z)
  intro y hy; rw [pad_chart _ _ _ (bound_const _ _) _ _ hy]; simp [budget]

private theorem budget_add (b c : Fin d → ℕ) : budget (b+c) = budget b + budget c := by
  funext i; simp [budget,Nat.mul_add]

private theorem rep_mul {φ : K →+* ℝ} {f g : Tor d → ℝ} (hf : Representable φ f) (hg : Representable φ g) :
    Representable φ (fun t => f t*g t) := by
  obtain ⟨b,P,hP,hf⟩ := hf; obtain ⟨c,Q,hQ,hg⟩ := hg
  refine ⟨b+c,P*Q,budget_add b c ▸ bound_mul hP hQ,fun z => ?_⟩
  change f z*g z = _
  rw [budget_add,pad_mul _ _ _ hP hQ,hf,hg]

private theorem rep_add {φ : K →+* ℝ} {f g : Tor d → ℝ} (hf : Representable φ f) (hg : Representable φ g) :
    Representable φ (fun t => f t+g t) := by
  obtain ⟨b,P,hP,hf⟩ := hf; obtain ⟨c,Q,hQ,hg⟩ := hg
  have hd : ∀ b : Fin d → ℕ, ∀ t : Tor d, pad φ (den b) (budget b) (sn t) (cr t) = 1 := by
    intro b t; simp [pad_den,coord_norm]
  have h1 := bound_mul hP (bound_den (K:=K) c)
  have h2 := bound_mul (bound_den (K:=K) b) hQ
  refine ⟨b+c,P*den c+den b*Q,budget_add b c ▸ bound_add h1 h2, fun t => ?_⟩
  change f t+g t = _
  rw [budget_add,pad_add _ _ _ h1 h2,pad_mul _ _ _ hP (bound_den _),
    pad_mul _ _ _ (bound_den _) hQ,hd,hd,hf,hg,one_mul,mul_one]

private theorem rep_neg {φ : K →+* ℝ} {f : Tor d → ℝ} (hf : Representable φ f) :
    Representable φ (fun t => -f t) := by simpa using rep_mul (rep_const φ (-1)) hf

private theorem prod_delta (j : Fin d) (y : Fin d → ℝ) : (∏ i, y i ^ budget (delta j) i) = y j ^ 2 := by
  classical
  have h i : y i ^ budget (delta j) i = if i=j then y i^2 else 1 := by
    by_cases e : i=j <;> simp [budget,delta,e]
  simp [h]

private theorem rep_real_generator (φ : K →+* ℝ) (j : Fin d) :
    Representable φ (fun t => cr t j^2-sn t j^2) := by
  let P : Poly d K := 1 - MvPolynomial.X j ^ 2
  have hb : DegreeBound P (budget (delta j)) := fun i => (degreeOf_sub_le i _ _).trans
    (max_le (bound_const (K:=K) 1 _ i) (bound_sq j i))
  refine ⟨delta j,P,hb,fun t => ?_⟩
  symm; apply extend_poles _ _ (pad_cont ..) (((continuous_apply j).pow 2).sub continuous_const) _ (cr t)
  intro y hy; rw [pad_chart _ _ _ hb _ _ hy,prod_delta]
  simp [P]; field_simp [hy j]

private theorem rep_imag_generator (φ : K →+* ℝ) (j : Fin d) :
    Representable φ (fun t => 2*sn t j*cr t j) := by
  let P : Poly d K := MvPolynomial.C 2 * MvPolynomial.X j
  have hb : DegreeBound P (budget (delta j)) := by
    intro i; apply (degreeOf_mul_le i _ _).trans
    by_cases e : i=j <;> simp [degreeOf_C,degreeOf_X,budget,delta,e]
  refine ⟨delta j,P,hb,fun t => ?_⟩
  symm; apply extend_poles _ _ (pad_cont ..) (continuous_const.mul (continuous_apply j)) _ (cr t)
  intro y hy; rw [pad_chart _ _ _ hb _ _ hy,prod_delta]
  have htwo : φ (2:K) = 2 := by rw [←one_add_one_eq_two,map_add,map_one]; norm_num
  simp [P,htwo]; field_simp [hy j]

private def ReIm (φ : K →+* ℝ) (f : Tor d → Circle) := 
  Representable φ (fun t => (f t:ℂ).re) ∧ Representable φ (fun t => (f t:ℂ).im)

private theorem rep_circle_mul {φ : K →+* ℝ} {f g : Tor d → Circle} (hf : ReIm φ f) (hg : ReIm φ g) :
    ReIm φ (fun t => f t*g t) := by
  constructor
  · simpa only [Circle.coe_mul,Complex.mul_re,sub_eq_add_neg] using
      rep_add (rep_mul hf.1 hg.1) (rep_neg (rep_mul hf.2 hg.2))
  · simpa only [Circle.coe_mul,Complex.mul_im] using rep_add (rep_mul hf.1 hg.2) (rep_mul hf.2 hg.1)

private theorem rep_circle_one (φ : K →+* ℝ) : ReIm (d:=d) φ (fun _ => 1) := by
  constructor
  · simpa using rep_const (d:=d) φ 1
  · simpa using rep_const (d:=d) φ 0

private theorem rep_circle_pow {φ : K →+* ℝ} {f : Tor d → Circle} (hf : ReIm φ f) (k : ℕ) :
    ReIm φ (fun t => (f t)^k) := by
  induction k with
  | zero => simpa using rep_circle_one (d:=d) φ
  | succ k ih => simpa only [pow_succ] using rep_circle_mul ih hf

private theorem rep_circle_zpow {φ : K →+* ℝ} {f : Tor d → Circle} (hf : ReIm φ f) (k : ℤ) :
    ReIm φ (fun t => (f t)^k) := by
  cases k with
  | ofNat k => simpa using rep_circle_pow hf k
  | negSucc k =>
    have hn := rep_circle_pow hf (k+1)
    constructor
    · simpa only [zpow_negSucc,Circle.coe_inv_eq_conj,Complex.conj_re] using hn.1
    · simpa only [zpow_negSucc,Circle.coe_inv_eq_conj,Complex.conj_im] using rep_neg hn.2

private theorem rep_row (φ : K →+* ℝ) (b : Fin d → ℤ) (s : Finset (Fin d)) :
    ReIm φ (fun t => AddCircle.toCircle (∑ j ∈ s, b j • ((2:ℤ) • t j))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_circle_one (d:=d) φ
  | @insert j s hjs ih =>
    have gen : ReIm φ (fun t : Tor d => AddCircle.toCircle ((2:ℤ) • t j)) := by
      have h (x : UnitAddCircle) : AddCircle.toCircle ((2:ℤ) • x) = AddCircle.toCircle x * AddCircle.toCircle x := by
        rw [show (2:ℤ) • x = x+x by norm_num [two_zsmul],AddCircle.toCircle_add]
      constructor
      · simpa only [h,Circle.coe_mul,Complex.mul_re,cr,sn,pow_two] using rep_real_generator φ j
      · have two (a b : ℝ) : a*b + b*a = 2*b*a := by ring
        simpa only [h,Circle.coe_mul,Complex.mul_im,two,cr,sn] using rep_imag_generator φ j
    have hchar (k : ℤ) (x : UnitAddCircle) : AddCircle.toCircle (k • x) = AddCircle.toCircle x^k :=
      AddCircle.toCircle_addChar.map_zsmul_eq_zpow k x
    simpa only [Finset.sum_insert hjs,AddCircle.toCircle_add,hchar] using
      rep_circle_mul (rep_circle_zpow gen (b j)) ih

/-- A sine wave with arbitrary integer row frequencies, pulled back to the double torus,
admits a real-algebraic chart numerator when the requested level does. -/
theorem represented_level {n d : ℕ} (φ : K →+* ℝ) (B : IMat n d) (c : K) :
    Representable φ (fun t : Tor d => torusWave B ((2:ℤ) • t) - φ c) := by
  classical
  let w (i : Fin n) (t : Tor d) := ((AddCircle.toCircle
    (∑ j, B i j • ((2:ℤ) • t j)) : Circle) : ℂ).im
  have hsum (s : Finset (Fin n)) : Representable φ (fun t => ∑ i ∈ s, w i t) := by
    induction s using Finset.induction_on with
    | empty => simpa using rep_const (d:=d) φ 0
    | @insert i s his ih =>
      simpa only [Finset.sum_insert his] using rep_add (rep_row φ (B i) Finset.univ).2 ih
  simpa only [sub_eq_add_neg] using rep_add (hsum Finset.univ) (rep_neg (rep_const φ c))


/-- The real squarefree numerator has globally correct incidence in the direction
needed for a sign test, and exact two-way incidence throughout its affine chart. -/
theorem radical_sine_level_factor {n d : ℕ} (φ : K →+* ℝ) (B : IMat n d) {c : K} (hc : c ≠ 0) :
    ∃ D : Poly d K, Squarefree D ∧
      (∃ (b : Fin d → ℕ) (P : Poly d K), D ∣ P ∧
        ∀ t, torusWave B ((2:ℤ) • t) - φ c = pad φ P b (sn t) (cr t)) ∧
      (∀ t, circleLift φ D t=0 → torusWave B ((2:ℤ) • t)=φ c) ∧
      (∀ t : Tor d, (∀ i,cr t i≠0) →
        (D.eval₂ φ (fun i => sn t i/cr t i)=0 ↔ torusWave B ((2:ℤ) • t)=φ c)) := by
  obtain ⟨b,P,hb,hP⟩ := represented_level φ B c
  have hn : P≠0 := by
    rintro rfl
    have e := hP 0
    change torusWave B ((2:ℤ) • (0 : Tor d))-φ c = _ at e
    have hw : torusWave B 0=0 := by
      change (∑ i, ((AddCircle.toCircle (∑ j, B i j • (0 : UnitAddCircle)) : Circle):ℂ).im)=0
      simp
    simp only [smul_zero,hw,zero_sub,pad,homValue,MvPolynomial.support_zero,Finset.sum_empty,
      mul_zero,neg_eq_zero] at e
    exact hc (φ.injective (e.trans (map_zero φ).symm))
  obtain ⟨D,hs,hdvd,hd⟩ := exists_squarefree_lift P hn
  refine ⟨D,hs,⟨budget b,P,hdvd,hP⟩,?_,?_⟩
  · intro t h
    change homValue φ D (sn t) (cr t)=0 at h
    have he := hP t
    change torusWave B ((2:ℤ) • t)-φ c = _ at he
    rw [pad,(hd φ _ _).mp h,mul_zero] at he
    exact sub_eq_zero.mp he
  · intro t ht
    have nn (a : Fin d → ℕ) : (∏ i, cr t i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun i _ => pow_ne_zero _ (ht i)
    have e := hP t
    change torusWave B ((2:ℤ) • t)-φ c = _ at e
    have heq : torusWave B ((2:ℤ) • t)=φ c ↔ torusWave B ((2:ℤ) • t)-φ c=0 := sub_eq_zero.symm
    rw [heq,e,pad,mul_eq_zero,or_iff_right (nn _),←hd φ (sn t) (cr t)]
    rw [homValue_chart _ _ _ _ ht,mul_eq_zero,or_iff_right (nn _)]

theorem radical_sine_level {n d : ℕ} (φ : K →+* ℝ) (B : IMat n d) {c : K} (hc : c ≠ 0) :
    ∃ D : Poly d K, Squarefree D ∧
      (∀ t, circleLift φ D t=0 → torusWave B ((2:ℤ) • t)=φ c) ∧
      (∀ t : Tor d, (∀ i,cr t i≠0) →
        (D.eval₂ φ (fun i => sn t i/cr t i)=0 ↔ torusWave B ((2:ℤ) • t)=φ c)) := by
  obtain ⟨D,hD,_,hz,he⟩ := radical_sine_level_factor φ B hc
  exact ⟨D,hD,hz,he⟩

end SinSum.Chart
