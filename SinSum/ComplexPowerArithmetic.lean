module

public import SinSum.PowerArithmetic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-! Pairs of rational power-basis vectors give all coefficients of Q(x,i),
with executable field operations and a faithful interpretation in the complex numbers. -/
open scoped BigOperators IntermediateField
namespace SinSum.OrderedRoot

abbrev Pair (d : ℕ) := Vec d × Vec d

noncomputable def pairValue {d : ℕ} (a : Pair d) (x : ℝ) : ℂ := ⟨value a.1 x,value a.2 x⟩

private theorem value_zero (d : ℕ) (x : ℝ) : value (0 : Vec d) x=0 := by simp [value]

def pairRat {d : ℕ} (r : ℚ) : Pair d := (embedRat r,0)

def imaginary (d : ℕ) : Pair d := (0,embedRat 1)

def pairMul {d : ℕ} (g : Vec d) (a b : Pair d) : Pair d :=
  (mul g a.1 b.1-mul g a.2 b.2,mul g a.1 b.2+mul g a.2 b.1)

def pairInv {d : ℕ} (g : Vec d) (a : Pair d) : Pair d :=
  let r := inverse g (mul g a.1 a.1+mul g a.2 a.2)
  (mul g a.1 r, -mul g a.2 r)

theorem pairValue_rat {d : ℕ} (r : ℚ) (x : ℝ) : pairValue (pairRat (d:=d) r) x=(r:ℂ) := by
  apply Complex.ext <;> simp [pairValue,pairRat,value_embedRat,value_zero]

theorem pairValue_imaginary (d : ℕ) (x : ℝ) : pairValue (imaginary d) x=Complex.I := by
  apply Complex.ext <;> simp [pairValue,imaginary,value_embedRat,value_zero]

theorem pairValue_add {d : ℕ} (a b : Pair d) (x : ℝ) :
    pairValue (a+b) x=pairValue a x+pairValue b x := by
  apply Complex.ext <;> simp [pairValue,value_add]

theorem pairValue_neg {d : ℕ} (a : Pair d) (x : ℝ) : pairValue (-a) x= -pairValue a x := by
  apply Complex.ext <;> simp [pairValue,value_neg]

theorem pairValue_mul {d : ℕ} (g : Vec d) (a b : Pair d) (x : ℝ) (hx : defining g x=0) :
    pairValue (pairMul g a b) x=pairValue a x*pairValue b x := by
  apply Complex.ext <;> simp [pairValue,pairMul,value_sub,value_add,value_mul g _ _ x hx,
    Complex.mul_re,Complex.mul_im]

theorem pairValue_inverse {d : ℕ} (g : Vec d) (a : Pair d) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) : pairValue (pairInv g a) x=(pairValue a x)⁻¹ := by
  apply Complex.ext <;> simp [pairValue,pairInv,value_mul g _ _ x cert.root,value_inverse g _ l u x cert,
    value_add,value_neg,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,div_eq_mul_inv]

theorem pairValue_injective {d : ℕ} {g : Vec d} {l u : ℚ} {x : ℝ}
    (cert : RootCertificate g l u x) : Function.Injective (fun a : Pair d => pairValue a x) := by
  intro a b h
  exact Prod.ext (value_injective cert (congrArg Complex.re h))
    (value_injective cert (congrArg Complex.im h))

theorem value_mem_adjoin {d : ℕ} (x : ℝ) (a : Vec d) :
    value a x ∈ IntermediateField.adjoin ℚ ({x} : Set ℝ) := by
  apply IntermediateField.sum_mem
  intro i _
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.subset_adjoin ℚ _
    (Set.mem_singleton x)) _)

theorem real_range {d : ℕ} (g : Vec d) (l u : ℚ) (x : ℝ) (cert : RootCertificate g l u x)
    {z : ℝ} : (∃ a : Vec d, value a x=z) ↔ z∈IntermediateField.adjoin ℚ ({x} : Set ℝ) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact value_mem_adjoin x a
  · intro hz
    induction hz using IntermediateField.adjoin_induction with
    | mem t ht =>
      obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨reduce g [0,1],by rw [value_reduce g t cert.root]; simp [horner]⟩
    | algebraMap r => exact ⟨embedRat r,value_embedRat d r x⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := jh
      exact ⟨a+b,value_add a b x⟩
    | inv _ _ ih =>
      obtain ⟨a,rfl⟩ := ih
      exact ⟨inverse g a,value_inverse g a l u x cert⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := jh
      exact ⟨mul g a b,value_mul g a b x cert.root⟩

theorem pairValue_mem_adjoin {d : ℕ} (x : ℝ) (a : Pair d) :
    pairValue a x ∈ IntermediateField.adjoin ℚ ({(x:ℂ),Complex.I} : Set ℂ) := by
  let K := IntermediateField.adjoin ℚ ({(x:ℂ),Complex.I} : Set ℂ)
  have hreal (b : Vec d) : ((value b x:ℝ):ℂ)∈K := by
    simp only [value,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ratCast]
    apply K.sum_mem
    intro i _
    exact K.mul_mem (K.algebraMap_mem _) (pow_mem (IntermediateField.mem_adjoin_pair_left _ _ _) _)
  change (pairValue a x)∈K
  rw [← Complex.re_add_im (pairValue a x)]
  exact K.add_mem (hreal a.1) (K.mul_mem (hreal a.2) (IntermediateField.mem_adjoin_pair_right _ _ _))

theorem complex_range {d : ℕ} (g : Vec d) (l u : ℚ) (x : ℝ) (cert : RootCertificate g l u x)
    {z : ℂ} : (∃ a : Pair d, pairValue a x=z) ↔
      z∈IntermediateField.adjoin ℚ ({(x:ℂ),Complex.I} : Set ℂ) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact pairValue_mem_adjoin x a
  · intro hz
    induction hz using IntermediateField.adjoin_induction with
    | mem t ht =>
      rcases ht with h | h
      · obtain rfl := h
        refine ⟨(reduce g [0,1],0),?_⟩
        apply Complex.ext <;> simp [pairValue,value_reduce g x cert.root,horner,value_zero]
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨imaginary d,pairValue_imaginary d x⟩
    | algebraMap r => exact ⟨pairRat r,pairValue_rat r x⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := jh
      exact ⟨a+b,pairValue_add a b x⟩
    | inv _ _ ih =>
      obtain ⟨a,rfl⟩ := ih
      exact ⟨pairInv g a,pairValue_inverse g a l u x cert⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := jh
      exact ⟨pairMul g a b,pairValue_mul g a b x cert.root⟩

end SinSum.OrderedRoot
