module

public import SinSum.RawLaurent
public import SinSum.CoefficientBounds

@[expose] public section

/-! Coefficients may represent an algebraic number using a reducible squarefree
annihilator. Equality is consequently checked at the specified isolated root. -/
namespace SinSum.RawLower
open OrderedRoot

structure Arithmetic (m : ℕ) where
  g : Vec m
  l : ℚ
  u : ℚ
  positive : Vec m → Bool

structure Valid {m : ℕ} (a : Arithmetic m) (x : ℝ) : Prop where
  root : defining a.g x=0
  lo : (a.l:ℝ)≤x
  hi : x≤(a.u:ℝ)
  positive_iff : ∀ v,a.positive v=true ↔ 0<value v x
  represents : ∀ z∈IntermediateField.adjoin ℚ ({(x:ℂ),Complex.I}:Set ℂ), ∃ p : Pair m,pairValue p x=z

def vectorZero {m : ℕ} (a : Arithmetic m) (v : Vec m) : Bool := !a.positive v && !a.positive (-v)

theorem vectorZero_spec {m : ℕ} {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (v : Vec m) :
    vectorZero a v=true ↔ value v x=0 := by
  simp only [vectorZero,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,valid.positive_iff,value_neg]
  constructor
  · rintro ⟨h,k⟩; linarith
  · intro h; simp [h]

def samePair {m : ℕ} (a : Arithmetic m) (s t : Pair m) : Bool :=
  vectorZero a (s.1-t.1) && vectorZero a (s.2-t.2)

theorem samePair_spec {m : ℕ} {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (s t : Pair m) :
    samePair a s t=true ↔ pairValue s x=pairValue t x := by
  simp only [samePair,Bool.and_eq_true,vectorZero_spec valid,value_sub,sub_eq_zero,Complex.ext_iff,pairValue]

def samePoly {m d : ℕ} (a : Arithmetic m) (p q : Rows m d) : Bool :=
  ((p++q).map Prod.fst).all (fun h => samePair a (coeff p h) (coeff q h))

theorem samePoly_spec {m d : ℕ} {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (p q : Rows m d) :
    samePoly a p q=true ↔ poly x p=poly x q := by
  simp only [samePoly,List.all_eq_true,samePair_spec valid,coeff_correct]
  constructor
  · intro e
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro h
    by_cases hm : h∈(p++q).map Prod.fst
    · exact e h hm
    · have zero (b : Rows m d) (ha : h∉b.map Prod.fst) : (poly x b).coeff h=0 := by
        by_contra ne
        have mem := MomentCuts.ScalarRows.row_mem (interp x b) (Finsupp.mem_support_iff.mpr ne)
        apply ha; simpa [interp,List.map_map,Function.comp_def] using mem
      have ha : h∉p.map Prod.fst ∧ h∉q.map Prod.fst := by simpa using hm
      rw [zero p ha.1,zero q ha.2]
  · intro he h _; rw [he]

end SinSum.RawLower
