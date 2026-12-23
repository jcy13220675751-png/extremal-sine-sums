module

public import SinSum.AlgebraicSignSearch
public import SinSum.RawArithmetic

@[expose] public section

/-! Use any rational annihilator, including a reducible one, to supply all
coefficient operations needed by the finite lower-certificate enumeration. -/
open scoped BigOperators Polynomial
open Polynomial
namespace SinSum.RootInterval
open Mann OrderedRoot

def rawCoeff (f : List ℚ) (i : ℕ) : ℚ := (f[i]?).getD 0
def rawDegree (f : List ℚ) : ℕ := (Finset.range f.length).sup (fun i => if rawCoeff f i≠0 then i else 0)

theorem rawDegree_spec (f : List ℚ) (hf : coefficientPolynomial f≠0) :
    rawDegree f=(coefficientPolynomial f).natDegree := by
  let p := coefficientPolynomial f
  have coeff (i : ℕ) : rawCoeff f i=p.coeff i := (coefficientPolynomial_coeff f i).symm
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    split
    · rename_i hn; exact le_natDegree_of_ne_zero ((coeff i) ▸ hn)
    · exact Nat.zero_le _
  · have hn : rawCoeff f p.natDegree≠0 := by
      rw [coeff,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hf
    have hl : p.natDegree < f.length := by
      by_contra h
      apply hn
      simp [rawCoeff,List.getElem?_eq_none (Nat.le_of_not_lt h)]
    have h := Finset.le_sup (f:=fun i => if rawCoeff f i≠0 then i else 0) (Finset.mem_range.mpr hl)
    simpa only [if_pos hn] using! h

def monicLower (f : List ℚ) : Vec (rawDegree f-1) :=
  fun i => rawCoeff f i.val / rawCoeff f (rawDegree f)

theorem monicLower_root (f : List ℚ) (hf : coefficientPolynomial f≠0) (x : ℝ)
    (hx : aeval x (coefficientPolynomial f)=0) : defining (monicLower f) x=0 := by
  let p := coefficientPolynomial f
  have hd : rawDegree f=p.natDegree := rawDegree_spec f hf
  have hn : 0<p.natDegree := by
    by_contra h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h)
    have root : aeval x p=0 := hx
    rw [he,aeval_C] at root
    apply hf
    change p=0
    rw [he]
    have : p.coeff 0=0 := by
      change (p.coeff 0:ℝ)=0 at root
      exact_mod_cast root
    simp [this]
  have heq : rawDegree f-1+1=p.natDegree := by omega
  have nz : (p.leadingCoeff:ℝ)≠0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hf
  have he := congrArg (aeval x) p.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ] at he
  simp only [map_add,map_sum,map_mul,aeval_C,aeval_X_pow,coeff_natDegree] at he
  change aeval x p = ∑ i ∈ Finset.range p.natDegree, (p.coeff i:ℝ)*x^i +
    (p.leadingCoeff:ℝ)*x^p.natDegree at he
  rw [show aeval x p=0 from hx] at he
  have hc (i : ℕ) : rawCoeff f i=p.coeff i := (coefficientPolynomial_coeff f i).symm
  unfold defining value monicLower
  simp only [hc,hd,coeff_natDegree,Rat.cast_div]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (p.coeff i:ℝ)/(p.leadingCoeff:ℝ)*x^i)]
  rw [show p.natDegree-1+1=p.natDegree by omega]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  field_simp
  rw [heq]
  linarith only [he]

theorem coeffs_ofFn {m : ℕ} (v : Fin m→ℚ) : coefficientPolynomial (List.ofFn v)=ofFn m v := by
  ext i
  rw [coefficientPolynomial_coeff]
  by_cases hi : i<m
  · rw [ofFn_coeff_eq_val_of_lt v hi,List.getElem?_eq_getElem (by simpa using hi)]
    simp
  · rw [ofFn_coeff_eq_zero_of_ge v (by omega),List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]
    rfl

theorem horner_eq_eval (x : ℝ) (cs : List ℚ) : horner x cs=aeval x (coefficientPolynomial cs) := by
  induction cs with
  | nil => simp [horner,coefficientPolynomial]
  | cons c cs ih => simp [horner,coefficientPolynomial,ih]

theorem represents_at_root {m : ℕ} (g : Vec m) (x : ℝ) (hx : defining g x=0) (alg : IsAlgebraic ℚ x)
    (z : ℂ) (hz : z∈IntermediateField.adjoin ℚ ({(x:ℂ),Complex.I}:Set ℂ)) :
    ∃ v : Pair m,pairValue v x=z := by
  obtain ⟨d,g',l,u,cert⟩ := exists_rootCertificate x alg
  obtain ⟨a,rfl⟩ := (complex_range g' l u x cert).2 hz
  let resize (v : Vec d) := reduce g (List.ofFn v)
  have h (v : Vec d) : value (resize v) x=value v x := by
    change value (reduce g (List.ofFn v)) x=value v x
    rw [value_reduce g x hx,horner_eq_eval,coeffs_ofFn,←value_eq_aeval]
  exact ⟨(resize a.1,resize a.2),Complex.ext (h a.1) (h a.2)⟩

/-- All runtime data are rational coefficient sequences and rational enclosures. -/
def arithmeticOfRoot (f : List ℚ) (W : ℕ→ℚ×ℚ) (hf : coefficientPolynomial f≠0)
    (valid : ∃ x, Approximates W x ∧ aeval x (coefficientPolynomial f)=0) :
    RawLower.Arithmetic (rawDegree f-1) where
  g := monicLower f
  l := (W 0).1
  u := (W 0).2
  positive v := positiveAt f (List.ofFn v) W hf valid

theorem arithmeticOfRoot_valid (f : List ℚ) (W : ℕ→ℚ×ℚ) (hf : coefficientPolynomial f≠0)
    {x : ℝ} (hw : Approximates W x) (hx : aeval x (coefficientPolynomial f)=0) :
    RawLower.Valid (arithmeticOfRoot f W hf ⟨x,hw,hx⟩) x := by
  refine ⟨monicLower_root f hf x hx,(hw.bounds 0).1.le,(hw.bounds 0).2.le,?_,?_⟩
  · intro v
    change positiveAt f (List.ofFn v) W hf ⟨x,hw,hx⟩=true ↔ _
    rw [positiveAt_spec f _ W hf hw hx,coeffs_ofFn,←value_eq_aeval]
  · exact represents_at_root _ x (monicLower_root f hf x hx) ⟨_,hf,hx⟩

end SinSum.RootInterval
