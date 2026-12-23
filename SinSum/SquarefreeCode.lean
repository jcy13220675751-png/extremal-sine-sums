import SinSum.RationalDivision
import Mathlib.FieldTheory.Perfect

/-! Certified executable extraction of a polynomial defining the same roots, all simple. -/
open scoped Polynomial
open Polynomial
namespace SinSum.Coeffs
open Mann

private abbrev Witness := List ℚ × List ℚ × List ℚ × List ℚ × List ℚ × ℕ
private def candidate (n : ℕ) : Witness := (Encodable.decode (α := Witness) n).getD default

private def passes (cs : List ℚ) (w : Witness) : Bool :=
  let (s,f,g,a,b,k) := w
  equal (mul s f) cs && equal (mul cs g) (pow s k) && equal (add (mul a s) (mul b (derivative s))) [1]

private theorem criterion (cs s f g a b : List ℚ) (k : ℕ) :
    passes cs (s,f,g,a,b,k)=true ↔
      coefficientPolynomial s*coefficientPolynomial f=coefficientPolynomial cs ∧
      coefficientPolynomial cs*coefficientPolynomial g=(coefficientPolynomial s)^k ∧
      coefficientPolynomial a*coefficientPolynomial s+
        coefficientPolynomial b*(coefficientPolynomial s).derivative=1 := by
  simp [passes,equal_spec,mul_spec,pow_spec,add_spec,derivative_spec,coefficientPolynomial,and_assoc]

private theorem find_exists (cs : List ℚ) (hn : coefficientPolynomial cs ≠ 0) : ∃ n, passes cs (candidate n)=true := by
  obtain ⟨S,k,hs,⟨F,hf⟩,⟨G,hg⟩⟩ := exists_squarefree_dvd_pow_of_ne_zero hn
  obtain ⟨A,B,hbez⟩ := PerfectField.separable_iff_squarefree.mpr hs
  obtain ⟨s,rfl⟩ := exists_coefficients S
  obtain ⟨f,rfl⟩ := exists_coefficients F
  obtain ⟨g,rfl⟩ := exists_coefficients G
  obtain ⟨a,rfl⟩ := exists_coefficients A
  obtain ⟨b,rfl⟩ := exists_coefficients B
  let w : Witness := (s,f,g,a,b,k)
  refine ⟨Encodable.encode w,?_⟩
  rw [candidate,Encodable.encodek,Option.getD_some]
  exact (criterion cs s f g a b k).mpr ⟨hf.symm,hg.symm,hbez⟩

private def checkedWitness (cs : List ℚ) (h : coefficientPolynomial cs ≠ 0) : Witness :=
  let w := radicalCertificate cs
  if passes cs w then w else candidate (Nat.find (find_exists cs h))

private theorem checkedWitness_spec (cs : List ℚ) (h : coefficientPolynomial cs ≠ 0) :
    passes cs (checkedWitness cs h)=true := by
  simp only [checkedWitness]; split
  · assumption
  · exact Nat.find_spec (find_exists cs h)

def squarefreePart (cs : List ℚ) (h : coefficientPolynomial cs ≠ 0) : List ℚ :=
  (checkedWitness cs h).1

/-- Evaluation over any field of characteristic zero gives the same roots and a nonvanishing
derivative at each root of the output polynomial. -/
theorem squarefree_eval {K : Type*} [Field K] [CharZero K] (cs : List ℚ) (h : coefficientPolynomial cs≠0) (x : K) :
    let S := coefficientPolynomial (squarefreePart cs h)
    (aeval x S=0 ↔ aeval x (coefficientPolynomial cs)=0) ∧ (aeval x S=0 → aeval x S.derivative≠0) := by
  let w := checkedWitness cs h
  have valid : passes cs w=true := checkedWitness_spec cs h
  change (aeval x (coefficientPolynomial w.1)=0 ↔ _) ∧ _
  change (aeval x (coefficientPolynomial w.1)=0 ↔ _) ∧
    (aeval x (coefficientPolynomial w.1)=0 → aeval x (coefficientPolynomial w.1).derivative≠0)
  obtain ⟨s,f,g,a,b,k⟩ := w
  obtain ⟨h1,h2,h3⟩ := (criterion ..).mp valid
  constructor
  · constructor
    · intro hz; rw [←h1,map_mul,hz,zero_mul]
    · intro hz
      have he := congrArg (aeval x) h2
      simp only [map_mul,map_pow,hz,zero_mul] at he
      by_contra ne
      exact pow_ne_zero k ne he.symm
  · intro hz hd
    have he := congrArg (aeval x) h3
    simp [hz,hd] at he

end SinSum.Coeffs
