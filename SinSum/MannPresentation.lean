module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic
public import SinSum.Mann

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SinSum.Mann

/-- The least common conductor of the ratios excludes a constant residue
class modulo each prime divisor. This is the normalization in Mann's theorem. -/
theorem normalized_presentation {ι : Type*} [Fintype ι] (z : ι → ℂ) (j : ι)
    (torsion : ∀ i, ∃ m : ℕ, 0 < m ∧ z i ^ m = 1) :
    ∃ (N : ℕ) (ζ : ℂ) (E : ι → ℕ), 0 < N ∧ IsPrimitiveRoot ζ N ∧
      (∀ i, ζ^(E i) = z i / z j) ∧
      ∀ p : ℕ, p.Prime → p ∣ N → ∃ i k, E i % p ≠ E k % p := by
  classical
  choose t hpos hpow using torsion
  have zne (i : ι) : z i ≠ 0 := by
    intro hz
    simpa [hz, zero_pow (hpos i).ne'] using hpow i
  let P (m : ℕ) := 0 < m ∧ ∀ i, (z i / z j)^m = 1
  have hex : ∃ m, P m := by
    let d := ∏ i, t i
    have e (i : ι) : z i ^ d = 1 := by
      obtain ⟨v,hv⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ i)
      change z i ^ (∏ i, t i) = 1
      rw [hv,pow_mul,hpow,one_pow]
    exact ⟨d,Finset.prod_pos (fun i _ => hpos i),fun i => by rw [div_pow,e,e,div_self one_ne_zero]⟩
  let N := Nat.find hex
  have hN : P N := Nat.find_spec hex
  have hn : 0 < N := hN.1
  letI : NeZero N := ⟨hn.ne'⟩
  have hzeta := Complex.isPrimitiveRoot_exp N hn.ne'
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := hzeta
  choose E hE hr using fun i => hζ.eq_pow_of_pow_eq_one (hN.2 i)
  refine ⟨N,ζ,E,hn,hζ,hr,?_⟩
  intro p pp hd
  by_contra! hmix
  have hj : p ∣ E j := hd.trans ((hζ.pow_eq_one_iff_dvd _).mp (by rw [hr,div_self (zne j)]))
  have he (i : ι) : p ∣ E i := Nat.dvd_of_mod_eq_zero <| (hmix i j).trans (Nat.mod_eq_zero_of_dvd hj)
  have hdiv : (N/p)*p = N := Nat.div_mul_cancel hd
  have hz : 0 < N/p := Nat.div_pos (Nat.le_of_dvd hn hd) pp.pos
  have hsmall : P (N/p) := by
    refine ⟨hz,fun i => ?_⟩
    obtain ⟨s,hs⟩ := he i
    have e : p*s*(N/p)=N*s := calc
      _ = ((N/p)*p)*s := by ring
      _ = _ := by rw [hdiv]
    rw [← hr,hs,← pow_mul,e,
      pow_mul,hζ.pow_eq_one,one_pow]
  exact (not_le_of_gt (Nat.div_lt_self hn pp.one_lt)) (Nat.find_min' hex hsmall)

theorem divides_primorial {N m : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ N → ¬ p^2 ∣ N ∧ p ≤ m) : N ∣ primorial m := by
  have hsq : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr (fun p hp hv =>
    (h p hp (dvd_trans (dvd_mul_right p p) hv)).1 (by simpa [pow_two] using hv))
  rw [← Nat.prod_primeFactors_of_squarefree hsq,primorial]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (h p hpp hd).2),hpp⟩

/-- Mann's bound for any two terms in an irredundant rational vanishing sum
of roots of unity. The power is the product of the primes at most the number of terms. -/
theorem ratio_order_bound {ι : Type*} [Fintype ι] (c : ι → ℚ) (z : ι → ℂ)
    (torsion : ∀ i, ∃ m : ℕ, 0 < m ∧ z i^m = 1)
    (zero : ∑ i, (c i:ℂ)*z i = 0) (irr : Irredundant (fun i => (c i:ℂ)*z i)) (i j : ι) :
    (z i / z j)^(primorial (Fintype.card ι)) = 1 := by
  classical
  obtain ⟨N,ζ,E,hN,hζ,hpow,hmix⟩ := normalized_presentation z j torsion
  have hne : z j ≠ 0 := by
    obtain ⟨k,hk,he⟩ := torsion j
    intro h
    simpa [h,zero_pow hk.ne'] using he
  have rescale (s : Finset ι) : ∑ k ∈ s, (c k:ℂ)*ζ^(E k) = (∑ k ∈ s, (c k:ℂ)*z k) / z j := by
    simp only [hpow,mul_div_assoc',Finset.sum_div]
  have hzero : ∑ k, (c k:ℂ)*ζ^(E k) = 0 := by rw [rescale,zero,zero_div]
  have hirr : Irredundant (fun k => (c k:ℂ)*ζ^(E k)) := fun s hs hproper => by
    rw [rescale]
    exact div_ne_zero (irr s hs hproper) hne
  obtain ⟨d,hd⟩ := divides_primorial (m := Fintype.card ι) (N := N) (fun p hp hv =>
    prime_bound hN hζ hp hv c E hzero hirr (hmix p hp hv))
  rw [← hpow,hd,← pow_mul,Nat.mul_left_comm,pow_mul,hζ.pow_eq_one,one_pow]

end SinSum.Mann
