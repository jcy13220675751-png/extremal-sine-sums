module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic

@[expose] public section

/-! Prime-by-prime order bound for an irredundant rational relation among roots of unity. -/
noncomputable section
open scoped BigOperators Polynomial
open Polynomial
namespace SinSum.Mann

variable {ι : Type*} [Fintype ι]

/-- No nonempty proper subset has sum zero. -/
def Irredundant (t : ι → ℂ) : Prop :=
  ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, t i ≠ 0

/-- Automorphisms of a rational cyclotomic field preserve rational vanishing sums. -/
theorem conjugate_sum {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (c : ι → ℚ) (e : ι → ℕ) (ht : ∑ i, (c i : ℂ)*ζ^(e i) = 0)
    {k : ℕ} (hk : k.Coprime N) : ∑ i, (c i : ℂ)*(ζ^k)^(e i) = 0 := by
  let f : ℚ[X] := ∑ i, C (c i) * X^(e i)
  have ev (z : ℂ) : aeval z f = ∑ i, (c i : ℂ)*z^(e i) := by simp [f]
  rw [← ev] at ht ⊢
  rw [← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hz hN] at ht
  rwa [← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat (hz.pow_of_coprime k hk) hN]

private theorem fourier_orthogonal {p : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω p)
    (e : ℕ) (b : Fin p) :
    ∑ j : Fin p, (ω^(e+(p-b.val)))^j.val = if e%p=b.val then (p:ℂ) else 0 := by
  have hd : p ∣ e+(p-b.val) ↔ e%p=b.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub b.isLt.le]
    rw [ZMod.natCast_self,zero_sub,← sub_eq_add_neg,sub_eq_zero,ZMod.natCast_eq_natCast_iff']
    simp [Nat.mod_eq_of_lt b.isLt]
  by_cases h : e%p=b.val
  · rw [if_pos h,(hw.pow_eq_one_iff_dvd _).mpr (hd.mpr h)]
    simp
  · rw [if_neg h,Fin.sum_univ_eq_sum_range]
    have hpow : (ω^(e+(p-b.val)))^p = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
    have hne : ω^(e+(p-b.val)) ≠ 1 := fun he => h (hd.mp ((hw.pow_eq_one_iff_dvd _).mp he))
    have hh := geom_sum_mul (ω^(e+(p-b.val))) p
    rw [hpow, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)

def twist (p : ℕ) (ω : ℂ) (t : ι → ℂ) (e : ι → ℕ) (j : Fin p) : ℂ :=
  ∑ i, t i * ω ^ (j.val*e i)

private theorem extract_fiber {p : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω p)
    (t : ι → ℂ) (e : ι → ℕ) (b : Fin p) :
    (∑ j : Fin p, twist p ω t e j * ω^(j.val*(p-b.val))) =
      (p:ℂ) * ∑ i ∈ Finset.univ.filter (fun i => e i % p=b.val), t i := by
  classical
  simp only [twist,Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = t i * ∑ j : Fin p, (ω^(e i+(p-b.val)))^j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc,← pow_add,← pow_mul,← Nat.mul_add,Nat.mul_comm]
    _ = _ := by rw [fourier_orthogonal hw]; split <;> simp_all [mul_comm]

/-- Each prime occurring nontrivially in the normalized exponents occurs
only to the first power in the order and is at most the number of terms. -/
theorem prime_bound {N p : ℕ} (hN : 0 < N) {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (hp : p.Prime) (hd : p ∣ N) (c : ι → ℚ) (e : ι → ℕ)
    (ht : ∑ i, (c i : ℂ)*ζ^(e i) = 0)
    (hirr : Irredundant (fun i => (c i : ℂ)*ζ^(e i)))
    (hmix : ∃ i j, e i % p ≠ e j % p) : ¬p^2 ∣ N ∧ p ≤ Fintype.card ι := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,rfl⟩ := hd
  let ω := ζ^m
  let t := fun i => (c i : ℂ)*ζ^(e i)
  let F := twist p ω t e
  have hw : IsPrimitiveRoot ω p := hz.pow hN (Nat.mul_comm _ _)
  have hc (j : Fin p) : F j = ∑ i, (c i : ℂ)*(ζ^(1+j.val*m))^(e i) := by
    apply Finset.sum_congr rfl
    intro i _
    change ((c i : ℂ)*ζ^(e i)) * (ζ^m)^(j.val*e i) = _
    rw [mul_assoc,← pow_mul,← pow_add,← pow_mul]
    congr 2
    ring
  have hbad (j : Fin p) (hj : F j ≠ 0) : 1+(j.val:ZMod p)*(m:ZMod p)=0 := by
    by_contra he
    apply hj
    rw [hc]
    apply conjugate_sum hN hz c e ht
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      apply he
      simpa using (ZMod.natCast_eq_zero_iff _ p).2 hd
    · exact (Nat.coprime_add_mul_right_left 1 m j.val).2 (Nat.coprime_one_left _)
  let β (i : ι) : Fin p := ⟨e i % p, Nat.mod_lt _ hp.pos⟩
  obtain ⟨i,l,hil⟩ := hmix
  let s := Finset.univ.filter (fun a => e a % p=(β i).val)
  have hs : s.Nonempty := ⟨i,by simp [s,β]⟩
  have hs' : s ≠ Finset.univ := by
    intro he
    have hl : l ∈ s := he ▸ Finset.mem_univ _
    exact hil ((Finset.mem_filter.mp hl).2.symm)
  have hpart : ∑ i ∈ s, t i ≠ 0 := hirr s hs hs'
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨k,hk⟩ : ∃ j : Fin p, F j ≠ 0 := by
    by_contra! he
    have h := extract_fiber hw t e (β i)
    change (∑ j : Fin p, F j * ω ^ (j.val*(p-(β i).val))) = (p:ℂ)*∑ i ∈ s, t i at h
    simp only [he,zero_mul,Finset.sum_const_zero] at h
    exact (mul_ne_zero hpC hpart) h.symm
  have hbk := hbad k hk
  have hm : (m:ZMod p) ≠ 0 := by
    intro he
    simp [he] at hbk
  have hother (j : Fin p) (hj : j ≠ k) : F j = 0 := by
    by_contra he
    have hbj := hbad j he
    have eqv : (j.val:ZMod p) = (k.val:ZMod p) :=
      mul_right_cancel₀ hm (add_left_cancel (hbj.trans hbk.symm))
    apply hj
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt]
      using (ZMod.natCast_eq_natCast_iff' _ _ _).mp eqv
  constructor
  · intro hd
    apply hm
    apply (ZMod.natCast_eq_zero_iff m p).mpr
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa only [pow_two] using hd)
  · have hsurj : Function.Surjective β := by
      intro b
      by_contra he
      have hnone : (Finset.univ.filter fun i => e i%p=b.val) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact he ⟨i,Fin.ext (Finset.mem_filter.mp hi).2⟩
      have hh := extract_fiber hw t e b
      change (∑ j : Fin p, F j * ω ^ (j.val*(p-b.val))) = _ at hh
      rw [Finset.sum_eq_single k,hnone,Finset.sum_empty,mul_zero] at hh
      · exact (mul_ne_zero hk (pow_ne_zero _ (hw.ne_zero hp.ne_zero))) hh
      · intro j _ hj
        rw [hother j hj,zero_mul]
      · simp
    simpa using Fintype.card_le_of_surjective β hsurj

end SinSum.Mann
