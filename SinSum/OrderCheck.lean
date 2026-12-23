module

public import SinSum.AssignedPrimes
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! The finite local-incidence graph for arbitrary positive moduli. -/
open scoped BigOperators
namespace SinSum.LocalDigits

def allPrimes {m : ℕ} (q : Fin m → ℕ) := Finset.univ.biUnion (fun j => (q j).primeFactors)

def primeAt {m : ℕ} (q : Fin m → ℕ) (l : Fin (allPrimes q).card) : ℕ :=
  ((allPrimes q).orderIsoOfFin rfl l).val

theorem primeAt_prime {m : ℕ} (q : Fin m → ℕ) (l : Fin (allPrimes q).card) :
    (primeAt q l).Prime := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (((allPrimes q).orderIsoOfFin rfl l).property)
  exact Nat.prime_of_mem_primeFactors hj

private theorem primeAt_coprime {m : ℕ} (q : Fin m → ℕ) :
    Pairwise (fun l k => (primeAt q l).Coprime (primeAt q k)) := by
  intro l k hlk
  exact (Nat.coprime_primes (primeAt_prime q l) (primeAt_prime q k)).mpr
    (fun he => hlk ((allPrimes q).orderIsoOfFin rfl |>.injective (Subtype.ext he)))

private theorem primeAt_prod {m : ℕ} (q : Fin m → ℕ) (hq : ∀ j, 0<q j) (j : Fin m) :
    (∏ l, (primeAt q l)^((q j).factorization (primeAt q l))) = q j := by
  let f (p : ℕ) := p^((q j).factorization p)
  have sub : (q j).primeFactors ⊆ allPrimes q := fun p hp => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hp⟩
  calc
    _ = ∏ l : (allPrimes q), f l.val := ((allPrimes q).orderIsoOfFin rfl).toEquiv.prod_comp _
    _ = ∏ p ∈ allPrimes q, f p := Finset.prod_coe_sort _ _
    _ = ∏ p ∈ (q j).primeFactors, f p := by
      symm; apply Finset.prod_subset sub
      intro p _ hp
      have hz : (q j).factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [f,hz]
    _ = q j := Nat.prod_factorization_pow_eq_self (hq j).ne'

/-- The finite Boolean arithmetic decision uses the primes in the input orders. -/
def orderCheck {m d : ℕ} {s : Fin m → ℕ} (q : Fin m → ℕ) (A : (j : Fin m) → Fin (s j) → IntVector d)
    (u : (j : Fin m) → IntVector (s j)) : Bool :=
  familyCheck (primeAt q) (fun l => (primeAt_prime q l).pos)
    (fun l j => (q j).factorization (primeAt q l)) A u

theorem orderCheck_correct {m d n : ℕ} {s : Fin m → ℕ} (q : Fin m → ℕ) (hq : ∀ j,0<q j)
    (A : (j : Fin m) → Fin (s j) → IntVector d) (u : (j : Fin m) → IntVector (s j))
    (C : Fin n → IntVector d) (w : IntVector d) (hcone : ∀ i,0<mulRows C w i) :
    orderCheck q A u = true ↔ ∃ z : IntVector d, (∀ i,0<mulRows C z i) ∧
      ∀ j, mulRows (A j) z ≠ 0 ∧ ¬Torsion.Hits (mulRows (A j) z) (q j) (u j) := by
  unfold orderCheck
  rw [familyCheck_correct (primeAt q) (primeAt_prime q) (primeAt_coprime q) _ A u C w hcone]
  simp_rw [primeAt_prod q hq]

/-- Each input constraint may have a different number of character rows and a different order. -/
structure Constraint (d : ℕ) where
  size : ℕ
  rows : Fin size → IntVector d
  order : ℕ
  target : IntVector size

def listCheck {d : ℕ} (L : List (Constraint d)) : Bool :=
  orderCheck (fun j => (L.get j).order) (fun j => (L.get j).rows) (fun j => (L.get j).target)

theorem listCheck_correct {d n : ℕ} (L : List (Constraint d)) (hq : ∀ a ∈ L,0<a.order)
    (C : Fin n → IntVector d) (w : IntVector d) (hcone : ∀ i,0<mulRows C w i) :
    listCheck L = true ↔ ∃ z : IntVector d, (∀ i,0<mulRows C z i) ∧
      ∀ a ∈ L, mulRows a.rows z ≠ 0 ∧ ¬Torsion.Hits (mulRows a.rows z) a.order a.target := by
  rw [listCheck,orderCheck_correct _ (fun j => hq _ (List.get_mem L j)) _ _ C w hcone]
  constructor
  · rintro ⟨z,hz,ha⟩; refine ⟨z,hz,fun a h => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    exact ha j
  · rintro ⟨z,hz,ha⟩; exact ⟨z,hz,fun j => ha _ (List.get_mem L j)⟩

end SinSum.LocalDigits
