module

public import SinSum.Stabilization
public import Mathlib.Data.Nat.Pairing

@[expose] public section

open Filter
namespace SinSum.Moments

/-- One fixed computable enumeration of every positive ordered frequency tuple. -/
def decodeTuple : (n : ℕ) → ℕ → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n+1, k => Fin.cons (k.unpair.1 + 1) (decodeTuple n k.unpair.2)

theorem decodeTuple_pos (n k : ℕ) (i : Fin n) : 0 < decodeTuple n k i := by
  induction n generalizing k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    exact Fin.cases (Nat.zero_lt_succ _) (fun j => ih _ j) i

theorem exists_code {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ k, decodeTuple n k = a := by
  induction n with
  | zero => exact ⟨0,Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (Fin.tail a) (fun j => ha j.succ)
    refine ⟨Nat.pair (a 0-1) k,?_⟩
    simp only [decodeTuple,Nat.unpair_pair,hk]
    rw [Nat.sub_add_cancel (ha 0),Fin.cons_self_tail]

def passesCode (n r k : ℕ) : Bool := (spaceCandidates n r).any
  (fun rows => rows.all (fun h => decide (relationDot h (decodeTuple n k) = 0)))

theorem passesCode_iff (n r k : ℕ) :
    passesCode n r k = true ↔ accepted (spaceCandidates n r) (ofNat (decodeTuple n k)) := by
  simp [passesCode,accepted,rowAt_ofNat]

/-- Choose the least index through r passing the r-th finite equation test. -/
def canonicalIndex (n r : ℕ) : ℕ :=
  let s := (Finset.range (r+1)).filter (fun k => passesCode n r k = true)
  if h : s.Nonempty then s.min' h else 0

/-- For fixed n a concrete sequence of positive integer tuples is eventually
identically equal to one canonical optimizer. Its code is least among all optimizers. -/
theorem canonical_stabilizes {n : ℕ} (hn : 0 < n) :
    ∃ k, peak (ofNat (decodeTuple n k)) = M n ∧
      (∀ j, peak (ofNat (decodeTuple n j)) = M n → k ≤ j) ∧
      ∀ᶠ r in atTop, canonicalIndex n r = k := by
  classical
  let P := fun k => peak (ofNat (decodeTuple n k)) = M n
  have hex : ∃ k, P k := by
    obtain ⟨a,ha,hm⟩ := integer_optimizer_exists n
    obtain ⟨k,rfl⟩ := exists_code a ha
    exact ⟨k,hm⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hmin (j) (hj : P j) : k ≤ j := Nat.find_min' hex hj
  refine ⟨k,hk,hmin,?_⟩
  filter_upwards [candidates_eventually_exact hn,eventually_ge_atTop k] with r hr hkr
  have eqv (j) : passesCode n r j = true ↔ P j := by
    rw [passesCode_iff]
    exact (hr _ (fun i => Nat.cast_pos.mpr (decodeTuple_pos n j i))).symm
  let s := (Finset.range (r+1)).filter (fun j => passesCode n r j = true)
  have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(eqv k).mpr hk⟩
  have hs : s.Nonempty := ⟨k,hmem⟩
  change (if h : s.Nonempty then s.min' h else 0) = k
  rw [dif_pos hs]
  exact le_antisymm (s.min'_le _ hmem) (hmin _ ((eqv _).mp (Finset.mem_filter.mp (s.min'_mem hs)).2))

end SinSum.Moments
