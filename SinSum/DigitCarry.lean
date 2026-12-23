import SinSum.Torsion
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Simultaneous local tests for integer matrices. A block is stripped only when
all output coordinates are divisible by the base. At the first remaining block
the two-block residue is a finite observable. -/
open scoped BigOperators

namespace SinSum.LocalDigits

abbrev IntVector (s : ℕ) := Fin s → ℤ
abbrev Digit (B d : ℕ) := Fin d → Fin B
abbrev Residue (B s : ℕ) := Fin s → ZMod (B*B)

def divisible {s : ℕ} (B : ℕ) (v : IntVector s) : Prop := ∀ i, (B:ℤ) ∣ v i

def residue {s : ℕ} (B : ℕ) (v : IntVector s) : Residue B s := fun i => v i

def times {s : ℕ} (z : ℤ) (v : IntVector s) : IntVector s := fun i => z*v i

@[simp] theorem times_one {s : ℕ} (w : IntVector s) : times 1 w = w := by funext i; simp [times]

/-- After an unspecified number of common zero blocks, the two-block
residue must satisfy the given test. A zero output vector never passes. -/
def Accepts {s : ℕ} (B : ℕ) (test : Residue B s → Bool) (v : IntVector s) : Prop :=
  ∃ (t : ℕ) (w : IntVector s), v = times ((B:ℤ)^t) w ∧ ¬ divisible B w ∧ test (residue B w) = true

/-- The same property with a bound on the number of common zero blocks. -/
def Before {s : ℕ} (B : ℕ) (test : Residue B s → Bool) (v : IntVector s) (N : ℕ) : Prop :=
  ∃ (t : Fin N) (w : IntVector s), v = times ((B:ℤ)^t.val) w ∧ ¬ divisible B w ∧ test (residue B w) = true

theorem accepts_iff_before {s : ℕ} (B : ℕ) (test : Residue B s → Bool) (v : IntVector s) :
    Accepts B test v ↔ ∃ N, Before B test v N := by
  constructor
  · rintro ⟨k,w,h⟩; exact ⟨k+1,⟨k,Nat.lt_succ_self _⟩,w,h⟩
  · rintro ⟨N,k,w,h⟩; exact ⟨k.val,w,h⟩

theorem before_mono {s B m n : ℕ} {test : Residue B s → Bool} {v : IntVector s}
    (h : Before B test v m) (hle : m ≤ n) : Before B test v n := by
  obtain ⟨k,w,hk⟩ := h
  exact ⟨⟨k.val,k.isLt.trans_le hle⟩,w,hk⟩

private theorem divisible_mul {s : ℕ} (B : ℕ) (v : IntVector s) :
    divisible B (times B v) := fun i => ⟨v i,rfl⟩

theorem before_times {s B n : ℕ} (hB : 0 < B) {test : Residue B s → Bool} (v : IntVector s) :
    Before B test (times B v) (n+1) ↔ Before B test v n := by
  constructor
  · rintro ⟨⟨t,ht⟩,w,hew,hn,hgood⟩
    cases t with
    | zero =>
      have eq : times (B:ℤ) v = w := by simpa only [pow_zero,times_one] using hew
      exact (hn (eq ▸ divisible_mul B v)).elim
    | succ t =>
      refine ⟨⟨t,by omega⟩,w,?_,hn,hgood⟩
      funext i
      have eq := congrFun hew i
      change (B:ℤ)*v i = (B:ℤ)^(t+1)*w i at eq
      rw [pow_succ',mul_assoc] at eq
      exact mul_left_cancel₀ (by exact_mod_cast hB.ne' : (B:ℤ) ≠ 0) eq
  · rintro ⟨⟨t,ht⟩,w,hew,hn,hgood⟩
    refine ⟨⟨t+1,by omega⟩,w,?_,hn,hgood⟩
    funext i
    have he := congrFun hew i
    change (B:ℤ)*v i = (B:ℤ)^(t+1)*w i
    change v i = (B:ℤ)^t * w i at he
    rw [he,pow_succ',mul_assoc]

theorem before_indivisible {s B n : ℕ} {test : Residue B s → Bool} {v : IntVector s}
    (hn : ¬ divisible B v) :
    Before B test v (n+1) ↔ test (residue B v) = true := by
  constructor
  · rintro ⟨⟨t,ht⟩,w,he,_,hw⟩
    cases t with
    | zero =>
      have eq : v = w := by simpa only [pow_zero,times_one] using he
      simpa [eq] using hw
    | succ t =>
      exfalso
      apply hn
      intro i
      refine ⟨(B:ℤ)^t*w i,?_⟩
      have eq := congrFun he i
      simpa only [times,pow_succ',mul_assoc] using eq
  · intro h
    exact ⟨⟨0,Nat.zero_lt_succ _⟩,v,by simp,hn,h⟩

theorem div_add_block {s B : ℕ} (v w : IntVector s) :
    divisible B (v + times B w) ↔ divisible B v := by
  constructor
  · intro h i
    exact (dvd_add_left (dvd_mul_right (B:ℤ) (w i))).mp (h i)
  · intro h i
    exact (h i).add (dvd_mul_right _ _)

theorem residue_add_blocks {s B : ℕ} (v w : IntVector s) :
    residue B (v + times ((B:ℤ)*(B:ℤ)) w) = residue B v := by
  funext i
  change (((v i + (B:ℤ)*B*w i : ℤ)):ZMod (B*B)) = _
  rw [Int.cast_add,Int.cast_mul]
  have hz : (((B:ℤ)*B:ℤ):ZMod (B*B)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simp)
  rw [hz,zero_mul,add_zero]
  rfl

def mulRows {s d : ℕ} (A : Fin s → IntVector d) (v : IntVector d) : IntVector s :=
  fun j => ∑ i, A j i*v i

theorem mulRows_add {s d : ℕ} (A : Fin s → IntVector d) (v w : IntVector d) :
    mulRows A (v+w) = mulRows A v + mulRows A w := by
  funext j; simp [mulRows,mul_add,Finset.sum_add_distrib]
theorem mulRows_times {s d : ℕ} (A : Fin s → IntVector d) (c : ℤ) (v : IntVector d) :
    mulRows A (times c v) = times c (mulRows A v) := by
  funext j; simp only [mulRows,times,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def liftDigit {B d : ℕ} (x : Digit B d) : IntVector d := fun i => ((x i).val:ℤ)

def low {d B : ℕ} (hB : 0 < B) (v : IntVector d) : Digit B d := fun i =>
  ⟨(v i % (B:ℤ)).toNat,by
    have hpos : (0:ℤ)<B := by exact_mod_cast hB
    have := Int.emod_lt_of_pos (v i) hpos
    omega⟩

def high {d : ℕ} (B : ℕ) (v : IntVector d) : IntVector d := fun i => v i / (B:ℤ)

theorem split_blocks {d B : ℕ} (hB : 0 < B) (v : IntVector d) :
    v = liftDigit (low hB v) + times B (high B v) := by
  funext i
  change v i = ((v i % (B:ℤ)).toNat : ℤ)+(B:ℤ)*(v i/(B:ℤ))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hB.ne'))]
  exact (Int.emod_add_mul_ediv ..).symm

def rowBudget {d : ℕ} (a : IntVector d) := ∑ i, |a i|

abbrev Carry {s d : ℕ} (A : Fin s → IntVector d) :=
  (j : Fin s) → Set.Icc (-(rowBudget (A j))) (rowBudget (A j))

def liftCarry {s d : ℕ} {A : Fin s → IntVector d} (c : Carry A) : IntVector s := fun i => (c i).val

def zeroCarry {s d : ℕ} (A : Fin s → IntVector d) : Carry A := fun j =>
  ⟨0,by have h : 0 ≤ rowBudget (A j) := Finset.sum_nonneg (fun _ _ => abs_nonneg _); exact ⟨by omega,h⟩⟩

def blockSum {s d B : ℕ} (A : Fin s → IntVector d) (c : Carry A) (x : Digit B d) : IntVector s :=
  liftCarry c + mulRows A (liftDigit x)

private theorem block_bound {s d B : ℕ} (A : Fin s → IntVector d)
    (c : Carry A) (x : Digit B d) (j : Fin s) :
    |blockSum A c x j| ≤ (B:ℤ)*rowBudget (A j) := by
  have hx (i : Fin d) : |(liftDigit x i)| ≤ (B:ℤ)-1 := by
    have hi := (x i).isLt
    dsimp [liftDigit]
    rw [abs_of_nonneg (Int.ofNat_zero_le _)]
    omega
  have hh : |mulRows A (liftDigit x) j| ≤ rowBudget (A j)*((B:ℤ)-1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [rowBudget,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
  have hc : |(c j).val| ≤ rowBudget (A j) := abs_le.mpr (c j).property
  change |(c j).val + mulRows A (liftDigit x) j| ≤ _
  exact (abs_add_le _ _).trans (by nlinarith only [hc,hh])

def nextCarry {s d B : ℕ} (hB : 0 < B) (A : Fin s → IntVector d)
    (c : Carry A) (x : Digit B d) : Carry A := fun j =>
  ⟨blockSum A c x j / (B:ℤ),by
    have hp : (0:ℤ)<B := by exact_mod_cast hB
    obtain ⟨hl,hu⟩ := abs_le.mp (block_bound A c x j)
    constructor
    · apply (Int.le_ediv_iff_mul_le hp).mpr
      linarith
    · apply Int.ediv_le_of_le_mul
      · omega
      · linarith⟩

end SinSum.LocalDigits
