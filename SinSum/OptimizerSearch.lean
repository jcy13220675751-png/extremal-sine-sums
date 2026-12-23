module

public import SinSum.Canonical
public import SinSum.TorusIsolation

@[expose] public section

/-! A simultaneous search over every positive integer tuple and every finite
lower-certificate bound. The first acceptance determines an exact optimum. -/
open scoped Polynomial
open Polynomial
namespace SinSum.OptimizerSearch
open Moments TorusGrid RootInterval Mann

structure Result (n : ℕ) where
  frequencies : Fin n → ℕ
  coefficients : List ℚ
  lower : ℚ
  upper : ℚ

def Result.correct {n : ℕ} (r : Result n) : Prop :=
  (∀ i,0<r.frequencies i) ∧ peak (ofNat r.frequencies)=M n ∧ coefficientPolynomial r.coefficients≠0 ∧
  (r.lower:ℝ)<M n ∧ M n<(r.upper:ℝ) ∧ aeval (M n) (coefficientPolynomial r.coefficients)=0 ∧
  ∀ z : ℝ,(r.lower:ℝ)≤z → z≤(r.upper:ℝ) → aeval z (coefficientPolynomial r.coefficients)=0 → z=M n

theorem acceptance_exists (n : ℕ) (check : ℕ→ℕ→Bool)
    (criterion : ∀ k,(∃ cap,check k cap=true) ↔ peak (ofNat (decodeTuple n k))≤M n) :
    ∃ z : ℕ, check z.unpair.1 z.unpair.2=true := by
  obtain ⟨a,hpos,opt⟩ := integer_optimizer_exists n
  obtain ⟨k,rfl⟩ := exists_code a hpos
  obtain ⟨cap,hcap⟩ := (criterion k).2 opt.le
  exact ⟨Nat.pair k cap,by simpa using hcap⟩

/-- Pairing the tuple index with the certificate bound prevents an unsuccessful tuple
from blocking inspection of the remaining tuples. -/
def tupleCode (n : ℕ) (check : ℕ→ℕ→Bool)
    (criterion : ∀ k,(∃ cap,check k cap=true) ↔ peak (ofNat (decodeTuple n k))≤M n) : ℕ :=
  (Nat.find (acceptance_exists n check criterion)).unpair.1

theorem tupleCode_optimal (n : ℕ) (check : ℕ→ℕ→Bool)
    (criterion : ∀ k,(∃ cap,check k cap=true) ↔ peak (ofNat (decodeTuple n k))≤M n) :
    peak (ofNat (decodeTuple n (tupleCode n check criterion)))=M n := by
  let z := Nat.find (acceptance_exists n check criterion)
  have hz : check z.unpair.1 z.unpair.2=true := Nat.find_spec (acceptance_exists n check criterion)
  apply le_antisymm ((criterion _).1 ⟨z.unpair.2,hz⟩) (M_le_peak ?_)
  intro i
  change (0:ℝ)<(decodeTuple n z.unpair.1 i:ℝ)
  exact_mod_cast decodeTuple_pos n z.unpair.1 i

/-- Assemble the optimal tuple and the polynomial isolating its real peak. All
correctness and termination conditions are erased when this function is evaluated. -/
def run {n : ℕ} (upper : (Fin n→ℕ) → List ℚ)
    (upper_valid : ∀ a, Annihilates (column a) (upper a)) (check : ℕ→ℕ→Bool)
    (criterion : ∀ k,(∃ cap,check k cap=true) ↔ peak (ofNat (decodeTuple n k))≤M n) : Result n :=
  let a := decodeTuple n (tupleCode n check criterion)
  let I := isolate (upper a) (windows (column a)) (upper_valid a).1
    ⟨maximum (column a),windows_maximum _,(upper_valid a).2⟩
  ⟨a,upper a,I.1,I.2⟩

theorem run_correct {n : ℕ} (upper : (Fin n→ℕ) → List ℚ)
    (upper_valid : ∀ a, Annihilates (column a) (upper a)) (check : ℕ→ℕ→Bool)
    (criterion : ∀ k,(∃ cap,check k cap=true) ↔ peak (ofNat (decodeTuple n k))≤M n) :
    (run upper upper_valid check criterion).correct := by
  let a := decodeTuple n (tupleCode n check criterion)
  have hm : peak (ofNat a)=M n := tupleCode_optimal n check criterion
  have he : maximum (column a)=M n := (maximum_column a).trans hm
  have hw := windows_maximum (column a)
  have root := (upper_valid a).2
  obtain ⟨hl,hu,unique⟩ := isolate_spec (upper a) _ (upper_valid a).1
    ⟨maximum (column a),hw,root⟩ hw root
  refine ⟨decodeTuple_pos n _,hm,(upper_valid a).1,he ▸ hl,he ▸ hu,he ▸ root,?_⟩
  intro z ha hb hz
  exact (unique z ⟨ha,hb⟩ hz).trans he

end SinSum.OptimizerSearch
