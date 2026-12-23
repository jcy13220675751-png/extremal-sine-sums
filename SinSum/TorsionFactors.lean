module

public import SinSum.Torsion
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-! A ray hits a torsion point exactly when it hits all its coprime primary components. -/
namespace SinSum.Torsion
open scoped BigOperators

private theorem phase_mul_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ℤ) :
    (n:ℤ) • phase (m*n) u = phase m u := by
  unfold phase
  simp only [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
  apply congrArg (fun x : ℝ => (x : UnitAddCircle))
  field_simp

private theorem phase_mul_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ℤ) :
    (m:ℤ) • phase (m*n) u = phase n u := by
  rw [Nat.mul_comm]
  exact phase_mul_left hn hm u

theorem hits_mul_iff {d m n : ℕ} (v u : Fin d → ℤ) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) : Hits v (m*n) u ↔ Hits v m u ∧ Hits v n u := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨⟨(n:ℤ) • t,fun i => by rw [smul_comm,ht,phase_mul_left hm hn]⟩,
      ⟨(m:ℤ) • t,fun i => by rw [smul_comm,ht,phase_mul_right hm hn]⟩⟩
  · rintro ⟨⟨tm,htm⟩,⟨tn,htn⟩⟩
    let a := m.gcdA n
    let b := m.gcdB n
    have hab : b*(n:ℤ)+a*(m:ℤ)=1 := by
      have he := Nat.gcd_eq_gcd_ab m n
      rw [hc.gcd_eq_one,Nat.cast_one] at he
      dsimp [a,b]
      linarith only [he]
    refine ⟨b • tm + a • tn,fun i => ?_⟩
    rw [smul_add,smul_comm (v i) b,smul_comm (v i) a,htm,htn,
      ← phase_mul_left hm hn, ← phase_mul_right hm hn, ← mul_smul, ← mul_smul, ← add_smul,hab,one_smul]

theorem hits_one {d : ℕ} (v u : Fin d → ℤ) : Hits v 1 u := by
  refine ⟨0,fun i => ?_⟩
  have he := (phase_eq_iff (q := 1) (by decide) (u i) 0).mpr (Subsingleton.elim _ _)
  simpa [phase] using he.symm

/-- Factorization over an arbitrary finite set of positive pairwise coprime moduli. -/
theorem hits_prod_iff {ι : Type*} {d : ℕ} (s : Finset ι) (q : ι → ℕ) (v u : Fin d → ℤ)
    (hp : ∀ i ∈ s, 0 < q i)
    (hc : Set.Pairwise (↑s : Set ι) (fun i j => (q i).Coprime (q j))) :
    Hits v (∏ i ∈ s, q i) u ↔ ∀ i ∈ s, Hits v (q i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hits_one]
  | @insert i s hi ih =>
    have hpos : ∀ j ∈ s, 0 < q j := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hcop : Set.Pairwise (↑s : Set ι) (fun i j => (q i).Coprime (q j)) :=
      hc.mono (by intro k hk; exact Finset.mem_insert_of_mem hk)
    have hi' : (q i).Coprime (∏ j ∈ s, q j) := Nat.coprime_prod_right_iff.mpr
      (fun j hj => hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        (by rintro rfl; exact hi hj))
    rw [Finset.prod_insert hi,hits_mul_iff v u (hp i (Finset.mem_insert_self _ _))
      (Finset.prod_pos hpos) hi',ih hpos hcop]
    simp

end SinSum.Torsion
