import SinSum.OrderCheck
import SinSum.SharpBox

/-! Feasibility of strict integer homogeneous inequalities, including cones without a supplied interior point. -/
open scoped BigOperators
namespace SinSum.LocalDigits
private def difference {d : ℕ} (a : Fin (d+1) → ℕ) : IntVector d := fun i => (a i.succ:ℤ)-(a 0:ℤ)
private def coneRow {d : ℕ} (b : IntVector d) : IntVector (d+1) := Fin.cons (-(∑ i,b i)) b

private theorem difference_dot {d : ℕ} (b : IntVector d) (a : Fin (d+1) → ℕ) :
    Moments.relationDot (coneRow b) a = ∑ i,b i*difference a i := by
  rw [Moments.relationDot,Fin.sum_univ_succ]
  simp only [coneRow,Fin.cons_zero,Fin.cons_succ,difference,mul_sub,neg_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  ring

private theorem difference_surj {d : ℕ} (z : IntVector d) :
    ∃ a : Fin (d+1) → ℕ, (∀ i, 0 < a i) ∧ difference a=z := by
  let k := (∑ i, (z i).natAbs)+1
  have hk (i) : 0 < (k:ℤ)+z i := by
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le ((z j).natAbs)) (Finset.mem_univ i)
    have he : (z i).natAbs < k := Nat.lt_succ_of_le h
    have hz : |z i| < (k:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast he
    linarith [neg_abs_le (z i)]
  refine ⟨Fin.cons k (fun i => ((k:ℤ)+z i).toNat),?_,?_⟩
  · intro i; refine Fin.cases (by simp [k]) (fun j => ?_) i
    change 0 < ((k:ℤ)+z j).toNat
    have := hk j; omega
  · funext i; simp [difference,Int.toNat_of_nonneg (hk i).le]

private def coneBudget {n d : ℕ} (C : Fin n → IntVector d) : ℕ :=
  (∑ j, ∑ i, (coneRow (C j) i).natAbs)+1

private def coneHeight {n d : ℕ} (C : Fin n → IntVector d) := (d+1)*(coneBudget C)^d

def coneCheck {n d : ℕ} (C : Fin n → IntVector d) : Bool :=
  decide (∃ a : Fin (d+1) → Fin (coneHeight C+1), ∀ i, 0<mulRows C (difference (fun j => (a j).val)) i)

theorem coneCheck_correct {n d : ℕ} (C : Fin n → IntVector d) :
    coneCheck C = true ↔ ∃ z : IntVector d, ∀ i,0<mulRows C z i := by
  simp only [coneCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha⟩; exact ⟨_,ha⟩
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha,rfl⟩ := difference_surj z
    have hR : 0 < coneBudget C := by simp [coneBudget]
    obtain ⟨b,hb,hs⟩ := Moments.short_form_compression hR a ha
    have he (i : Fin (d+1)) : b i < coneHeight C+1 := by simpa [coneHeight] using Nat.lt_succ.mpr (hb i).2
    refine ⟨fun i => ⟨b i,he i⟩,fun i => ?_⟩
    have hnat := Finset.single_le_sum (fun j _ => Nat.zero_le (∑ k, (coneRow (C j) k).natAbs))
      (Finset.mem_univ i)
    have hsum : (∑ k, (coneRow (C i) k).natAbs) ≤ coneBudget C := Nat.le_succ_of_le hnat
    have hbound : (∑ k, |coneRow (C i) k|) ≤ (coneBudget C:ℤ) := by simp_rw [←Int.natCast_natAbs]; exact_mod_cast hsum
    have h := (hs (coneRow (C i)) hbound).2
    rw [difference_dot,difference_dot] at h
    exact h.mp (hz i)

def coneListCheck {n d : ℕ} (C : Fin n → IntVector d) (L : List (Constraint d)) : Bool := coneCheck C && listCheck L

theorem coneListCheck_correct {n d : ℕ} (C : Fin n → IntVector d) (L : List (Constraint d))
    (hq : ∀ a ∈ L,0<a.order) :
    coneListCheck C L = true ↔ ∃ z : IntVector d, (∀ i,0<mulRows C z i) ∧
      ∀ a ∈ L, mulRows a.rows z ≠ 0 ∧ ¬Torsion.Hits (mulRows a.rows z) a.order a.target := by
  rw [coneListCheck,Bool.and_eq_true,coneCheck_correct]
  constructor
  · rintro ⟨⟨w,hw⟩,hl⟩; exact (listCheck_correct L hq C w hw).mp hl
  · rintro ⟨w,hw,hm⟩; exact ⟨⟨w,hw⟩,(listCheck_correct L hq C w hw).mpr ⟨w,hw,hm⟩⟩

end SinSum.LocalDigits
