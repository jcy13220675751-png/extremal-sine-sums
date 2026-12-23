module

public import Mathlib.Data.ZMod.Units

public import SinSum.LocalDecision
public import Mathlib.Data.ZMod.Coprime

@[expose] public section

/-! The normalized prime-power image test is exactly avoidance of the torsion point. -/
open scoped BigOperators
namespace SinSum.Torsion

theorem hits_scale {s q : ℕ} {g : ℤ} (hg : g ≠ 0) (v u : Fin s → ℤ) :
    Hits (LocalDigits.times g v) q u ↔ Hits v q u := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨g • t,fun i => ?_⟩
    rw [← mul_smul,mul_comm]
    exact ht i
  · rintro ⟨t,ht⟩
    obtain ⟨y,_,rfl⟩ := AddCircle.eq_coe_Ico t
    let b : UnitAddCircle := ((y/(g:ℝ):ℝ):UnitAddCircle)
    have hb : g • b = (y : UnitAddCircle) := by
      rw [show b = (((y/(g:ℝ)):ℝ):UnitAddCircle) from rfl,← AddCircle.coe_zsmul,zsmul_eq_mul]
      congr 1
      field_simp
    refine ⟨b,fun i => ?_⟩
    change (g*v i) • b = _
    rw [mul_comm,mul_smul,hb,ht i]

/-- A scalar test modulo q suffices whenever one direction-coordinate is invertible modulo q. -/
theorem hits_iff_with_unit_coordinate {s q : ℕ} (hq : 0 < q) (v u : Fin s → ℤ)
    (hi : ∃ i, IsUnit (v i : ZMod q)) :
    Hits v q u ↔ ∃ t : ZMod q, ∀ i, (v i : ZMod q)*t = (u i : ZMod q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨j,hj⟩ := hi
    obtain ⟨b,hb⟩ := hj.exists_right_inv
    refine ⟨b*(u j:ZMod q),fun i => ?_⟩
    have he : (v i:ZMod q)*(u j:ZMod q) = (v j:ZMod q)*(u i:ZMod q) := by
      rw [← Int.cast_mul,← Int.cast_mul,← phase_eq_iff hq]
      change (v i*u j) • _ = (v j*u i) • _
      rw [mul_smul,mul_smul]
      change v i • phase q (u j) = v j • phase q (u i)
      rw [← ht,← ht,← mul_smul,← mul_smul,mul_comm]
    linear_combination b*he + (u i:ZMod q)*hb
  · rintro ⟨b,hb⟩
    refine ⟨phase q (b.val:ℤ),fun i => ?_⟩
    change v i • ((b.val:ℤ) • _) = _
    rw [← mul_smul]
    apply (phase_eq_iff hq _ _).mpr
    simpa only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using hb i

end SinSum.Torsion

namespace SinSum.LocalDigits

theorem normalized_exists {s p : ℕ} (hp : 1 < p) (v : IntVector s) (hv : v ≠ 0) :
    ∃ (e : ℕ) (w : IntVector s), v = times ((p:ℤ)^e) w ∧ ¬divisible p w := by
  let size (z : IntVector s) := ∑ i, (z i).natAbs
  generalize he : size v = N
  induction N using Nat.strong_induction_on generalizing v with
  | ind N ih =>
    by_cases hd : divisible p v
    · let w := high p v
      have hsplit : v = times (p:ℤ) w := by
        funext i; exact (Int.mul_ediv_cancel' (hd i)).symm
      have hn : w ≠ 0 := by
        intro hzero
        apply hv
        rw [hsplit,hzero]
        funext i; simp [times]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      change w i ≠ 0 at hi
      have hpos : 0 < size w := (Int.natAbs_pos.mpr hi).trans_le
        (Finset.single_le_sum (fun j _ => Nat.zero_le (w j).natAbs) (Finset.mem_univ i))
      have hs : size v = p * size w := by
        rw [hsplit]
        simp [size,times,Finset.mul_sum,Int.natAbs_mul]
      have hlt : size w < N := by rw [← he,hs]; nlinarith
      obtain ⟨e,u,hw,hu⟩ := ih _ hlt w hn rfl
      refine ⟨e+1,u,?_,hu⟩
      rw [hsplit,hw]
      funext i; simp [times,pow_succ',mul_assoc]
    · exact ⟨0,v,by simp,hd⟩

/-- The actual prime-power projected-torsion avoidance criterion for any nonzero
integer image, including directions with a nontrivial content. -/
theorem layer_miss_iff {s p k : ℕ} (hp : p.Prime) (v u : IntVector s) (hv : v ≠ 0) :
    (∃ e, Layer p k e (misses (p^k) (pow_pos hp.pos _) u) v) ↔ ¬Torsion.Hits v (p^k) u := by
  have local_test (w : IntVector s) (hw : ¬divisible p w) :
      misses (p^k) (pow_pos hp.pos _) u (modVector (p^k) w) = true ↔ ¬Torsion.Hits w (p^k) u := by
    obtain ⟨i,hi⟩ : ∃ i, ¬(p:ℤ)∣w i := by simpa only [divisible,not_forall] using hw
    have hc : IsCoprime ((p:ℤ)^k) (w i) := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hi).pow_left
    have hu : IsUnit (w i : ZMod (p^k)) :=
      (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr (by simpa using hc)
    rw [Torsion.hits_iff_with_unit_coordinate (pow_pos hp.pos _) w u ⟨i,hu⟩]
    letI : NeZero (p^k) := ⟨(pow_pos hp.pos _).ne'⟩
    unfold misses
    exact Iff.of_eq decide_eq_true_eq
  constructor
  · rintro ⟨e,w,hv',hw,hm⟩
    rw [hv',Torsion.hits_scale (show (p:ℤ)^e ≠ 0 by exact_mod_cast pow_ne_zero e hp.ne_zero)]
    exact (local_test w hw).mp hm
  · intro hm
    obtain ⟨e,w,hv',hw⟩ := normalized_exists hp.one_lt v hv
    rw [hv',Torsion.hits_scale (show (p:ℤ)^e ≠ 0 by exact_mod_cast pow_ne_zero e hp.ne_zero)] at hm
    exact ⟨e,w,hv',hw,(local_test w hw).mpr hm⟩

end SinSum.LocalDigits
