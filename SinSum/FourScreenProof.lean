module

public import SinSum.Dyadic
public import SinSum.FourBridge
public import SinSum.FourScreenBase

@[expose] public section

namespace SinSum.FourScreen
open FourCutoff
noncomputable section
set_option maxRecDepth 16000

private theorem sum_eq (v : Fin 4 → ℤ) : (fourSum v : ℝ) = ∑ i, (v i : ℝ) := by
  simp [fourSum,Fin.sum_univ_succ,add_assoc]

private theorem energy_eq (P : Plane) : (intEnergy P : ℝ) = energy P.A P.B := by
  rw [intEnergy,sum_eq]
  unfold energy
  push_cast
  rfl

private theorem lower_planar (P : Plane) :
    (sampleValue P : ℝ)/1000000 ≤ planar P.A P.B
      (2*Real.pi*P.u/1024) (2*Real.pi*P.v/1024) := by
  rw [sampleValue,sum_eq, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  convert Dyadic.lower_le (ints P P.u P.v i) using 2
  unfold ints
  push_cast
  ring

private theorem lower_circle (a : Fin 4 → ℤ) (k : ℕ) :
    (fourSum (fun i => Dyadic.lower (a i*k)) : ℝ)/1000000 ≤ peak (fun i => (a i:ℝ)) := by
  apply le_trans _ (wave_le_peak _ (2*Real.pi*k/1024))
  rw [sum_eq,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  convert Dyadic.lower_le (a i*k) using 2
  push_cast
  ring

private theorem coord_bounds {p q : ℤ} {b N : ℕ} (hs : squares p q ≤ (N:ℤ))
    (hN : N < (b+1)^2) : -(b:ℤ) ≤ p ∧ p ≤ b := by
  have hn : (N:ℤ) < ((b:ℤ)+1)^2 := by exact_mod_cast hN
  have hp : p^2 < ((b:ℤ)+1)^2 := by unfold squares at hs; nlinarith [sq_nonneg q]
  have hb : 0 ≤ (b:ℤ) := by positivity
  constructor
  · by_contra! h
    have hh : (b:ℤ)+1 ≤ -p := by omega
    nlinarith [sq_le_sq' (show -(-p) ≤ (b:ℤ)+1 by omega) hh]
  · by_contra! h
    have hh : (b:ℤ)+1 ≤ p := by omega
    nlinarith [sq_le_sq' (show -p ≤ (b:ℤ)+1 by omega) hh]

/-- The semantic implication of the finite table for one certified plane. -/
theorem screen_of_verified {P : Plane} (hP : verifiedPlane P) {r s : ℝ}
    (ha : Positive (linearInput P.A P.B r s)) (hm : peak (linearInput P.A P.B r s) ≤ 12/5) :
    ∃ (e : Equiv.Perm (Fin 4)) (c : ℝ), 0 < c ∧
      (linearInput P.A P.B r s) ∘ e = fun i => c*(target i : ℝ) := by
  obtain ⟨hframe,hrow⟩ := hP
  obtain ⟨hg,hl,hb⟩ := of_decide_eq_true hframe
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra! hs
    have := ha 0
    simp [linearInput,hs] at this
  have hgap : (12:ℝ)/5 < (sampleValue P : ℝ)/1000000 := by
    unfold gap at hg
    have hv : (2400000 : ℝ) < sampleValue P := by
      exact_mod_cast (show (2400000:ℤ)<sampleValue P by omega)
    linarith
  obtain ⟨p,q,t,hgcd,ht,hr,hs,hcost⟩ := cutoff_from_sample P.A P.B hrs
    (lower_planar P) hgap hm
  have heq : linearInput P.A P.B r s = fun i => t*(ints P p q i : ℝ) := by
    funext i
    simp only [hr,hs,linearInput,ints,Int.cast_add,Int.cast_mul]
    ring
  have hpos (i : Fin 4) : 0 < ints P p q i := by
    have h := ha i
    rw [heq] at h
    exact_mod_cast pos_of_mul_pos_right h ht.le
  have hpeak : peak (fun i => (ints P p q i : ℝ)) ≤ 12/5 := by
    rwa [heq,peak_scale _ ht.ne'] at hm
  have hbound : squares p q * gap P ≤ 5000000 * intEnergy P := by
    rw [← energy_eq P] at hcost
    unfold squares gap
    exact_mod_cast (show ((p:ℝ)^2 + (q:ℝ)^2)*((sampleValue P:ℝ)-2400000) ≤
      5000000*(intEnergy P:ℝ) by linarith only [hcost])
  have hlim : squares p q ≤ (P.limit:ℤ) := by
    by_contra! hh
    have hle : (P.limit:ℤ)+1 ≤ squares p q := by omega
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hle hg.le)) (hbound.trans_lt hl)
  obtain ⟨hp1,hp2⟩ := coord_bounds hlim hb
  have hlim' : squares q p ≤ (P.limit:ℤ) := by simpa [squares,add_comm] using hlim
  obtain ⟨hq1,hq2⟩ := coord_bounds hlim' hb
  let i := (p+P.rad).toNat
  let j := (q+P.rad).toNat
  have hi : i < 2*P.rad+1 := by dsimp [i]; omega
  have hj : j < 2*P.rad+1 := by dsimp [j]; omega
  have ei : (i:ℤ)-P.rad=p := by dsimp [i]; omega
  have ej : (j:ℤ)-P.rad=q := by dsimp [j]; omega
  have hc := List.all_eq_true.mp (hrow i hi) j (List.mem_range.mpr hj)
  change cellOK P i j = true at hc
  simp only [cellOK,ei,ej,if_neg (not_lt.mpr hlim)] at hc
  simp [hpos,hgcd] at hc
  let k := code P i j
  change tokenValid (ints P p q) k = true at hc
  unfold tokenValid at hc
  split at hc
  · have htst := of_decide_eq_true hc
    have hreal : (2400000:ℝ) < fourSum (fun i => Dyadic.lower (ints P p q i*k)) := by exact_mod_cast htst
    have hbnd := (lower_circle (ints P p q) k).trans hpeak
    linarith
  · let f := permAt (k-1024)
    let e := Equiv.ofBijective f (permAt_bij _)
    change decide (∀ i : Fin 4, ints P p q (f i) = ints P p q (f 0)*target i) = true at hc
    have hh := of_decide_eq_true hc
    have he (i : Fin 4) : ints P p q (e i) = ints P p q (e 0)*target i :=
      hh i
    refine ⟨e,t*(ints P p q (e 0):ℝ),mul_pos ht (by exact_mod_cast hpos (e 0)),?_⟩
    funext i
    simp only [Function.comp_apply,heq, he i, Int.cast_mul,mul_assoc]

end
end SinSum.FourScreen
