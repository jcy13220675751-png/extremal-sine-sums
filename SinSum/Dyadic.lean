module

public import SinSum.DyadicTaylor
public import SinSum.DyadicTable

@[expose] public section

namespace SinSum.Dyadic
open Set
set_option maxRecDepth 1000
set_option maxHeartbeats 140000

/-- Check all blocks before specializing the predicate to the large lookup table. -/
private theorem join_blocks (P : ℕ → Bool)
    (h0 : ((List.range 64).all fun k => P (0+k)) = true)
    (h1 : ((List.range 64).all fun k => P (64+k)) = true)
    (h2 : ((List.range 64).all fun k => P (128+k)) = true)
    (h3 : ((List.range 64).all fun k => P (192+k)) = true)
    (h4 : ((List.range 64).all fun k => P (256+k)) = true)
    (h5 : ((List.range 64).all fun k => P (320+k)) = true)
    (h6 : ((List.range 64).all fun k => P (384+k)) = true)
    (h7 : ((List.range 64).all fun k => P (448+k)) = true)
    (h8 : ((List.range 64).all fun k => P (512+k)) = true)
    (h9 : ((List.range 64).all fun k => P (576+k)) = true)
    (h10 : ((List.range 64).all fun k => P (640+k)) = true)
    (h11 : ((List.range 64).all fun k => P (704+k)) = true)
    (h12 : ((List.range 64).all fun k => P (768+k)) = true)
    (h13 : ((List.range 64).all fun k => P (832+k)) = true)
    (h14 : ((List.range 64).all fun k => P (896+k)) = true)
    (h15 : ((List.range 64).all fun k => P (960+k)) = true)
    (j : Fin 1024) : P j = true := by
  let k := j.val % 64
  have hk : k ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hd : j.val / 64 < 16 := by omega
  interval_cases h : j.val / 64
  · exact (show j.val = 0+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h0 k hk)
  · exact (show j.val = 64+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h1 k hk)
  · exact (show j.val = 128+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h2 k hk)
  · exact (show j.val = 192+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h3 k hk)
  · exact (show j.val = 256+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h4 k hk)
  · exact (show j.val = 320+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h5 k hk)
  · exact (show j.val = 384+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h6 k hk)
  · exact (show j.val = 448+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h7 k hk)
  · exact (show j.val = 512+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h8 k hk)
  · exact (show j.val = 576+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h9 k hk)
  · exact (show j.val = 640+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h10 k hk)
  · exact (show j.val = 704+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h11 k hk)
  · exact (show j.val = 768+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h12 k hk)
  · exact (show j.val = 832+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h13 k hk)
  · exact (show j.val = 896+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h14 k hk)
  · exact (show j.val = 960+k by dsimp [k]; omega) ▸ (List.all_eq_true.mp h15 k hk)

private theorem verified (j : Fin 1024) : tableOK j = true :=
  join_blocks tableOK verified0 verified1 verified2 verified3 verified4 verified5 verified6 verified7 verified8 verified9 verified10 verified11 verified12 verified13 verified14 verified15 j

private theorem lower_ratio (a n d : ℤ) (hd : 0 < d)
    (h : decide (10 * a * d ≤ 10000000 * n - d) = true) :
    (a:ℝ)/1000000 ≤ (n:ℝ)/(d:ℝ)-1/10000000 := by
  have h := of_decide_eq_true h
  have hreal : 10 * (a:ℝ) * (d:ℝ) ≤ 10000000 * (n:ℝ) - (d:ℝ) := by exact_mod_cast h
  have hden : (0:ℝ) < d := by exact_mod_cast hd
  field_simp [hden.ne']
  linarith

private theorem den_pos : 0 < den := by decide +kernel

private theorem checked_index (i : ℕ) (hi : i < 1024) : tableOK i = true :=
  verified ⟨i, hi⟩

private def makeTable (F N : ℕ → ℤ) (d : ℤ) (i : ℕ) : Bool :=
  decide (10 * F i * d ≤ 10000000 * N i - d)

private def rationalTable : ℕ → Bool := makeTable (fun i => data[i]!) (fun i => num i) den

private theorem bound_of_tests (F N : ℕ → ℤ) (d : ℤ) (hd : 0 < d)
    (ok : ∀ i : ℕ, i < 1024 → makeTable F N d i = true)
    (rate : ∀ i : ℕ, i < 1024 →
       (N i:ℝ)/(d:ℝ)-1/10000000 ≤ Real.sin (2*Real.pi*((i:ℤ):ℝ)/1024)) :
    ∀ i : ℕ, i < 1024 → (F i : ℝ)/1000000 ≤ Real.sin (2*Real.pi*((i:ℤ):ℝ)/1024) :=
  fun i hi => (lower_ratio (F i) (N i) d hd (ok i hi)).trans (rate i hi)

private theorem table_eq : tableOK = rationalTable := rfl

private theorem checked_table : ∀ i, i < 1024 → rationalTable i = true :=
  Eq.mp (congrArg (fun F : ℕ → Bool => ∀ i, i < 1024 → F i = true) table_eq) checked_index

private theorem natural_bound :
    ∀ i : ℕ, i < 1024 → (data[i]! : ℝ)/1000000 ≤ Real.sin (2*Real.pi*((i:ℤ):ℝ)/1024) :=
  bound_of_tests (fun i => data[i]!) (fun i => num i) den den_pos checked_table
    (fun i hi => taylor_lower (Int.natCast_nonneg i) (by exact_mod_cast hi))

private theorem phase_mod (j : ℤ) :
    Real.sin (2*Real.pi*(((j%1024).toNat:ℤ):ℝ)/1024) =
    Real.sin (2*Real.pi*(j:ℝ)/1024) := by
  let z := j % 1024
  have hz : 0 ≤ z := Int.emod_nonneg _ (by decide)
  have he : (↑z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  have hangle : 2*Real.pi*(j:ℝ)/1024 = 2*Real.pi*z/1024 + (j/1024:ℤ)*(2*Real.pi) := by
    have eu : (z:ℝ) + 1024*((j/1024:ℤ):ℝ) = (j:ℝ) := by exact_mod_cast Int.emod_add_mul_ediv j 1024
    linear_combination (Real.pi/512)*eu.symm
  rw [he, hangle, Real.sin_add_int_mul_two_pi]

/-- Certified sine lower bound in millionths on the 1024th roots of unity. -/
theorem lower_le (j : ℤ) : (lower j : ℝ)/1000000 ≤ Real.sin (2*Real.pi*(j:ℝ)/1024) := by
  have hin : (j%1024).toNat < 1024 := by omega
  exact (natural_bound _ hin).trans_eq (phase_mod j)

end SinSum.Dyadic
