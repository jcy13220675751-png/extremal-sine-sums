import SinSum.NormalizedBranch
import SinSum.RedundantCuts

/-! The sign/singular branch for the original integer-column node, in arbitrary coordinates. -/
open scoped BigOperators
noncomputable section
namespace SinSum.Elimination

def tilt {d : ℕ} (v : Fin d → ℤ) (q : Fin (d+1) → UnitAddCircle) :
    Fin d → UnitAddCircle := fun i => v i • q 0 + q i.succ

theorem wave_tilt {n d : ℕ} (B : IMat n d) (v : Fin d → ℤ) (p : Fin n → ℕ)
    (hp : ∀ j, (p j:ℤ)=∑ i,B j i*v i) (q : Fin (d+1) → UnitAddCircle) :
    torusWave (adaptedMatrix p B) q = torusWave B (tilt v q) := by
  change (∑ j, (complexPhase (∑ i, adaptedMatrix p B j i • q i)).im) =
    ∑ j, (complexPhase (∑ i, B j i • tilt v q i)).im
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  rw [Fin.sum_univ_succ]
  simp [adaptedMatrix,tilt,smul_add,Finset.sum_add_distrib,hp,Finset.sum_smul,mul_smul]

/-- The maximizing-level decision branch in arbitrary dimension and arbitrary
reference coordinates. If an admissible reference circle avoids the torsion
maximizers, either a finite list of proper rational hyperplanes captures all
circles failing to hit the level, or an admissible integer circle is strictly below it. -/
theorem reference_branch {n d : ℕ} (hd : 0<d) {K : Type*} [Field K] [CharZero K]
    (φ : K →+* ℝ) (B : IMat n d) (v : Fin d → ℤ)
    (hv : ∀ j, 0 < ∑ i, B j i*v i) {c : K} (hc : c≠0)
    (hmax : ∀ θ,torusWave B θ≤φ c)
    (href : ∀ t : UnitAddCircle, (∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) →
      torusWave B (fun i => v i • t) ≠ φ c) :
    cutHits (torusWave B) (φ c) ∨ improves B (φ c) := by
  cases d with
  | zero => omega
  | succ d =>
    let p (j : Fin n) := (∑ i, B j i*v i).toNat
    have hpos (j) : 0<p j := by dsimp [p]; have := hv j; omega
    have hp (j) : (p j:ℤ)=∑ i,B j i*v i := Int.toNat_of_nonneg (hv j).le
    have hw := wave_tilt B v p hp
    have hh (q) : torusWave (adaptedMatrix p B) q ≤ φ c := (hw q).trans_le (hmax _)
    have havoid (t) (ht : ∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) :
        torusWave (adaptedMatrix p B) (Fin.cons t (fun _ => 0)) ≠ φ c := by
      have eq : tilt v (Fin.cons t (fun _ => 0)) = fun i => v i • t := by
        funext i; simp [tilt]
      rw [hw,eq]; exact href t ht
    rcases normalized_reference_branch φ p hpos B hc hh havoid with hcut|himp
    · left
      obtain ⟨S,hS,hcut⟩ := hcut
      obtain ⟨U,hU,hlift⟩ := redundant_cuts v S hS
      refine ⟨U,hU,fun u hu => ?_⟩
      obtain ⟨s,hs⟩ := hlift u hu
      let l := Fin.cons (α := fun _ => ℝ) s (u-s • (fun i => (v i:ℝ)))
      obtain ⟨t,ht⟩ := hcut l hs
      rw [hw] at ht
      refine ⟨t,?_⟩
      convert ht using 2
      funext i
      change (((u i*t:ℝ):UnitAddCircle)) =
        v i • ((s*t:ℝ):UnitAddCircle) + ((((u i-s*(v i:ℝ))*t:ℝ):UnitAddCircle))
      rw [← AddCircle.coe_zsmul,← AddCircle.coe_add,zsmul_eq_mul]
      congr 1; ring
    · right
      obtain ⟨w,hpos,b,hb,hwave⟩ := himp
      let a (i : Fin (d+1)) := v i*w 0+w i.succ
      refine ⟨a,?_,b,hb,?_⟩
      · intro j
        have hh := hpos j
        rw [Fin.sum_univ_succ] at hh
        simpa only [a,adaptedMatrix,Fin.cons_zero,Fin.cons_succ,hp,mul_add,Finset.sum_add_distrib,
          Finset.sum_mul,mul_assoc] using hh
      · intro t
        have hh := hwave t
        rw [hw] at hh
        simpa only [tilt,a,add_zsmul,mul_smul] using hh

/-- The maximizing-level decision branch in arbitrary dimension and arbitrary
reference coordinates. If an admissible reference circle avoids the torsion
maximizers, either a finite list of proper rational hyperplanes captures all
circles failing to hit the level, or an admissible integer circle is strictly below it. -/
theorem reference_radical_cases {n d : ℕ} (hd : 0<d) {K : Type*} [Field K] [CharZero K]
    (φ : K →+* ℝ) (B : IMat n d) (v : Fin d → ℤ)
    (hv : ∀ j, 0 < ∑ i, B j i*v i) {c : K} (hc : c≠0)
    (hmax : ∀ θ,torusWave B θ≤φ c)
    (href : ∀ t : UnitAddCircle, (∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) →
      torusWave B (fun i => v i • t) ≠ φ c) :
    SignedRadical φ (adaptedMatrix (fun j => (∑ i, B j i*v i).toNat) B) c ∨ improves B (φ c) := by
  cases d with
  | zero => omega
  | succ d =>
    let p (j : Fin n) := (∑ i, B j i*v i).toNat
    have hpos (j) : 0<p j := by dsimp [p]; have := hv j; omega
    have hp (j) : (p j:ℤ)=∑ i,B j i*v i := Int.toNat_of_nonneg (hv j).le
    have hw := wave_tilt B v p hp
    have hh (q) : torusWave (adaptedMatrix p B) q ≤ φ c := (hw q).trans_le (hmax _)
    have havoid (t) (ht : ∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) :
        torusWave (adaptedMatrix p B) (Fin.cons t (fun _ => 0)) ≠ φ c := by
      have eq : tilt v (Fin.cons t (fun _ => 0)) = fun i => v i • t := by
        funext i; simp [tilt]
      rw [hw,eq]; exact href t ht
    rcases normalized_radical_cases φ p hpos B hc hh havoid with hs|himp
    · exact Or.inl hs
    · right
      obtain ⟨w,hpos,b,hb,hwave⟩ := himp
      let a (i : Fin (d+1)) := v i*w 0+w i.succ
      refine ⟨a,?_,b,hb,?_⟩
      · intro j
        have hh := hpos j
        rw [Fin.sum_univ_succ] at hh
        simpa only [a,adaptedMatrix,Fin.cons_zero,Fin.cons_succ,hp,mul_add,Finset.sum_add_distrib,
          Finset.sum_mul,mul_assoc] using hh
      · intro t
        have hh := hwave t
        rw [hw] at hh
        simpa only [tilt,a,add_zsmul,mul_smul] using hh

end SinSum.Elimination
