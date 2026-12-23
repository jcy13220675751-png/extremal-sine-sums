import SinSum.FiberClearing
import SinSum.FourierAverages

/-! A translated positive-frequency line cannot lie in a nonzero sine level. -/
noncomputable section
open scoped BigOperators Matrix
namespace SinSum.Fiber

open ThreeMoments in
private theorem constant_sum_zero {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0)
    (a : Fin n → ℂ) (c : ℝ) (h : ∀ t : ℝ, ∑ i, (a i * character (v i) t).im = c) : c = 0 := by
  classical
  let us := List.ofFn v
  have avg (xs : List ℝ) : (∑ i, a i * sample xs (character (v i))).im = (xs.length:ℝ)*c := by
    induction xs with
    | nil => simp [sample]
    | cons x xs ih =>
      have hs (i) : sample (x::xs) (character (v i)) = character (v i) x + sample xs (character (v i)) := rfl
      simp_rw [hs, mul_add]
      rw [Finset.sum_add_distrib, Complex.add_im, ih, Complex.im_sum, h]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  have hpos (l : List ℝ) : 0 < (nodes l).length := by
    induction l with
    | nil => simp [nodes]
    | cons x l ih => by_cases hz : x=0 <;> simp [nodes,hz,ih]
  have killed (i) : sample (nodes us) (character (v i)) = 0 :=
    sample_nodes us (by simp [us]) (hv i)
  have hz := avg (nodes us)
  simp only [killed, mul_zero, Finset.sum_const_zero, Complex.zero_im] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by exact_mod_cast (hpos us).ne')

open ThreeMoments in
/-- Translation acts by arbitrary complex phases on every character. A constant
value along a line with all nonzero frequencies must equal its zero constant term. -/
theorem constant_on_translate_eq_zero {n d : ℕ} (B : IMat n d) (v : Fin d → ℝ)
    (hv : ∀ i, realize B v i ≠ 0) (x : UnitAddTorus (Fin d)) (c : ℝ)
    (h : ∀ t : ℝ, torusWave B (x + modOne (t • v)) = c) : c = 0 := by
  let u (i : Fin n) := (2*Real.pi) * realize B v i
  let a (i : Fin n) : ℂ := (AddCircle.toCircle (torusMap B x i) : Circle)
  apply constant_sum_zero u (fun i => mul_ne_zero (by positivity) (hv i)) a c
  intro t
  rw [← h t]
  change _ = ∑ i, ((AddCircle.toCircle (torusMap B (x+modOne (t • v)) i) : Circle) : ℂ).im
  apply Finset.sum_congr rfl
  intro i _
  have hrow : torusMap B (x+modOne (t • v)) i =
      (torusMap B x i) + ((t * realize B v i:ℝ) : UnitAddCircle) := by
    have h1 : torusMap B (x+modOne (t • v)) i =
        torusMap B x i + torusMap B (modOne (t • v)) i := by
      simp [torusMap,smul_add,Finset.sum_add_distrib]
    have ht : realize B (t • v) = t • realize B v := Matrix.mulVec_smul _ _ _
    rw [h1,torusMap_lift,ht]
    rfl
  rw [hrow,AddCircle.toCircle_add,Submonoid.coe_mul,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  congr 2
  unfold character u
  push_cast
  ring_nf

/-- An entire torus fiber at a nonzero level has no admissible vector in the
kernel of its character matrix, provided the fiber is inhabited. -/
theorem nonzero_image_of_constant_fiber {n d m : ℕ} (B : IMat n d) (D : IMat m d)
    (v : Fin d → ℤ) (hv : ∀ i, (B *ᵥ v) i ≠ 0)
    (x : UnitAddTorus (Fin d)) {c : ℝ} (hc : c ≠ 0)
    (hf : ∀ y, torusMap D y = torusMap D x → torusWave B y = c) : D *ᵥ v ≠ 0 := by
  intro hk
  let w (i : Fin d) : ℝ := v i
  have castRow {s : ℕ} (E : IMat s d) (i : Fin s) : realize E w i = ((E *ᵥ v) i : ℝ) := by
    simp [realize,Matrix.mulVec,dotProduct,Matrix.map_apply,w]
  apply hc (constant_on_translate_eq_zero B w (fun i => by rw [castRow]; exact_mod_cast hv i) x c ?_)
  intro t
  apply hf
  funext i
  change (∑ j, D i j • (x j + modOne (t • w) j)) = _
  simp only [smul_add,Finset.sum_add_distrib]
  change torusMap D x i + torusMap D (modOne (t • w)) i = torusMap D x i
  rw [torusMap_lift]
  have ht : realize D (t • w) = t • realize D w := Matrix.mulVec_smul _ _ _
  simp [ht,modOne,castRow,hk]

end SinSum.Fiber
