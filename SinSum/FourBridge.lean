module

public import SinSum.FourCutoff
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

@[expose] public section

noncomputable section
namespace SinSum.FourCutoff

def linearInput {n : ℕ} (A B : Fin n → ℤ) (r s : ℝ) : Fin n → ℝ :=
  fun i => r*A i + s*B i

/-- Every torus sample is bounded by the line peak when the two coefficients
    have irrational ratio. This applies to every finite integer plane basis. -/
theorem irrational_planar_le {n : ℕ} (A B : Fin n → ℤ) {r s : ℝ} (hs : s ≠ 0)
    (hirr : Irrational (r/s)) (u v : ℝ) :
    planar A B u v ≤ peak (linearInput A B r s) := by
  let z := r/s
  let m := peak (linearInput A B r s)
  by_contra! hbad
  have hd : Dense (AddSubgroup.closure ({z,1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa [z] using hirr)
  let U : Set ℝ := {w | m < planar A B (2*Real.pi*w + z*v) v}
  have hop : IsOpen U := by
    apply isOpen_lt continuous_const
    unfold planar
    fun_prop
  have hu : U.Nonempty := by
    refine ⟨(u-z*v)/(2*Real.pi), ?_⟩
    change m < planar A B _ v
    have he : 2*Real.pi*((u-z*v)/(2*Real.pi))+z*v = u := by field_simp; ring
    rwa [he]
  obtain ⟨w, hw, hval⟩ := hd.exists_mem_open hop hu
  obtain ⟨k,l,he⟩ := AddSubgroup.mem_closure_pair.mp hw
  simp only [zsmul_eq_mul, mul_one] at he
  let x := (v + (k:ℝ)*(2*Real.pi))/s
  have ea : 2*Real.pi*w + z*v = r*x + (l:ℝ)*(2*Real.pi) := by
    rw [← he]; dsimp [x,z]; ring
  have eb : v = s*x - (k:ℝ)*(2*Real.pi) := by dsimp [x]; field_simp [hs]; ring
  have es : planar A B (2*Real.pi*w+z*v) v = wave (linearInput A B r s) x := by
    unfold planar wave
    apply Finset.sum_congr rfl
    intro i _
    have ef : (A i:ℝ)*(2*Real.pi*w+z*v)+(B i:ℝ)*v =
        linearInput A B r s i*x + ((A i*l - B i*k : ℤ):ℝ)*(2*Real.pi) := by
      unfold linearInput; push_cast
      linear_combination (A i:ℝ)*ea + (B i:ℝ)*eb
    rw [ef, Real.sin_add_int_mul_two_pi]
  change m < planar A B (2*Real.pi*w+z*v) v at hval
  rw [es] at hval
  exact (wave_le_peak _ _).not_gt hval

private theorem rational_direction {r s : ℝ} (hs : s ≠ 0) (hirr : ¬ Irrational (r/s)) :
    ∃ (p q : ℤ) (t : ℝ), p.gcd q = 1 ∧ 0 < t ∧ r = t*p ∧ s = t*q := by
  obtain ⟨f, hf⟩ : ∃ f : ℚ, (f:ℝ)=r/s := Classical.not_not.mp hirr
  have hd : (0:ℝ) < f.den := by exact_mod_cast f.pos
  rw [Rat.cast_def] at hf
  have hp := (div_eq_div_iff hd.ne' hs).1 hf
  have hg : f.num.gcd (f.den:ℤ) = 1 := by
    change f.num.natAbs.gcd (f.den:ℤ).natAbs = 1
    simpa using f.reduced
  by_cases hpos : 0 < s
  · refine ⟨f.num,f.den,s/f.den,hg,div_pos hpos hd,?_,?_⟩
    · field_simp; linarith
    · push_cast; field_simp
  · have hneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hs
    refine ⟨-f.num,-(f.den:ℤ),-s/f.den,by simpa using hg,div_pos (neg_pos.mpr hneg) hd,?_,?_⟩
    · push_cast; field_simp; linarith
    · push_cast; field_simp

/-- A plane containing a strictly positive frequency tuple contains either
    its primitive rational circle, up to positive scaling, or the whole
    torus as far as peak lower bounds are concerned. -/
theorem primitive_or_full {n : ℕ} (A B : Fin n → ℤ) {r s : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0) :
    (∃ (p q : ℤ) (t : ℝ), p.gcd q = 1 ∧ 0 < t ∧ r = t*p ∧ s = t*q) ∨
    (∀ u v : ℝ, planar A B u v ≤ peak (linearInput A B r s)) := by
  by_cases hs : s = 0
  · subst s
    have hr : r ≠ 0 := hrs.resolve_right (not_not_intro rfl)
    left
    rcases lt_or_gt_of_ne hr with h | h
    · exact ⟨-1,0,-r,by decide,neg_pos.mpr h,by simp,by simp⟩
    · exact ⟨1,0,r,by decide,h,by simp,by simp⟩
  · by_cases hi : Irrational (r/s)
    · exact .inr (irrational_planar_le A B hs hi)
    · exact .inl (rational_direction hs hi)

/-- Interface between a certified planar sample and finite enumeration.
    Only a real basis for the candidate plane is required. -/
theorem cutoff_from_sample {n : ℕ} (A B : Fin n → ℤ) {r s u v L C : ℝ}
    (hrs : r ≠ 0 ∨ s ≠ 0) (hL : L ≤ planar A B u v) (hgap : C < L)
    (hsmall : peak (linearInput A B r s) ≤ C) :
    ∃ (p q : ℤ) (t : ℝ), p.gcd q = 1 ∧ 0 < t ∧ r = t*p ∧ s = t*q ∧
      ((p:ℝ)^2+(q:ℝ)^2)*(L-C) ≤ 5*energy A B := by
  rcases primitive_or_full A B hrs with ⟨p,q,t,hg,ht,er,es⟩ | hfull
  · have ee : linearInput A B r s = fun i => t*circle A B p q i := by
      funext i; simp only [linearInput, circle, er, es]; ring
    rw [ee, peak_scale _ ht.ne'] at hsmall
    have hd : 0 < (p:ℝ)^2+(q:ℝ)^2 := by
      by_contra! hz
      have hp : (p:ℝ) = 0 := by nlinarith [sq_nonneg (p:ℝ),sq_nonneg (q:ℝ)]
      have hq : (q:ℝ) = 0 := by nlinarith [sq_nonneg (p:ℝ),sq_nonneg (q:ℝ)]
      have hp' : p = 0 := by exact_mod_cast hp
      have hq' : q = 0 := by exact_mod_cast hq
      simp [hp',hq'] at hg
    refine ⟨p,q,t,hg,ht,er,es,?_⟩
    have eh := planar_circle_cutoff A B p q hg hd u v
    calc
      _ ≤ ((p:ℝ)^2+(q:ℝ)^2) * (planar A B u v - peak (circle A B p q)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hL hsmall) hd.le
      _ ≤ _ := by rwa [mul_comm]
  · exact False.elim (hgap.not_ge ((hL.trans (hfull u v)).trans hsmall))

end SinSum.FourCutoff
