module

public import SinSum.RootBisection
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Executable signs of rational coefficient polynomials at a chosen real algebraic root. -/
open scoped BigOperators
namespace SinSum.OrderedRoot

def bound (l u : ℚ) : ℚ := max |l| |u|

def lipschitz {m : ℕ} (a : Fin m→ℚ) (l u : ℚ) : ℚ :=
  ∑ i, |a i| * i.val*(bound l u)^(i.val-1)

private theorem abs_le_bound {l u : ℚ} {y : ℝ} (hl : (l:ℝ)≤y) (hu : y≤(u:ℝ)) :
    |y| ≤ (bound l u:ℝ) := by
  simp only [bound,Rat.cast_max,Rat.cast_abs]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (le_max_left |(l:ℝ)| |(u:ℝ)|)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (le_max_right |(l:ℝ)| |(u:ℝ)|)
  exact abs_le.mpr ⟨h₁.trans hl,hu.trans h₄⟩

private theorem value_error {m : ℕ} (a : Fin m→ℚ) {l u : ℚ} {x y : ℝ}
    (hx : |x| ≤ (bound l u:ℝ)) (hy : |y| ≤ (bound l u:ℝ)) :
    |value a x-value a y| ≤ (lipschitz a l u:ℝ)*|x-y| := by
  simp only [value,lipschitz,← Finset.sum_sub_distrib,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_pow,Rat.cast_abs,Finset.sum_mul,← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  calc
    _ ≤ |(a i:ℝ)| * (|x-y| * i.val*(max |x| |y|)^(i.val-1)) :=
      mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le ..) (abs_nonneg _)
    _ ≤ |(a i:ℝ)| * (|x-y| * i.val*(bound l u:ℝ)^(i.val-1)) := by
      gcongr
      exact max_le hx hy
    _ = _ := by ring

def radius {d m : ℕ} (g : Fin (d+1)→ℚ) (a : Fin m→ℚ) (l u : ℚ) (k : ℕ) : ℚ :=
  lipschitz a l u * ((box g l u k).2-(box g l u k).1)

private theorem enclosed {d m : ℕ} (g : Fin (d+1)→ℚ) (a : Fin m→ℚ) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) (k : ℕ) :
    |((value a (box g l u k).1:ℚ):ℝ)-value a x| ≤ (radius g a l u k:ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := box_bounds g l u x cert k
  rw [value_cast,radius,Rat.cast_mul,Rat.cast_sub]
  apply (value_error a (abs_le_bound h₁ ((h₂.trans h₃).trans h₄))
    (abs_le_bound (h₁.trans h₂) (h₃.trans h₄))).trans
  apply mul_le_mul_of_nonneg_left
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
    linarith
  · change (0:ℝ)≤(lipschitz a l u:ℝ)
    exact_mod_cast (show (0:ℚ)≤lipschitz a l u by
      unfold lipschitz bound
      positivity)

open Filter Topology
private theorem radius_tendsto {d m : ℕ} (g : Fin (d+1)→ℚ) (a : Fin m→ℚ) (l u : ℚ) :
    Tendsto (fun k => (radius g a l u k:ℝ)) atTop (𝓝 0) := by
  have h (k : ℕ) : (radius g a l u k:ℝ) =
      ((lipschitz a l u:ℝ)*((u:ℝ)-(l:ℝ))) * ((2:ℝ)⁻¹)^k := by
    simp only [radius,box_width,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
      Rat.cast_ofNat,inv_pow]
    ring
  simp_rw [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤2⁻¹ by norm_num)
    (show (2:ℝ)⁻¹<1 by norm_num)).const_mul ((lipschitz a l u:ℝ)*((u:ℝ)-(l:ℝ)))

/-- A rational precision test. A separated interval has the sign of its center. -/
def separated {d m : ℕ} (g : Fin (d+1)→ℚ) (a : Fin m→ℚ) (l u : ℚ) (k : ℕ) : Bool :=
  decide (radius g a l u k < |value a (box g l u k).1|)

theorem sign_search_terminates {d : ℕ} (g a : Fin (d+1)→ℚ) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) (ha : a≠0) : ∃ k, separated g a l u k=true := by
  have hv : value a x≠0 := mt (value_eq_zero_iff x cert.degree a).1 ha
  obtain ⟨k,hk⟩ := ((tendsto_order.mp (radius_tendsto g a l u)).2 (|value a x|/3)
    (div_pos (abs_pos.mpr hv) (by norm_num))).exists
  have e := enclosed g a l u x cert k
  let q : ℝ := ((value a (box g l u k).1:ℚ):ℝ)
  have ht : |value a x| ≤ |q-value a x|+|q| := by
    calc
      _ ≤ |q|+|q-value a x| := by simpa only [sub_sub_cancel] using (abs_sub q (q-value a x))
      _ = _ := add_comm _ _
  refine ⟨k,decide_eq_true (by exact_mod_cast (show
    (radius g a l u k:ℝ) < |((value a (box g l u k).1:ℚ):ℝ)| by
      dsimp [q] at ht
      linarith [abs_nonneg (value a x)]))⟩

/-- Sign of an arbitrary rational power-basis vector, with only rational arithmetic at runtime. -/
def vectorSign {d : ℕ} (g a : Fin (d+1)→ℚ) (l u : ℚ)
    (certificate : ∃ x, RootCertificate g l u x) : Ordering :=
  if h : a=0 then .eq else
    let k := Nat.find (show ∃ k, separated g a l u k=true from
      certificate.elim fun x cert => sign_search_terminates g a l u x cert h)
    if value a (box g l u k).1<0 then .lt else .gt

theorem vectorSign_spec {d : ℕ} (g a : Fin (d+1)→ℚ) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) : vectorSign g a l u ⟨x,cert⟩ = compare (value a x) 0 := by
  unfold vectorSign
  split
  · rename_i h
    rw [h]
    simp [value]
  · rename_i h
    let k := Nat.find (sign_search_terminates g a l u x cert h)
    have sep : separated g a l u k=true := Nat.find_spec (sign_search_terminates g a l u x cert h)
    have hs : (radius g a l u k:ℝ) < |((value a (box g l u k).1:ℚ):ℝ)| := by
      have hr : radius g a l u k < |value a (box g l u k).1| := of_decide_eq_true sep
      exact_mod_cast hr
    have he := abs_le.mp (enclosed g a l u x cert k)
    change (if value a (box g l u k).1<0 then Ordering.lt else .gt)=_
    split
    · rename_i ht
      have hneg : ((value a (box g l u k).1:ℚ):ℝ)<0 := by exact_mod_cast ht
      rw [abs_of_neg hneg] at hs
      exact (compare_lt_iff_lt.mpr (by linarith)).symm
    · rename_i ht
      have hpos : 0≤((value a (box g l u k).1:ℚ):ℝ) := by exact_mod_cast le_of_not_gt ht
      rw [abs_of_nonneg hpos] at hs
      exact (compare_gt_iff_gt.mpr (by linarith)).symm

/-- Sign of a polynomial in ascending coefficient order at the selected real algebraic root. -/
def polynomialSign {d : ℕ} (g : Fin (d+1)→ℚ) (l u : ℚ)
    (certificate : ∃ x, RootCertificate g l u x) (coefficients : List ℚ) : Ordering :=
  vectorSign g (reduce g coefficients) l u certificate

theorem polynomialSign_spec {d : ℕ} (g : Fin (d+1)→ℚ) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) (coefficients : List ℚ) :
    polynomialSign g l u ⟨x,cert⟩ coefficients = compare (horner x coefficients) 0 := by
  rw [polynomialSign,vectorSign_spec g _ l u x cert,value_reduce g x cert.root]

end SinSum.OrderedRoot
