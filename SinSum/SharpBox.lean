module

public import SinSum.ConeVertex
public import SinSum.DeterminantBox
public import SinSum.RelationBox

@[expose] public section

/-! A sharp height for representatives of every realizable short-relation pattern. -/
noncomputable section
open Matrix
open scoped BigOperators Matrix

namespace SinSum.Moments

def realDot {n : ℕ} (h : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  (fun i => (h i : ℝ)) ⬝ᵥ x

private theorem cast_dot {n : ℕ} (h : Fin n → ℤ) (a : Fin n → ℕ) :
    (relationDot h a : ℝ) = realDot h (fun i => (a i:ℝ)) := by
  simp [relationDot,realDot,dotProduct]

private theorem int_cramer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℝ) (hx : ∀ i, realDot (A i) x = b i) (j : Fin n) :
    ((A.cramer b j : ℤ) : ℝ) = (A.det : ℝ) * x j := by
  let B := A.map (fun z : ℤ => (z:ℝ))
  have hb (k : Fin n) : (b k : ℝ) = ∑ i, (x i) • B k i := by
    rw [← hx k]
    simp [realDot,dotProduct,B,mul_comm]
  have he : (A.updateCol j b).map (fun z : ℤ => (z:ℝ)) =
      B.updateCol j (fun k => ∑ i, x i • B k i) := by
    ext k l
    by_cases h : l = j
    · subst l; simp [hb]
    · simp [Matrix.updateCol_ne h,B]
  rw [Matrix.cramer_apply, Int.cast_det, he, Matrix.det_updateCol_sum, Int.cast_det,smul_eq_mul,mul_comm]

/-- Integer feasibility for a normalized chamber. Every right-hand side is 0 or 1.
Clearing Cramer's denominators gives the bound n R^(n−1). -/
private theorem bounded_point {n : ℕ} {ι : Type} [Fintype ι] (C : ι → Fin n → ℤ)
    (q : ι → ℤ) (R : ℕ) (hC : ∀ j, ∑ i, |C j i| ≤ R) (hq : ∀ j, q j = 0 ∨ q j = 1)
    (coord : ∀ i, ∃ j, C j = Pi.single i 1 ∧ q j = 1)
    (h0 : ∃ x, ∀ j, (q j:ℝ) ≤ realDot (C j) x) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i ∧ b i ≤ n*R^(n-1)) ∧
      ∀ j, q j ≤ relationDot (C j) b := by
  classical
  let D (j : ι) (i : Fin n) := (C j i : ℝ)
  have hc (i : Fin n) : ∃ j, D j = Pi.single i 1 := by
    obtain ⟨j,hj,-⟩ := coord i
    refine ⟨j,?_⟩
    ext l
    by_cases h : i=l <;> simp [D,hj,Pi.single_apply,h]
  obtain ⟨x,rows,hx,ht,hdet⟩ := exists_vertex D (fun j => (q j:ℝ)) hc h0
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => C (rows i) j
  let b (i : Fin n) := (A.cramer (q ∘ rows) i).natAbs
  have hxpos (i : Fin n) : 1 ≤ x i := by
    obtain ⟨j,hj,hr⟩ := coord i
    have hm := hx j
    change (q j:ℝ) ≤ realDot (C j) x at hm
    simpa [hr,hj,realDot,Pi.single_apply,dotProduct,ite_mul] using hm
  have hDz : A.det ≠ 0 := by
    intro he
    apply hdet
    have hh : (A.det:ℝ) = 0 := by simp [he]
    rw [Int.cast_det] at hh
    exact hh
  have hD : (1:ℝ) ≤ |(A.det:ℝ)| := by
    have hh : (1:ℤ) ≤ |A.det| := by
      have := abs_pos.mpr hDz
      omega
    exact_mod_cast hh
  have hb (i : Fin n) : (b i:ℝ) = |(A.det:ℝ)| * x i := by
    have he := int_cramer A (q ∘ rows) x ht i
    change ((A.cramer (q ∘ rows) i).natAbs : ℝ) = _
    rw [Nat.cast_natAbs, Int.cast_abs, he, abs_mul, abs_of_nonneg (by linarith [hxpos i] : 0 ≤ x i)]
  refine ⟨b,fun i => ⟨?_,?_⟩,fun j => ?_⟩
  · have hh : (0:ℝ) < (b i:ℝ) := by rw [hb]; exact mul_pos (by linarith) (by linarith [hxpos i])
    exact_mod_cast hh
  · have hh := cramer_abs_le A R (fun j => hC (rows j)) (q ∘ rows)
        (fun j => by rcases hq (rows j) with he|he <;> simp [he]) i
    change (A.cramer (q ∘ rows) i).natAbs ≤ n*R^(n-1)
    exact_mod_cast (show ((A.cramer (q ∘ rows) i).natAbs : ℤ) ≤ ((n*R^(n-1):ℕ):ℤ) by
        simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow] using hh)
  · have he : (relationDot (C j) b:ℝ) = |(A.det:ℝ)| * realDot (C j) x := by
      simp only [cast_dot,realDot,dotProduct,Finset.mul_sum,hb]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hj := hx j
    change (q j:ℝ) ≤ realDot (C j) x at hj
    have hnon : 0 ≤ realDot (C j) x := by rcases hq j with eq|eq <;> rw [eq] at hj <;> norm_num at hj <;> linarith
    have hle : (q j:ℝ) ≤ (relationDot (C j) b:ℝ) := by
      rw [he]
      exact hj.trans (le_mul_of_one_le_left hnon hD)
    exact_mod_cast hle

/-- All realizable signs of integer forms of l¹-size at most R have a positive
integer representative of height at most n R^(n−1). -/
theorem short_form_compression {n R : ℕ} (hR : 0 < R) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i ∧ b i ≤ n*R^(n-1)) ∧
      ∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ R →
        (relationDot h a = 0 ↔ relationDot h b = 0) ∧
        (0 < relationDot h a ↔ 0 < relationDot h b) := by
  classical
  let coeff (u : Form n R) (i : Fin n) := (u i).val
  let J := {u : Form n R // (∑ i, |coeff u i|) ≤ R ∧ 0 ≤ relationDot (coeff u) a}
  let C (u : J) := coeff u.val
  let q (u : J) : ℤ := if relationDot (C u) a = 0 then 0 else 1
  have mk (h : Fin n → ℤ) (hb : (∑ i, |h i|) ≤ R) (hn : 0 ≤ relationDot h a) :
      ∃ j : J, C j = h := by
    let u : Form n R := fun i => ⟨h i, abs_le.mp ((Finset.single_le_sum
      (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i)).trans hb)⟩
    exact ⟨⟨u,hb,hn⟩,rfl⟩
  have hcoord (i : Fin n) : ∃ j : J, C j = Pi.single i 1 ∧ q j = 1 := by
    have hs : relationDot (Pi.single i 1) a = a i := by simp [relationDot,Pi.single_apply,ite_mul]
    have hbudget : (∑ j, |(Pi.single i (1:ℤ) : Fin n → ℤ) j|) ≤ R := by
      simpa [Pi.single_apply,apply_ite] using (show (1:ℤ) ≤ R by omega)
    obtain ⟨j,he⟩ := mk _ hbudget (by rw [hs]; positivity)
    exact ⟨j,he,by simp [q,he,hs,(ha i).ne']⟩
  obtain ⟨b,hb,hc⟩ := bounded_point C q R (fun j => j.property.1)
      (fun j => by simp only [q]; split <;> simp) hcoord
      ⟨fun i => (a i:ℝ),fun j => by
        rw [← cast_dot]
        have hj := j.property.2
        change 0 ≤ relationDot (C j) a at hj
        simp only [q]
        split <;> rename_i h
        · simp [h]
        · exact_mod_cast (show (1:ℤ) ≤ relationDot (C j) a by omega)⟩
  refine ⟨b,hb,fun h hsize => ?_⟩
  have hnon (h : Fin n → ℤ) (hs : ∑ i, |h i| ≤ R) (hp : 0 ≤ relationDot h a) :
      0 ≤ relationDot h b ∧ (0 < relationDot h a → 0 < relationDot h b) := by
    obtain ⟨j,he⟩ := mk h hs hp
    have hj := hc j
    simp only [q,he] at hj
    split at hj <;> omega
  have hnsize : (∑ i, |(-h) i|) ≤ R := by simpa using hsize
  have hn (c : Fin n → ℕ) : relationDot (-h) c = -relationDot h c := by
    simp [relationDot,Finset.sum_neg_distrib]
  have h1 := hnon h hsize
  have h2 := hnon (-h) hnsize
  simp only [hn] at h2
  omega

end SinSum.Moments
