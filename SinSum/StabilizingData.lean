module

public import SinSum.AlgebraicData
public import SinSum.SharpMoment
public import SinSum.Construction

@[expose] public section

namespace SinSum.Moments
open Set
open scoped BigOperators

def rowAt {n : ℕ} (h : Fin n → ℤ) (a : Fin n → ℝ) : ℝ := ∑ i, (h i:ℝ)*a i

theorem rowAt_ofNat {n : ℕ} (h : Fin n → ℤ) (a : Fin n → ℕ) :
    rowAt h (ofNat a) = (relationDot h a : ℝ) := by simp [rowAt,relationDot,ofNat]

/-- Each integer matrix here is a finite list of equations defining a rational space. -/
def equations {n : ℕ} (r : ℕ) (b : Fin n → ℕ) : List (Fin n → ℤ) :=
  (((tuples (4*r) n).map (fun z i => ((z i).val:ℤ) - (2*r:ℕ))).filter
    (fun h => decide ((∑ i, (h i).natAbs) ≤ 2*r ∧ relationDot h b = 0)))

theorem mem_equations {n r : ℕ} (b : Fin n → ℕ) (h : Fin n → ℤ) :
    h ∈ equations r b ↔ (∑ i, (h i).natAbs) ≤ 2*r ∧ relationDot h b = 0 := by
  simp only [equations,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right, fun hc => ⟨?_,hc⟩⟩
  have hb (i : Fin n) : |h i| ≤ ((2*r:ℕ):ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.single_le_sum (fun j _ => Nat.zero_le ((h j).natAbs)) (Finset.mem_univ i)).trans hc.1
  let u : Box n (4*r) := fun i => ⟨(h i+(2*r:ℕ)).toNat,by
    have := (abs_le.mp (hb i)); omega⟩
  refine List.mem_map.mpr ⟨u,mem_tuples u,?_⟩
  funext i
  change ((h i+(2*r:ℕ)).toNat : ℤ)-(2*r:ℕ) = h i
  have := abs_le.mp (hb i)
  omega

/-- Computable outer approximation to the minimizing family at order r. -/
def spaceCandidates (n r : ℕ) : List (List (Fin n → ℤ)) :=
  (((tuples (height n r-1) n).filter (fun b =>
    decide (score (boxFreq b) r ≤ ((2*r+1:ℕ):ℤ)^n * minimumScore n r))).map
      (fun b => equations r (boxFreq b)))

def accepted {n : ℕ} (systems : List (List (Fin n → ℤ))) (a : Fin n → ℝ) : Prop :=
  ∃ rows ∈ systems, ∀ h ∈ rows, rowAt h a = 0

theorem score_threshold_iff {n r : ℕ} (b : Fin n → ℕ) (hr : 0 < r) :
    score b r ≤ ((2*r+1:ℕ):ℤ)^n * minimumScore n r ↔
      momentNorm b r ≤ factor n r * L n r := by
  let c : ℝ := (1/4:ℝ)^r
  have hc : 0 < c := by dsimp [c]; positivity
  have hh : (0:ℝ) < (((2*r:ℕ):ℝ)⁻¹) := by positivity
  have hrho : 0 ≤ (minimumScore n r : ℝ) := by exact_mod_cast score_nonneg _ _
  have hlhs : 0 ≤ c*(score b r:ℝ) := mul_nonneg hc.le (by exact_mod_cast score_nonneg _ _)
  have hp : 0 ≤ (((2*r+1:ℕ):ℝ)^n * (c*(minimumScore n r:ℝ))) := by positivity
  rw [← winner_moment, momentNorm, momentNorm, moment_eq_score, moment_eq_score]
  have ee : factor n r = (((2*r+1:ℕ):ℝ)^n)^(((2*r:ℕ):ℝ)⁻¹) := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    simp [factor,div_eq_mul_inv]
  rw [ee]
  change _ ↔ (c*(score b r:ℝ))^(((2*r:ℕ):ℝ)⁻¹) ≤
    (((2*r+1:ℕ):ℝ)^n)^(((2*r:ℕ):ℝ)⁻¹) * (c*(minimumScore n r:ℝ))^(((2*r:ℕ):ℝ)⁻¹)
  rw [← Real.mul_rpow (by positivity) (mul_nonneg hc.le hrho),
    Real.rpow_le_rpow_iff hlhs hp hh]
  change _ ↔ c*(score b r:ℝ) ≤ ((2*r+1:ℕ):ℝ)^n * (c*(minimumScore n r:ℝ))
  rw [mul_left_comm, mul_le_mul_iff_right₀ hc]
  norm_cast

/-- Inside a rational space, an integer point can preserve every nonvanishing
row from a prescribed finite list at a given positive real point. -/
theorem approximate_in_flat {n : ℕ} (W : Flat n) {a : Fin n → ℝ} (ha : Positive a)
    (hw : a ∈ W.space) (H : List (Fin n → ℤ)) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧ ofNat b ∈ W.space ∧
      ∀ h ∈ H, relationDot h b = 0 → rowAt h a = 0 := by
  classical
  obtain ⟨v,hv⟩ := (W.mem_space a).mp hw
  let T := H.toFinset.filter (fun h => rowAt h a ≠ 0)
  let U : Set (Fin W.1 → ℝ) := {w | Positive (realize W.2 w) ∧
    ∀ h : ↥T, rowAt h.val (realize W.2 w) ≠ 0}
  have continuous_entry (i : Fin n) : Continuous (fun w => realize W.2 w i) := by
    change Continuous (fun w : Fin W.1 → ℝ => ∑ j, (W.2 i j:ℝ)*w j)
    fun_prop
  have hop : IsOpen U := by
    have hc : IsOpen {w | ∀ i, 0 < realize W.2 w i} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_entry i))
    have hd : IsOpen {w | ∀ h : ↥T, rowAt h.val (realize W.2 w) ≠ 0} := by
      rw [Set.setOf_forall]
      apply isOpen_iInter_of_finite
      intro h
      apply isOpen_ne_fun _ continuous_const
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_entry i))
    exact hc.inter hd
  have hvU : v ∈ U := by
    refine ⟨hv ▸ ha,fun h => ?_⟩
    rw [hv]
    exact (Finset.mem_filter.mp h.property).2
  have dense : DenseRange (Pi.map (fun _ : Fin W.1 => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := dense.exists_mem_open hop ⟨v,hvU⟩
  let z (i : Fin n) : ℚ := ∑ j, (W.2 i j:ℚ)*q j
  have he : (fun i => (z i:ℝ)) = realize W.2 (Pi.map (fun _ => ((↑):ℚ→ℝ)) q) := by
    funext i; simp [z,realize,Matrix.mulVec,dotProduct,Pi.map]
  have hz : ∀ i, (0:ℝ)<(z i:ℝ) := by change Positive (fun i => (z i:ℝ)); rw [he]; exact hq.1
  obtain ⟨d,b,hd,hb,eb⟩ := clear_positive z hz
  have hwz : (fun i => (z i:ℝ)) ∈ W.space := by rw [he]; exact (W.mem_space _).mpr ⟨_,rfl⟩
  refine ⟨b,hb,eb ▸ W.space.smul_mem _ hwz,?_⟩
  intro h hm hzero
  by_contra hn
  have hh := hq.2 ⟨h,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,hn⟩⟩
  have hval : rowAt h (ofNat b) = 0 := by rw [rowAt_ofNat,hzero]; norm_num
  rw [eb] at hval
  have hscale : rowAt h (d • (fun i => (z i:ℝ))) = d*rowAt h (fun i => (z i:ℝ)) := by
    simp only [rowAt,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [hscale,he] at hval
  exact hh ((mul_eq_zero.mp hval).resolve_left hd.ne')

end SinSum.Moments
