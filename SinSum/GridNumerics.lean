import SinSum.GridBisection
import SinSum.SineMann

/-! Uniform rational errors and a terminating comparison at any root-of-unity grid. -/
namespace SinSum.Grid
open scoped BigOperators Matrix

private theorem cheb_bound {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) : |cheb k x| ≤ 1 := by
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  have h := Real.cos_arccos hl hh
  rw [← h,cheb_cos]
  exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

private theorem cheb_lipschitz {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (k : ℕ) :
    |cheb k x - cheb k y| ≤ 4^k * |x-y| := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb,pair]
  | one => simp only [cheb,pair,pow_one]; nlinarith [abs_nonneg (x-y)]
  | more k a b =>
    change |(2*x*cheb (k+1) x - cheb k x) - (2*y*cheb (k+1) y - cheb k y)| ≤ _
    have hrewrite :
        (2*x*cheb (k+1) x - cheb k x) - (2*y*cheb (k+1) y - cheb k y) =
        2*x*(cheb (k+1) x-cheb (k+1) y) + 2*(x-y)*cheb (k+1) y - (cheb k x-cheb k y) := by ring
    rw [hrewrite]
    calc
      _ ≤ |2*x*(cheb (k+1) x-cheb (k+1) y)| + |2*(x-y)*cheb (k+1) y| + |cheb k x-cheb k y| :=
        (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ (2*1)*(4^(k+1)*|x-y|) + (2*|x-y|)*1 + 4^k*|x-y| := by
        simp only [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
        gcongr
        exact cheb_bound hy _
      _ ≤ _ := by
        have h : 1 ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
        have hh := mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))
        simp only [pow_succ] at *
        nlinarith only [hh,abs_nonneg (x-y)]

def frequency (N : ℕ) (k : ℤ) : ℕ := ((N:ℤ)-4*(k%N)).natAbs

theorem grid_sine {N : ℕ} (hN : 0<N) (k : ℤ) :
    cheb (frequency N k) (root N) = Real.sin (2*Real.pi*k/N) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r := k%N
  have he : 2*Real.pi*(k:ℝ)/N = 2*Real.pi*(r:ℝ)/N + (k/(N:ℤ) : ℤ)*(2*Real.pi) := by
    have hh : (r:ℝ)+(N:ℝ)*((k/(N:ℤ):ℤ):ℝ) = (k:ℝ) := by exact_mod_cast Int.emod_add_mul_ediv k N
    field_simp
    linear_combination hh.symm
  rw [he,Real.sin_add_int_mul_two_pi,root,cheb_cos]
  have hab : ((frequency N k:ℕ):ℝ) = |(N:ℝ)-4*(r:ℝ)| := by
    change ((((N:ℤ)-4*r).natAbs : ℕ):ℝ) = _
    have e := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs ((N:ℤ)-4*r))
    simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using e
  have habs : |(N:ℝ)-4*(r:ℝ)| * angle N = |((N:ℝ)-4*(r:ℝ))*angle N| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ angle N by unfold angle; positivity)]
  rw [hab,habs,Real.cos_abs]
  rw [show ((N:ℝ)-4*(r:ℝ))*angle N = Real.pi/2-2*Real.pi*(r:ℝ)/N by unfold angle; field_simp; ring]
  exact Real.cos_pi_div_two_sub _

section Computation
variable {n : ℕ}

/-- Magnitude of the accumulated Lipschitz bound. -/
def errorFactor (N : ℕ) (v : Fin n → ℤ) : ℚ := ∑ j, 4^frequency N (v j)

def approx (N : ℕ) (v : Fin n → ℤ) (k : ℕ) : ℚ :=
  ∑ j, cheb (frequency N (v j)) (bracket N k).1

def error (N : ℕ) (v : Fin n → ℤ) (k : ℕ) : ℚ :=
  errorFactor N v * ((bracket N k).2 - (bracket N k).1)

noncomputable def exactValue (N : ℕ) (v : Fin n → ℤ) : ℝ := ∑ j, Real.sin (2*Real.pi*(v j)/N)

theorem approx_spec {N : ℕ} (hN : 0<N) (v : Fin n → ℤ) (k : ℕ) :
    |(approx N v k:ℝ)-exactValue N v| ≤ (error N v k:ℝ) := by
  obtain ⟨ha,hb,hc,hd⟩ := bracket_bounds hN k
  have rootb : |root N| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have boxb : |((bracket N k).1:ℝ)| ≤ 1 :=
    abs_le.mpr ⟨((Real.neg_one_le_cos _).trans (start_bounds hN).1).trans ha,(hb.trans hc).trans hd⟩
  simp only [approx,error,errorFactor,exactValue,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_pow,Rat.cast_ofNat,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← grid_sine hN,cheb_cast]
  apply (cheb_lipschitz boxb rootb _).trans
  gcongr
  rw [abs_of_nonpos (by linarith only [hb])]
  linarith

def classify (N : ℕ) (v : Fin n → ℤ) (l u : ℚ) (k : ℕ) : Option Bool :=
  let q := approx N v k
  let d := error N v k
  if l < q-d ∧ q+d < u then some true
  else if q+d < l ∨ u < q-d then some false else none

open Filter Topology

theorem error_tendsto (N : ℕ) (v : Fin n → ℤ) :
    Tendsto (fun k => (error N v k:ℝ)) atTop (𝓝 0) := by
  have h (k : ℕ) : (error N v k:ℝ) =
      ((errorFactor N v:ℝ)*(1-(start N:ℝ))) * ((2:ℝ)⁻¹)^k := by
    simp only [error, bracket_width, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
      Rat.cast_pow, Rat.cast_ofNat, inv_pow]
    ring
  simp_rw [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤2⁻¹ by norm_num)
    (show (2:ℝ)⁻¹<1 by norm_num)).const_mul ((errorFactor N v:ℝ)*(1-(start N:ℝ)))

theorem comparison_terminates {N : ℕ} (hN : 0<N) (v : Fin n → ℤ) {l u : ℚ}
    (_hlu : l<u) (hl : exactValue N v ≠ (l:ℝ)) (hu : exactValue N v ≠ (u:ℝ)) :
    ∃ k, (classify N v l u k).isSome := by
  let s := exactValue N v
  have hδ : 0 < min |s-(l:ℝ)| |s-(u:ℝ)| / 3 := by
    exact div_pos (lt_min (abs_pos.mpr (sub_ne_zero.mpr hl))
      (abs_pos.mpr (sub_ne_zero.mpr hu))) (by norm_num)
  obtain ⟨k,hk⟩ := ((tendsto_order.mp (error_tendsto N v)).2 _ hδ).exists
  have h₁ : 3*(error N v k:ℝ) < |s-(l:ℝ)| := by linarith [min_le_left |s-(l:ℝ)| |s-(u:ℝ)|]
  have h₂ : 3*(error N v k:ℝ) < |s-(u:ℝ)| := by linarith [min_le_right |s-(l:ℝ)| |s-(u:ℝ)|]
  have he := abs_le.mp (approx_spec hN v k)
  change -(error N v k:ℝ) ≤ (approx N v k:ℝ)-s ∧ _ at he
  change _ ∧ (approx N v k:ℝ)-s ≤ (error N v k:ℝ) at he
  refine ⟨k,?_⟩
  by_cases hls : s < (l:ℝ)
  · rw [abs_of_neg (sub_neg.mpr hls)] at h₁
    have h : approx N v k+error N v k < l := by exact_mod_cast (show
        (approx N v k:ℝ)+(error N v k:ℝ) < (l:ℝ) by linarith)
    simp [classify,h]; split <;> rfl
  by_cases hus : (u:ℝ) < s
  · rw [abs_of_pos (sub_pos.mpr hus)] at h₂
    have h : u < approx N v k-error N v k := by exact_mod_cast (show
        (u:ℝ) < (approx N v k:ℝ)-(error N v k:ℝ) by linarith)
    simp [classify,h]; split <;> rfl
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hls))] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hus))] at h₂
  have h : l<approx N v k-error N v k ∧ approx N v k+error N v k<u := by
    constructor
    · exact_mod_cast (show (l:ℝ)<(approx N v k:ℝ)-(error N v k:ℝ) by linarith)
    · exact_mod_cast (show (approx N v k:ℝ)+(error N v k:ℝ)<(u:ℝ) by linarith)
  simp [classify,h]

/-- Unbounded rational search with a termination proof that is erased at runtime. -/
def compare (N : ℕ) (v : Fin n → ℤ) (l u : ℚ) (halt : ∃ k, (classify N v l u k).isSome) : Bool :=
  (classify N v l u (Nat.find halt)).getD false

theorem compare_spec {N : ℕ} (hN : 0<N) (v : Fin n → ℤ) (l u : ℚ) (halt) :
    compare N v l u halt=true ↔ (l:ℝ)<exactValue N v ∧ exactValue N v<(u:ℝ) := by
  let k := Nat.find halt
  have hsome : (classify N v l u k).isSome := Nat.find_spec halt
  have he := abs_le.mp (approx_spec hN v k)
  change (classify N v l u k).getD false=true ↔ _
  unfold classify at *
  dsimp only at *
  split
  · rename_i h
    have hh : (l:ℝ)<(approx N v k:ℝ)-(error N v k:ℝ) ∧
        (approx N v k:ℝ)+(error N v k:ℝ)<(u:ℝ) := by exact_mod_cast h
    simp only [Option.getD_some,true_iff]
    constructor <;> linarith
  split
  · rename_i h
    have hh : (approx N v k:ℝ)+(error N v k:ℝ)<(l:ℝ) ∨
        (u:ℝ)<(approx N v k:ℝ)-(error N v k:ℝ) := by exact_mod_cast h
    simp only [Option.getD_some,Bool.false_eq_true,false_iff]
    rintro ⟨ha,hb⟩
    rcases hh with h | h <;> linarith
  split at hsome
  · contradiction
  simp_all

theorem grid_torusWave {d N : ℕ} (E : IMat n d) (B : ℤ) (r : Fin d → Fin N) :
    exactValue N (fun i => B * (E *ᵥ (fun j => ((r j).val:ℤ))) i) =
    torusWave E (B • Fiber.gridPoint r) := by
  change (∑ i,_) = ∑ i,(Mann.circleChar (Fiber.torusMap E (B • Fiber.gridPoint r) i)).im
  rw [Fiber.torusMap_zsmul,Fiber.torusMap_gridPoint]
  apply Finset.sum_congr rfl
  intro i _
  let a := (E *ᵥ (fun j => ((r j).val:ℤ))) i
  change Real.sin (2*Real.pi*((B*a:ℤ):ℝ)/N) =
    ((AddCircle.toCircle (B • Torsion.phase N a) : Circle):ℂ).im
  have eq : B • Torsion.phase N a = (((B*a:ℤ):ℝ)*(1/(N:ℝ)):ℝ) := by
    rw [Torsion.phase,← mul_smul,← AddCircle.coe_zsmul,zsmul_eq_mul]
  rw [eq,AddCircle.toCircle_apply_mk,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  congr 1
  ring

/-- A rational interval isolating one real level among the zeros of p(2 i s).
The endpoint and separation hypotheses may be supplied by a root-isolation certificate. -/
structure Isolates (p : Polynomial ℚ) (y : ℝ) (l u : ℚ) : Prop where
  bounds : l<u
  left_ne : Polynomial.aeval (Mann.imaginaryValue l) p ≠ 0
  right_ne : Polynomial.aeval (Mann.imaginaryValue u) p ≠ 0
  separates : ∀ s : ℝ, Polynomial.aeval (Mann.imaginaryValue s) p=0 →
    ((l:ℝ)<s ∧ s<(u:ℝ) ↔ s=y)

theorem root_comparison_terminates {N : ℕ} (hN : 0<N) (v : Fin n → ℤ)
    {p : Polynomial ℚ} {y : ℝ} {l u : ℚ} (sep : Isolates p y l u)
    (hp : Polynomial.aeval (Mann.imaginaryValue (exactValue N v)) p=0) :
    ∃ k, (classify N v l u k).isSome := by
  apply comparison_terminates hN v sep.bounds <;> intro e <;> rw [e] at hp
  · exact sep.left_ne hp
  · exact sep.right_ne hp

theorem compare_root_spec {N : ℕ} (hN : 0<N) (v : Fin n → ℤ)
    {p : Polynomial ℚ} {y : ℝ} {l u : ℚ} (sep : Isolates p y l u)
    (hp : Polynomial.aeval (Mann.imaginaryValue (exactValue N v)) p=0) :
    compare N v l u (root_comparison_terminates hN v sep hp)=true ↔ exactValue N v=y :=
  (compare_spec hN v l u _).trans (sep.separates _ hp)

end Computation
end SinSum.Grid
