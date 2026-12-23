import SinSum.GridNumerics
import SinSum.IsolateRoot
import SinSum.Reduction

/-! Explicit rational windows for the maximum on any integer matrix torus. -/
open scoped BigOperators Matrix Topology
open Set Filter
namespace SinSum.TorusGrid
open Fiber

def weight {n d : ℕ} (B : IMat n d) := ∑ i, ∑ j, (B i j).natAbs

private theorem formula {n d : ℕ} (B : IMat n d) (w : Fin d → ℝ) :
    torusWave B (modOne w) = ∑ i, Real.sin (2*Real.pi * (∑ j, (B i j : ℝ)*w j)) := by
  change (∑ i, ((AddCircle.toCircle (torusMap B (modOne w) i) : Circle):ℂ).im) = _
  rw [torusMap_lift]
  apply Finset.sum_congr rfl
  intro i _
  change ((AddCircle.toCircle (T:=1) ((realize B w i:ℝ):UnitAddCircle) : Circle):ℂ).im = _
  rw [AddCircle.toCircle_apply_mk,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,div_one]
  rfl

private theorem gridLift {d N : ℕ} (r : Fin d → Fin N) :
    gridPoint r=modOne (fun i => ((r i).val:ℝ)/(N:ℝ)) := by
  funext i
  change Torsion.phase N (r i).val = _
  rw [Torsion.phase,←AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast]
  congr 1; ring

private theorem lipschitz {n d : ℕ} (B : IMat n d) (x y : Fin d → ℝ) {e : ℝ}
    (hxy : ∀ i,|x i-y i|≤e) :
    |torusWave B (modOne x)-torusWave B (modOne y)| ≤ (8*(weight B:ℝ))*e := by
  rw [formula,formula,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have step (i : Fin n) : |Real.sin (2*Real.pi*(∑ j,(B i j:ℝ)*x j)) -
      Real.sin (2*Real.pi*(∑ j,(B i j:ℝ)*y j))| ≤ (8*(∑ j, ((B i j).natAbs:ℝ)))*e := by
    apply (sin_dist_bound _ _).trans
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi),←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    have hrow : |∑ j,(B i j:ℝ)*(x j-y j)| ≤ (∑ j, ((B i j).natAbs:ℝ))*e := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul,←Int.cast_abs,←Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_left (hxy j) (by positivity)
    exact (mul_le_mul (by linarith [Real.pi_lt_four] : 2*Real.pi≤8) hrow (abs_nonneg _)
      (by norm_num)).trans_eq (mul_assoc _ _ _).symm
  apply (Finset.sum_le_sum fun i _ => step i).trans_eq
  push_cast [weight]; simp only [←Finset.sum_mul,←Finset.mul_sum]

/-- Each phase is within an explicit uniform error in wave value of one finite grid point. -/
theorem nearest_grid {n d N : ℕ} (B : IMat n d) (hN : 0<N) (t : UnitAddTorus (Fin d)) :
    ∃ r : Fin d → Fin N, |torusWave B t - torusWave B (gridPoint r)| ≤ (8*(weight B:ℝ)) / N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  choose x hx he using fun i => AddCircle.eq_coe_Ico (t i)
  have lift : modOne x=t := funext he
  have lt (i) : ⌊(N:ℝ)*x i⌋₊ < N := (Nat.floor_lt (mul_nonneg hn.le (hx i).1)).mpr (by
    simpa using mul_lt_mul_of_pos_left (hx i).2 hn)
  let r (i) : Fin N := ⟨_,lt i⟩
  refine ⟨r,?_⟩
  rw [←lift,gridLift,div_eq_mul_inv]
  apply lipschitz
  intro i
  change |x i -(⌊(N:ℝ)*x i⌋₊:ℝ)/N| ≤ (N:ℝ)⁻¹
  have lo := Nat.floor_le (mul_nonneg hn.le (hx i).1)
  have hi := Nat.lt_floor_add_one ((N:ℝ)*x i)
  have h1 : (⌊(N:ℝ)*x i⌋₊:ℝ)/N ≤ x i := (div_le_iff₀ hn).mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  calc
    _ = ((N:ℝ)*x i - ⌊(N:ℝ)*x i⌋₊)/N := by field_simp
    _ ≤ 1/(N:ℝ) := div_le_div_of_nonneg_right (by linarith) hn.le
    _ = _ := one_div _

private theorem fine {N : ℕ} (hn : 0<N) {n : ℕ} (v : Fin n → ℤ) :
    ∃ k, Grid.error N v k < 1/(N:ℚ) := by
  have hpos : (0:ℝ)<1/N := by positivity
  obtain ⟨k,hk⟩ := ((tendsto_order.mp (Grid.error_tendsto N v)).2 _ hpos).exists
  refine ⟨k, (Rat.cast_lt (K:=ℝ)).mp ?_⟩
  simpa using hk

private def sample {n d : ℕ} (B : IMat n d) (k : ℕ) (r : Fin d → Fin (k+1)) : ℚ :=
  let w := B *ᵥ (fun j => ((r j).val:ℤ))
  Grid.approx (k+1) w (Nat.find (fine (Nat.succ_pos k) w))

private theorem sample_error {n d : ℕ} (B : IMat n d) (k : ℕ) (r : Fin d → Fin (k+1)) :
    |(sample B k r:ℝ) - torusWave B (gridPoint r)| < 1/(k+1:ℕ) := by
  let w := B *ᵥ (fun j => ((r j).val:ℤ))
  let j := Nat.find (fine (Nat.succ_pos k) w)
  have ex : Grid.exactValue (k+1) w = torusWave B (gridPoint r) := by
    simpa only [one_mul,one_smul] using Grid.grid_torusWave B (1:ℤ) r
  rw [←ex]
  apply (Grid.approx_spec (Nat.succ_pos k) w j).trans_lt
  have h := (Rat.cast_lt (K:=ℝ)).mpr (Nat.find_spec (fine (Nat.succ_pos k) w))
  simpa [j] using h

private def biggest {n d : ℕ} (B : IMat n d) (k : ℕ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (sample B k)

def windows {n d : ℕ} (B : IMat n d) (k : ℕ) : ℚ×ℚ :=
  (biggest B k - 2/(k+1:ℕ),biggest B k + (8*weight B + 2:ℚ)/(k+1:ℕ))

noncomputable def maximum {n d : ℕ} (B : IMat n d) : ℝ := sSup (range (torusWave B))

theorem greatest {n d : ℕ} (B : IMat n d) : IsGreatest (range (torusWave B)) (maximum B) := by
  obtain ⟨t,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (torusWave B).continuous.continuousOn
  have h : IsGreatest (range (torusWave B)) (torusWave B t) :=
    ⟨⟨t,rfl⟩,fun _ ⟨u,hu⟩ => hu ▸ hm (Set.mem_univ u)⟩
  simpa only [maximum,h.csSup_eq] using h

theorem windows_spec {n d : ℕ} (B : IMat n d) {m : ℝ}
    (hu : ∀ t, torusWave B t≤m) (hm : ∃ t, torusWave B t=m) :
    RootInterval.Approximates (windows B) m := by
  let G (k : ℕ) : ℝ := biggest B k
  let δ (k : ℕ) : ℝ := 1/(k+1:ℕ)
  let A : ℝ := 8*(weight B:ℝ)
  have δpos (k) : 0 < δ k := by dsimp [δ]; positivity
  have base (k) : m-(A+1)*δ k < G k ∧ G k < m+δ k := by
    constructor
    · obtain ⟨t,ht⟩ := hm
      obtain ⟨r,hr⟩ := nearest_grid B (Nat.succ_pos k) t
      rw [ht,div_eq_mul_one_div] at hr
      have h1 := (abs_le.mp hr).2
      have h2 := (abs_lt.mp (sample_error B k r)).1
      have h3 : (sample B k r:ℝ) ≤ G k := (Rat.cast_le (K:=ℝ)).mpr
        (Finset.le_sup' (sample B k) (Finset.mem_univ r))
      dsimp only [A,δ]; linarith
    · obtain ⟨r,_,hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (sample B k)
      change ((Finset.univ.sup' Finset.univ_nonempty (sample B k):ℚ):ℝ) < _
      rw [hr]
      linarith only [(abs_lt.mp (sample_error B k r)).2,hu (gridPoint r)]
  have dl : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat
  have gl : Tendsto G atTop (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun k => m-(A+1)*δ k)
      (h:=fun k => m+δ k) (by simpa [δ] using (tendsto_const_nhds (x:=m)).sub (dl.const_mul (A+1)))
      (by simpa [δ] using (tendsto_const_nhds (x:=m)).add dl)
      (.of_forall fun k => (base k).1.le) (.of_forall fun k => (base k).2.le)
  have l (k) : ((windows B k).1:ℝ)=G k-2*δ k := by
    simp [windows,G,δ,div_eq_mul_inv]
  have u (k) : ((windows B k).2:ℝ)=G k+(A+2)*δ k := by
    simp [windows,G,δ,A,div_eq_mul_inv]
  constructor
  · intro k; rw [l,u]; constructor <;> linarith only [(base k).1,(base k).2,δpos k]
  · simp_rw [l]; simpa [δ] using gl.sub (dl.const_mul 2)
  · simp_rw [u]; simpa [δ] using gl.add (dl.const_mul (A+2))

theorem windows_maximum {n d : ℕ} (B : IMat n d) :
    RootInterval.Approximates (windows B) (maximum B) :=
  windows_spec B (fun t => (greatest B).2 ⟨t,rfl⟩) (greatest B).1

def column {n : ℕ} (a : Fin n → ℕ) : IMat n 1 := fun i _ => a i

theorem maximum_column {n : ℕ} (a : Fin n → ℕ) : maximum (column a)=peak (ofNat a) := by
  have e : realize (column a) (fun _ => (1:ℝ))=ofNat a := by
    funext i; simp [realize,column,Matrix.mulVec,dotProduct,ofNat]
  have val (t : ℝ) : torusWave (column a) (fun _ => (t:UnitAddCircle)) =
      wave (ofNat a) (2*Real.pi*t) := by
    simpa only [one_mul,e] using torusWave_line (column a) (fun _ => (1:ℝ)) t
  obtain ⟨θ,hθ⟩ := (greatest (column a)).1
  obtain ⟨t,_,ht⟩ := AddCircle.eq_coe_Ico (θ 0)
  have f : θ = fun _ => (t:UnitAddCircle) := by funext i; fin_cases i; exact ht.symm
  obtain ⟨x,_,hx⟩ := integer_peak_attained a
  apply le_antisymm
  · rw [← hθ,f,val]; exact wave_le_peak _ _
  · have h := (greatest (column a)).2 (Set.mem_range_self (fun _ => ((x/(2*Real.pi):ℝ):UnitAddCircle)))
    rwa [val,show 2*Real.pi*(x/(2*Real.pi))=x by field_simp,hx] at h

theorem windows_fixed {n : ℕ} (a : Fin n → ℕ) :
    RootInterval.Approximates (windows (column a)) (peak (ofNat a)) :=
  maximum_column a ▸ windows_maximum (column a)

end SinSum.TorusGrid
