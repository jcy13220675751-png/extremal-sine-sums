import SinSum.Torsion

/-! Primitive circles avoiding a prescribed finite set in a two-torus. -/
open scoped BigOperators
open Filter
namespace SinSum.Torsion
noncomputable section

variable {G : Type*} [AddCommGroup G]

def liesOn {d : ℕ} (e : Fin d → ℤ) (z : Fin d → G) : Prop :=
  ∃ t : G, ∀ i, e i • t = z i

def torsionPoint {d : ℕ} (z : Fin d → G) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ i, (m:ℤ) • z i = 0

private theorem common_order {d : ℕ} (Z : Finset (Fin d → G)) :
    ∃ L : ℕ, 0 < L ∧ ∀ z ∈ Z, torsionPoint z → ∀ i, (L:ℤ) • z i = 0 := by
  classical
  let ord (z : Fin d → G) := if h : torsionPoint z then h.choose else 1
  let L := ∏ z ∈ Z, ord z
  refine ⟨L,Finset.prod_pos (fun z _ => ?_),?_⟩
  · by_cases h : torsionPoint z
    · simpa [ord,h] using h.choose_spec.1
    · simp [ord,h]
  · intro z hz ht i
    have hd : ord z ∣ L := Finset.dvd_prod_of_mem _ hz
    obtain ⟨k,hk⟩ := hd
    have he : (ord z:ℤ) • z i = 0 := by simpa [ord,ht] using ht.choose_spec.2 i
    rw [hk,Nat.cast_mul,mul_comm,mul_smul,he,smul_zero]

private def deform (v w : Fin 2 → ℤ) (L k : ℕ) : Fin 2 → ℤ :=
  fun i => (1+(k:ℤ)*L)*v i+(L:ℤ)*w i

private def companion (u : Fin 2 → ℤ) : Fin 2 → ℤ := ![-u 1,u 0]

private theorem deform_primitive {v u : Fin 2 → ℤ} (hu : ∑ i, u i*v i=1) (L k : ℕ) :
    Primitive (deform v (companion u) L k) := by
  rw [Fin.sum_univ_two] at hu
  refine ⟨![u 0+(k:ℤ)*v 1,u 1-(k:ℤ)*v 0],?_⟩
  simp only [Fin.sum_univ_two,deform,companion,Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination hu

private theorem reference_of_torsion {v u : Fin 2 → ℤ} (hu : ∑ i, u i*v i=1)
    {L k : ℕ} {z : Fin 2 → G} (hz : ∀ i, (L:ℤ) • z i=0)
    (hline : liesOn (deform v (companion u) L k) z) : liesOn v z := by
  obtain ⟨t,ht⟩ := hline
  obtain ⟨g,hg⟩ := deform_primitive hu L k
  let e := deform v (companion u) L k
  have hd : t = ∑ i, g i • z i := by
    calc
      t = (∑ i, g i*e i) • t := by rw [hg,one_zsmul]
      _ = _ := by simp only [Finset.sum_smul,mul_smul,ht,e]
  have hLt : (L:ℤ) • t = 0 := by
    rw [hd,Finset.smul_sum]
    simp only [smul_comm (L:ℤ) (g _),hz,smul_zero,Finset.sum_const_zero]
  refine ⟨t,fun i => ?_⟩
  rw [← ht i]
  change v i • t = (((1+(k:ℤ)*L)*v i+(L:ℤ)*(companion u i)):ℤ) • t
  calc
    _ = v i • t + ((k:ℤ)*v i+companion u i) • ((L:ℤ) • t) := by rw [hLt,smul_zero,add_zero]
    _ = _ := by module

private theorem torsion_of_two_lines {e f : Fin 2 → ℤ} {z : Fin 2 → G}
    (hd : e 0*f 1-e 1*f 0 ≠ 0) (he : liesOn e z) (hf : liesOn f z) :
    torsionPoint z := by
  obtain ⟨t,ht⟩ := he
  obtain ⟨s,hs⟩ := hf
  let D := e 0*f 1-e 1*f 0
  have hDt : D • t = 0 := by
    calc
      _ = f 1 • (e 0 • t) - f 0 • (e 1 • t) := by dsimp [D]; module
      _ = f 1 • (f 0 • s) - f 0 • (f 1 • s) := by rw [ht 0,ht 1,← hs 0,← hs 1]
      _ = 0 := by module
  have hz (i : Fin 2) : D • z i=0 := by rw [← ht i,smul_comm D (e i),hDt,smul_zero]
  refine ⟨D.natAbs,Int.natAbs_pos.mpr hd,fun i => ?_⟩
  rw [Int.natCast_natAbs]
  rcases le_total 0 D with hp|hn
  · rw [abs_of_nonneg hp]; exact hz i
  · rw [abs_of_nonpos hn,neg_zsmul,hz,neg_zero]

private theorem torsion_of_two_deformations {v u : Fin 2 → ℤ} (hu : ∑ i, u i*v i=1)
    {L k l : ℕ} (hL : 0 < L) (hkl : k ≠ l) {z : Fin 2 → G}
    (hk : liesOn (deform v (companion u) L k) z)
    (hl : liesOn (deform v (companion u) L l) z) : torsionPoint z := by
  apply torsion_of_two_lines (z := z) _ hk hl
  rw [Fin.sum_univ_two] at hu
  have hD : ((k:ℤ)-l)*(L:ℤ)^2 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hkl)) (pow_ne_zero _ (by exact_mod_cast hL.ne'))
  simp only [deform,companion,Matrix.cons_val_zero,Matrix.cons_val_one]
  convert hD using 1
  linear_combination ((k:ℤ)-l)*(L:ℤ)^2*hu

/-- Relative to a primitive reference direction, eventually every member of
an explicit family of primitive deformations misses the entire finite set. -/
theorem eventually_avoids {v u : Fin 2 → ℤ} (hu : ∑ i, u i*v i=1)
    (Z : Finset (Fin 2 → G)) (havoid : ∀ z ∈ Z, torsionPoint z → ¬ liesOn v z) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∀ z ∈ Z,
      ¬ liesOn (deform v (companion u) L k) z := by
  classical
  obtain ⟨L,hL,hkill⟩ := common_order Z
  refine ⟨L,hL,?_⟩
  apply (Filter.eventually_all_finset Z).mpr
  intro z hz
  by_cases ht : torsionPoint z
  · exact Eventually.of_forall (fun _ hk => havoid z hz ht (reference_of_torsion hu (hkill z hz ht) hk))
  · by_cases h : ∃ k, liesOn (deform v (companion u) L k) z
    · obtain ⟨k,hk⟩ := h
      filter_upwards [eventually_gt_atTop k] with l hl
      exact fun hl' => ht (torsion_of_two_deformations hu hL hl.ne hk hl')
    · exact Eventually.of_forall (fun k hk => h ⟨k,hk⟩)

/-- Dimension-two avoidance in a strict homogeneous cone. Applies in particular
to the unit circle group and the finite set of maximizing phases in its square. -/
theorem finite_two_torus_avoidance {n : ℕ} (A : Fin n → Fin 2 → ℤ) (v : Fin 2 → ℤ)
    (hv : Primitive v) (hc : ∀ j, 0 < ∑ i, A j i*v i)
    (Z : Finset (Fin 2 → G)) (havoid : ∀ z ∈ Z, torsionPoint z → ¬ liesOn v z) :
    ∃ e : Fin 2 → ℤ, Primitive e ∧ (∀ j, 0 < ∑ i, A j i*e i) ∧
      ∀ z ∈ Z, ¬ liesOn e z := by
  obtain ⟨u,hu⟩ := hv
  obtain ⟨L,hL,hfamily⟩ := eventually_avoids hu Z havoid
  let w := companion u
  let B : ℕ := ∑ j, (∑ i, A j i*w i).natAbs
  obtain ⟨k,hk,hm⟩ := ((eventually_ge_atTop B).and hfamily).exists
  refine ⟨deform v w L k,deform_primitive hu L k,?_,hm⟩
  intro j
  have hk' : (∑ i, A j i*w i).natAbs ≤ k :=
    (Finset.single_le_sum (fun t _ => Nat.zero_le _) (Finset.mem_univ j)).trans hk
  have hw : -((k:ℕ):ℤ) ≤ ∑ i, A j i*w i := by
    have hx : |∑ i, A j i*w i| ≤ (k:ℤ) := by simpa using (show (((∑ i, A j i*w i).natAbs:ℕ):ℤ) ≤ k by exact_mod_cast hk')
    exact (abs_le.mp hx).1
  have hEq : (∑ i, A j i*deform v w L k i) =
      (1+(k:ℤ)*L)*(∑ i, A j i*v i) + (L:ℤ)*(∑ i, A j i*w i) := by
    simp only [deform,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  rw [hEq]
  have hA : 1 ≤ ∑ i, A j i*v i := hc j
  have hpos : 0 ≤ 1+(k:ℤ)*L := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hA hpos,
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (L:ℤ))]

attribute [local instance] Real.fact_zero_lt_one

/-- The circle furnished above has a strictly smaller maximum for any continuous
function whose maximizing phases are all in the supplied finite set. -/
theorem finite_two_torus_strict_improvement {n : ℕ} (A : Fin n → Fin 2 → ℤ)
    (v : Fin 2 → ℤ) (hv : Primitive v) (hc : ∀ j, 0 < ∑ i, A j i*v i)
    (f : C(Fin 2 → UnitAddCircle,ℝ)) (c : ℝ) (Z : Finset (Fin 2 → UnitAddCircle))
    (hmax : ∀ z, f z ≤ c) (hZ : ∀ z, f z = c → z ∈ Z)
    (havoid : ∀ z ∈ Z, torsionPoint z → ¬ liesOn v z) :
    ∃ e : Fin 2 → ℤ, Primitive e ∧ (∀ j, 0 < ∑ i, A j i*e i) ∧
      ∃ b < c, ∀ t : UnitAddCircle, f (fun i => e i • t) ≤ b := by
  obtain ⟨e,he,heC,hdisj⟩ := finite_two_torus_avoidance A v hv hc Z havoid
  let F (t : UnitAddCircle) := f (fun i => e i • t)
  have hF : Continuous F := f.continuous.comp
    (continuous_pi (fun i => continuous_id.const_smul (e i)))
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.continuousOn
  refine ⟨e,he,heC,F t,lt_of_le_of_ne (hmax _) ?_,fun s => ht (Set.mem_univ s)⟩
  intro h
  exact hdisj _ (hZ _ h) ⟨t,fun _ => rfl⟩

end
end SinSum.Torsion
