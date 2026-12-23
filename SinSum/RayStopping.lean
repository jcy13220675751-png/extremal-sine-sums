module

public import SinSum.Stabilization

@[expose] public section

/-! A decidable stopping test when the surviving short relations determine rays. -/
open scoped BigOperators Topology
open Filter
namespace SinSum.Moments

def eligible {n r : ℕ} (u : MomentBox n r) : Bool :=
  decide (score (boxFreq u) r ≤ ((2*r+1:ℕ):ℤ)^n * minimumScore n r)

/-- The short relations explicitly fix every ratio relative to coordinate j. -/
def fixesRatios {n : ℕ} (r : ℕ) (j : Fin n) (b : Fin n → ℕ) : Bool :=
  decide (∀ i : Fin n, ∃ p q : Fin (2*r+1),
    0 < p.val ∧ 0 < q.val ∧ p.val+q.val ≤ 2*r ∧ p.val*b i = q.val*b j)

def rayStop {n : ℕ} (r : ℕ) (j : Fin n) : Bool :=
  (tuples (height n r-1) n).all (fun u =>
    !eligible (r := r) u || fixesRatios r j (boxFreq u))

def pairRow {n : ℕ} (i j : Fin n) (p q : ℕ) : Fin n → ℤ :=
  fun k => (if k=i then (p:ℤ) else 0) - (if k=j then (q:ℤ) else 0)

private theorem pairRow_len {n : ℕ} (i j : Fin n) (p q : ℕ) :
    (∑ k, |pairRow i j p q k|) ≤ (p:ℤ)+q := by
  calc
    _ ≤ ∑ k, (|(if k=i then (p:ℤ) else 0)| + |(if k=j then (q:ℤ) else 0)|) :=
      Finset.sum_le_sum (fun k _ => abs_sub _ _)
    _ = _ := by
      have ea (k : Fin n) (l : Fin n) (a : ℕ) :
          |(if k=l then (a:ℤ) else 0)| = (if k=l then (a:ℤ) else 0) := by
        split <;> simp
      simp [ea,Finset.sum_add_distrib]

private theorem pairRow_dot {n : ℕ} (i j : Fin n) (p q : ℕ) (b : Fin n → ℕ) :
    relationDot (pairRow i j p q) b = (p:ℤ)*b i-(q:ℤ)*b j := by
  simp [relationDot,pairRow,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem fixesRatios_proportional {n r : ℕ} (j : Fin n) {a b : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hf : fixesRatios r j b = true)
    (hrel : ∀ h : Fin n → ℤ, (∑ i, |h i|) ≤ ((2*r:ℕ):ℤ) →
      relationDot h b = 0 → relationDot h a = 0) :
    ∃ t : ℝ, 0 < t ∧ ofNat a = fun i => t*ofNat b i := by
  simp only [fixesRatios,decide_eq_true_eq] at hf
  have haj : 0 < (a j:ℝ) := by exact_mod_cast ha j
  have hbj : 0 < (b j:ℝ) := by exact_mod_cast hb j
  refine ⟨(a j:ℝ)/(b j:ℝ),div_pos haj hbj,?_⟩
  funext i
  obtain ⟨p,q,hp,_,hs,he⟩ := hf i
  have hz : relationDot (pairRow i j p.val q.val) b = 0 := by
    rw [pairRow_dot,sub_eq_zero]; exact_mod_cast he
  have ea := hrel _ ((pairRow_len _ _ _ _).trans (by exact_mod_cast hs)) hz
  rw [pairRow_dot,sub_eq_zero] at ea
  have e1 : (p.val:ℝ)*a i = (q.val:ℝ)*a j := by exact_mod_cast ea
  have e2 : (p.val:ℝ)*b i = (q.val:ℝ)*b j := by exact_mod_cast he
  have hpR : (p.val:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change (a i:ℝ) = (a j:ℝ)/(b j:ℝ)*(b i:ℝ)
  field_simp
  exact mul_left_cancel₀ hpR (by linear_combination (b j:ℝ)*e1-(a j:ℝ)*e2)

/-- Every integer minimizer has the same ray as a concrete box candidate once the
finite test succeeds. The moment test works for every trial order, including the first. -/
theorem integer_minimizer_of_rayStop {n r : ℕ} (j : Fin n) (hr : 0 < r)
    (hs : rayStop r j = true) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hm : peak (ofNat a) = M n) :
    ∃ u : MomentBox n r, eligible u = true ∧
      ∃ t : ℝ, 0 < t ∧ ofNat a = fun i => t*ofNat (boxFreq u) i := by
  obtain ⟨u,hu,he⟩ := sharp_box_with_relations hr a ha
  have norm_eq : momentNorm (boxFreq u) r = momentNorm a r := by simp [momentNorm,hu]
  have huE : eligible u = true := by
    unfold eligible
    rw [decide_eq_true_eq,score_threshold_iff _ hr,norm_eq]
    exact (momentNorm_bounds a hr).1.trans (hm ▸ (sharp_enclosure n r hr).2)
  have htest := List.all_eq_true.mp hs u (mem_tuples u)
  simp [huE] at htest
  exact ⟨u,huE,fixesRatios_proportional j ha (fun i => by simp [boxFreq]) htest
    (fun h hh => (he h hh).mp)⟩

/-- A successful, decidable check gives an exact finite formula for M, as a
minimum of univariate trigonometric-polynomial maxima over a known integer box. -/
theorem M_of_rayStop {n r : ℕ} (j : Fin n) (hr : 0 < r) (hs : rayStop r j = true) :
    M n = Finset.univ.inf' Finset.univ_nonempty
      (fun u : MomentBox n r => peak (ofNat (boxFreq u))) := by
  obtain ⟨a,ha,hm⟩ := integer_optimizer_exists n
  obtain ⟨u,_,t,ht,he⟩ := integer_minimizer_of_rayStop j hr hs ha hm
  apply le_antisymm
  · apply Finset.le_inf'
    intro v _
    exact M_le_peak (a := ofNat (boxFreq v)) (fun i => by dsimp [ofNat,boxFreq]; positivity)
  · rw [he,peak_scale _ ht.ne'] at hm
    exact (Finset.inf'_le _ (Finset.mem_univ u)).trans hm.le

/-- The very same finite computation classifies every real optimizer, including
inputs whose commensurability was not assumed. -/
theorem optimizer_iff_of_rayStop {n r : ℕ} (j : Fin n) (hr : 0 < r)
    (hs : rayStop r j = true) {a : Fin n → ℝ} (ha : Positive a) :
    peak a = M n ↔ ∃ u : MomentBox n r, ∃ t : ℝ, 0 < t ∧
      a = (fun i => t*ofNat (boxFreq u) i) ∧ peak (ofNat (boxFreq u)) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun v : MomentBox n r => peak (ofNat (boxFreq v))) := by
  rw [← M_of_rayStop j hr hs]
  refine ⟨fun hm => ?_,?_⟩
  · obtain ⟨A,hA,hrows⟩ := optimizer_accepted hr ha hm
    simp only [spaceCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq] at hA
    obtain ⟨u,⟨_,hu⟩,rfl⟩ := hA
    have huE : eligible u = true := by simpa [eligible] using hu
    have hf := List.all_eq_true.mp hs u (mem_tuples u)
    simp only [huE,Bool.not_true,Bool.false_or,fixesRatios,decide_eq_true_eq] at hf
    let b := boxFreq u
    have hbj : 0 < (b j:ℝ) := by dsimp [b,boxFreq]; positivity
    let t := a j / (b j:ℝ)
    have ht : 0 < t := div_pos (ha _) hbj
    have he : a = fun i => t*ofNat b i := by
      funext i
      obtain ⟨p,q,hp,_,hlen,hpq⟩ := hf i
      have hz : relationDot (pairRow i j p.val q.val) b = 0 := by
        rw [pairRow_dot,sub_eq_zero]; exact_mod_cast hpq
      have hpair := pairRow_len i j p.val q.val
      have hn : (∑ k, (pairRow i j p.val q.val k).natAbs) ≤ 2*r := by
        exact_mod_cast (show (∑ k, ((pairRow i j p.val q.val k).natAbs:ℤ)) ≤ ((2*r:ℕ):ℤ) by
          simpa only [Int.natCast_natAbs] using hpair.trans (by exact_mod_cast hlen))
      have heq := hrows _ ((mem_equations _ _).mpr ⟨hn,hz⟩)
      have ep (k : Fin n) : ((pairRow i j p.val q.val k:ℤ):ℝ)*a k =
          (if k=i then (p.val:ℝ)*a k else 0) - (if k=j then (q.val:ℝ)*a k else 0) := by
        by_cases hi : k=i <;> by_cases hj : k=j <;> simp [pairRow,hi,hj,sub_mul]
      simp only [rowAt,ep,Finset.sum_sub_distrib] at heq
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,sub_eq_zero] at heq
      have hpR : (p.val:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have eb : (p.val:ℝ)*b i = (q.val:ℝ)*b j := by exact_mod_cast hpq
      change a i = (a j / (b j:ℝ)) * (b i:ℝ)
      field_simp
      exact mul_left_cancel₀ hpR (by linear_combination (b j:ℝ)*heq-(a j)*eb)
    rw [he,peak_scale _ ht.ne'] at hm
    exact ⟨u,t,ht,he,hm⟩
  · rintro ⟨u,t,ht,rfl,hu⟩
    rw [peak_scale _ ht.ne',hu]

/-- If the minimizing integer directions comprise finitely many rays, the
decidable stopping test eventually succeeds at every sufficiently large order. -/
theorem rayStop_eventually {n : ℕ} (hn : 0 < n) (j : Fin n)
    (S : Finset (Fin n → ℕ)) (hs : ∀ g ∈ S, ∀ i, 0 < g i)
    (hcover : ∀ b : Fin n → ℕ, (∀ i, 0 < b i) → peak (ofNat b) = M n →
      ∃ g ∈ S, ∀ i, g j*b i = g i*b j) :
    ∀ᶠ r in atTop, rayStop r j = true := by
  let R := S.sup (fun g => ∑ i, g i)
  filter_upwards [candidates_eventually_exact hn,eventually_ge_atTop R] with r hstab hr
  apply List.all_eq_true.mpr
  intro u hu
  by_cases hE : eligible u = true
  · have he : accepted (spaceCandidates n r) (ofNat (boxFreq u)) := by
      refine ⟨equations r (boxFreq u),?_,?_⟩
      · simp only [spaceCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq]
        exact ⟨u,⟨hu,by simpa [eligible] using hE⟩,rfl⟩
      · intro h hh
        rw [rowAt_ofNat,((mem_equations _ _).mp hh).2]
        norm_num
    have hpos : Positive (ofNat (boxFreq u)) := fun i => by dsimp [ofNat,boxFreq]; positivity
    obtain ⟨g,hg,heq⟩ := hcover (boxFreq u) (fun i => by simp [boxFreq]) ((hstab _ hpos).mpr he)
    simp only [hE,Bool.not_true,Bool.false_or,fixesRatios,decide_eq_true_eq]
    have upper (i : Fin n) : g i ≤ r :=
      (Finset.single_le_sum (fun k _ => Nat.zero_le (g k)) (Finset.mem_univ i)).trans
        ((Finset.le_sup (f := fun v : Fin n → ℕ => ∑ k, v k) hg).trans hr)
    intro i
    have hi := upper i
    have hj := upper j
    exact ⟨⟨g j,by omega⟩,⟨g i,by omega⟩,hs _ hg _,hs _ hg _,
      show g j+g i ≤ 2*r by omega,heq i⟩
  · simp [hE]

end SinSum.Moments
