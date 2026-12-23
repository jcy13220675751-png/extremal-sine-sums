module

public import SinSum.RealOpen
public import SinSum.MatrixModel
public import SinSum.Algebraic

@[expose] public section

/-! Qualitative structure of every sublevel. This induction takes a specified
real threshold and uses classical choice. It does not encode an algorithm for
finding the minimal polynomial or for deciding equality at an unknown optimum. -/

noncomputable section
open scoped BigOperators Matrix
open Set

namespace SinSum

def SublevelCover {n d : ℕ} (B : IMat n d) (L : ℝ) : Prop :=
  ∃ (s : Finset (Flat n)) (G : ℝ), L < G ∧
    (∀ W ∈ s, ∀ a ∈ W.space, peak a ≤ L) ∧
    ∀ v, peak (realize B v) < G → ∃ W ∈ s, realize B v ∈ W.space

private theorem sublevelCover {n : ℕ} (d : ℕ) (B : IMat n d) (L : ℝ) :
    SublevelCover B L := by
  classical
  induction d with
  | zero =>
    by_cases h : peak (realize B 0) ≤ L
    · refine ⟨{⟨0,B⟩}, L+1, by linarith, ?_, ?_⟩
      · intro W hW a ha
        simp only [Finset.mem_singleton] at hW
        subst W
        obtain ⟨v,rfl⟩ := ha
        change peak (realize B v) ≤ L
        rw [Subsingleton.elim v 0]
        exact h
      · exact fun v _ => ⟨⟨0,B⟩, by simp, ⟨v,rfl⟩⟩
    · refine ⟨∅, peak (realize B 0), lt_of_not_ge h, by simp, ?_⟩
      intro v hv
      rw [Subsingleton.elim v 0] at hv
      exact (lt_irrefl _ hv).elim
  | succ d ih =>
    by_cases hall : ∀ v, peak (realize B v) ≤ L
    · refine ⟨{⟨d+1,B⟩}, L+1, by linarith, ?_, ?_⟩
      · intro W hW a ha
        simp only [Finset.mem_singleton] at hW
        subst W
        obtain ⟨v,rfl⟩ := ha
        exact hall v
      · exact fun v _ => ⟨⟨d+1,B⟩, by simp, ⟨v,rfl⟩⟩
    · push_neg at hall
      obtain ⟨w,hw⟩ := hall
      obtain ⟨x,hx⟩ : ∃ x, L < wave (realize B w) x := by
        by_contra! hn
        exact (not_le_of_gt hw) (peak_le_iff.mpr hn)
      let q := (L + wave (realize B w) x)/2
      have hLq : L < q := by dsimp [q]; linarith
      have phase : ∃ θ, q < torusWave B θ := by
        refine ⟨fun i => ((w i*(x/(2*Real.pi)) : ℝ) : UnitAddCircle), ?_⟩
        rw [torusWave_line]
        have hx' : 2*Real.pi*(x/(2*Real.pi)) = x := by field_simp
        rw [hx']; dsimp [q]; linarith
      obtain ⟨rows,hnz,hforce⟩ := exists_finite_real_open_level (torusWave B) q phase
      have pivot (r : ↥rows) : ∃ j, r.val j ≠ 0 := Function.ne_iff.mp (hnz r r.property)
      choose j hj using pivot
      let K (r : ↥rows) := cutMatrix r.val (j r)
      have children (r : ↥rows) : SublevelCover (B*K r) L := ih (B*K r)
      unfold SublevelCover at children
      choose fs gs hg safe cover using children
      let vals := insert q (Finset.univ.image gs)
      have hne : vals.Nonempty := Finset.insert_nonempty _ _
      let G := vals.min' hne
      have hLG : L < G := by
        apply (Finset.lt_min'_iff _ _).mpr
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hLq
        · obtain ⟨r,-,rfl⟩ := Finset.mem_image.mp hy
          exact hg r
      refine ⟨Finset.univ.biUnion fs, G, hLG, ?_, ?_⟩
      · intro W hW
        obtain ⟨r,-,hr⟩ := Finset.mem_biUnion.mp hW
        exact safe r W hr
      · intro v hv
        have hGq : G ≤ q := Finset.min'_le _ _ (Finset.mem_insert_self ..)
        have he := hforce v (fun t => (torusWave_line B v t).le.trans
          ((wave_le_peak _ _).trans (hv.le.trans hGq)))
        obtain ⟨r,hr,hdot⟩ := he
        let r' : ↥rows := ⟨r,hr⟩
        obtain ⟨u,hu⟩ := cutMatrix_surj r (j r') (hj r') v hdot
        have heq : realize (B*K r') u = realize B v := (realize_comp ..).trans (congrArg _ hu)
        have hG : G ≤ gs r' := Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨r',Finset.mem_univ _,rfl⟩))
        obtain ⟨W,hW,ha⟩ := cover r' u (heq.symm ▸ hv.trans_le hG)
        exact ⟨W,Finset.mem_biUnion.mpr ⟨r',Finset.mem_univ _,hW⟩,heq ▸ ha⟩

/-- Every real sublevel is a finite union of rational subspaces. No peak value
lies strictly between the threshold and a slightly larger threshold. -/
theorem finite_rational_sublevels (n : ℕ) (L : ℝ) :
    ∃ (s : Finset (Flat n)) (G : ℝ), L < G ∧
      ∀ a : Fin n → ℝ, (peak a < G ↔ ∃ W ∈ s, a ∈ W.space) ∧
        (peak a ≤ L ↔ ∃ W ∈ s, a ∈ W.space) := by
  obtain ⟨s,G,hG,safe,cover⟩ := sublevelCover n (1 : IMat n n) L
  refine ⟨s,G,hG,fun a => ?_⟩
  have hc : peak a < G → ∃ W ∈ s, a ∈ W.space := by simpa only [realize_one] using cover a
  have hs : (∃ W ∈ s, a ∈ W.space) → peak a ≤ L := by
    rintro ⟨W,hW,ha⟩; exact safe W hW a ha
  exact ⟨⟨hc,fun h => (hs h).trans_lt hG⟩,⟨fun h => hc (h.trans_lt hG),hs⟩⟩

/-- Every minimum is attained by strictly positive integer frequencies. -/
theorem integer_optimizer_exists (n : ℕ) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧ peak (ofNat b) = M n := by
  obtain ⟨s,G,hg,h⟩ := finite_rational_sublevels n (M n)
  have hn : (((fun a : Fin n → ℕ => peak (ofNat a)) '' {a | ∀ i, 0 < a i})).Nonempty :=
    ⟨_, fun _ => 1, (by intro i; exact Nat.zero_lt_one), rfl⟩
  rw [real_eq_integer] at hg
  obtain ⟨_,⟨b,hb,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn hg
  have hp : Positive (ofNat b) := by intro i; change (0:ℝ) < (b i : ℝ); exact_mod_cast hb i
  exact ⟨b,hb, le_antisymm ((h _).2.mpr ((h _).1.mp hlt)) (M_le_peak hp)⟩

theorem M_isAlgebraic (n : ℕ) : IsAlgebraic ℚ (M n) := by
  obtain ⟨a,-,ha⟩ := integer_optimizer_exists n
  rw [← ha]
  exact integer_peak_isAlgebraic a

/-- The complete qualitative classification, including incommensurate real input. -/
theorem minimizing_spaces (n : ℕ) :
    ∃ s : Finset (Flat n), ∀ a : Fin n → ℝ, Positive a →
      (peak a = M n ↔ ∃ W ∈ s, a ∈ W.space) := by
  obtain ⟨s,_,_,h⟩ := finite_rational_sublevels n (M n)
  refine ⟨s,fun a ha => ?_⟩
  exact ⟨fun e => (h a).2.mp e.le,fun hm => le_antisymm ((h a).2.mpr hm) (M_le_peak ha)⟩

end SinSum
