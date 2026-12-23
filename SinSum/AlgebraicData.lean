module

public import SinSum.Structure
public import Mathlib.Topology.Instances.Rat

@[expose] public section

noncomputable section
open Set Polynomial
open scoped Polynomial BigOperators

namespace SinSum

/-- An isolating interval and polynomial, with their uniqueness specification. -/
theorem M_isolated (n : ℕ) :
    ∃ (p : ℚ[X]) (l u : ℚ), p ≠ 0 ∧ (l:ℝ) < M n ∧ M n < (u:ℝ) ∧
      aeval (M n) p = 0 ∧ ∀ y : ℝ, (l:ℝ) < y → y < (u:ℝ) → aeval y p = 0 → y = M n := by
  obtain ⟨p,hp,hy⟩ := M_isAlgebraic n
  let other := p.rootSet ℝ \ {M n}
  have hopen : IsOpen otherᶜ := ((p.rootSet_finite ℝ).subset
    (show other ⊆ p.rootSet ℝ from Set.diff_subset)).isClosed.isOpen_compl
  have hmem : M n ∈ otherᶜ := by simp [other]
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hopen (M n) hmem
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (sub_lt_self (M n) he)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (lt_add_of_pos_right (M n) he)
  refine ⟨p,l,u,hp,hl',hu,hy,fun y hly hyu hroot => ?_⟩
  by_contra hne
  have hother : y ∈ other := ⟨(mem_rootSet_of_ne hp).mpr hroot,hne⟩
  apply hball _ hother
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem clear_positive {n : ℕ} (a : Fin n → ℚ)
    (ha : ∀ i, (0:ℝ)<(a i:ℝ)) :
    ∃ (d : ℝ) (b : Fin n → ℕ), 0 < d ∧ (∀ i, 0 < b i) ∧ ofNat b = d • (fun i => (a i:ℝ)) := by
  classical
  let D : ℕ := ∏ i, (a i).den
  have hd : 0 < D := Finset.prod_pos (fun i _ => (a i).pos)
  let K (i : Fin n) : ℕ := ∏ j ∈ Finset.univ.erase i, (a j).den
  have hK (i : Fin n) : K i * (a i).den = D := by
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  let z (i : Fin n) : ℤ := (K i:ℤ) * (a i).num
  have hz (i : Fin n) : (z i:ℝ) = D * (a i:ℝ) := by
    rw [Rat.cast_def,← hK i]
    simp only [z,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    field_simp
  have hpos (i : Fin n) : 0 < z i := by
    exact_mod_cast (hz i).symm ▸ (mul_pos (show (0:ℝ)<D by exact_mod_cast hd) (ha i))
  refine ⟨D,fun i => (z i).toNat,by exact_mod_cast hd,fun i => ?_,?_⟩
  · change 0 < (z i).toNat
    have := hpos i
    omega
  funext i
  change ((z i).toNat:ℝ) = D*(a i:ℝ)
  exact (show ((z i).toNat:ℝ)=(z i:ℝ) by exact_mod_cast Int.toNat_of_nonneg (hpos i).le).trans (hz i)

/-- Every rational linear space meeting the positive orthant contains a positive
integer vector. This applies to each individual member of the minimizing family. -/
theorem Flat.positive_integer {n : ℕ} (W : Flat n) (ha : ∃ a ∈ W.space, Positive a) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧ ofNat b ∈ W.space := by
  obtain ⟨a,hw,ha⟩ := ha
  obtain ⟨v,rfl⟩ := (W.mem_space a).mp hw
  let U : Set (Fin W.1 → ℝ) := {w | Positive (realize W.2 w)}
  have hopen : IsOpen U := by
    change IsOpen {w : Fin W.1 → ℝ | ∀ i, 0 < ∑ j, (W.2 i j:ℝ)*w j}
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop))
  have hd : DenseRange (Pi.map (fun _ : Fin W.1 => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hd.exists_mem_open hopen ⟨v,ha⟩
  let b (i : Fin n) : ℚ := ∑ j, (W.2 i j:ℚ)*q j
  have he : (fun i => (b i:ℝ)) = realize W.2 (Pi.map (fun _ => ((↑):ℚ→ℝ)) q) := by
    funext i
    simp [b,realize,Matrix.mulVec,dotProduct,Pi.map]
  have hp : ∀ i, (0:ℝ)<(b i:ℝ) := by change Positive (fun i => (b i:ℝ)); rwa [he]
  obtain ⟨d,c,_,hc,heq⟩ := clear_positive b hp
  refine ⟨c,hc,heq ▸ W.space.smul_mem d ?_⟩
  rw [he]
  exact (W.mem_space _).mpr ⟨_,rfl⟩

theorem minimizing_spaces_with_witnesses (n : ℕ) :
    ∃ s : Finset (Flat n),
      (∀ W ∈ s, ∃ b : Fin n → ℕ, (∀ i, 0 < b i) ∧ ofNat b ∈ W.space ∧ peak (ofNat b) = M n) ∧
      ∀ a : Fin n → ℝ, Positive a → (peak a = M n ↔ ∃ W ∈ s, a ∈ W.space) := by
  classical
  obtain ⟨s,hs⟩ := minimizing_spaces n
  let t := s.filter (fun W => ∃ a ∈ W.space, Positive a)
  refine ⟨t,?_,?_⟩
  · intro W hW
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hW
    obtain ⟨b,hb,hi⟩ := W.positive_integer hp
    have ha : Positive (ofNat b) := by intro i; change (0:ℝ)<(b i:ℝ); exact_mod_cast hb i
    exact ⟨b,hb,hi,(hs _ ha).mpr ⟨W,hm,hi⟩⟩
  · intro a ha
    rw [hs a ha]
    exact ⟨fun ⟨W,hW,hm⟩ => ⟨W,Finset.mem_filter.mpr ⟨hW,a,hm,ha⟩,hm⟩,
      fun ⟨W,hW,hm⟩ => ⟨W,(Finset.mem_filter.mp hW).1,hm⟩⟩

end SinSum
