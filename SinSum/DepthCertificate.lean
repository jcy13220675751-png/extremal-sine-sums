import SinSum.DescentComplete

/-! Dimension-one cutoff for the finite hyperplane descent.

The depth counts hyperplane edges. Nodes in one variable use the two possible
orientations of their column and the finite univariate critical-value formula.
The resulting certificate trees are complete for algebraic lower bounds. -/
open scoped BigOperators Matrix
namespace SinSum.Descent
namespace Depth

/-- The candidate of a positive orientation of a one-column matrix. -/
def lineTuple {n : ℕ} (B : IMat n 1) (e : ℤ) : Fin n → ℕ :=
  fun i => (B i 0 * e).toNat

/-- Test the two unit directions. An orientation with empty positive part
contributes no condition. -/
def LineBase {n : ℕ} (B : IMat n 1) (c : ℝ) : Prop :=
  ∀ e ∈ ([1,-1] : List ℤ), Positive (intFreq B (fun _ => e)) → c ≤ rootFormula (lineTuple B e)

private theorem line_peak {n : ℕ} (hn : 0<n) (B : IMat n 1) (e : ℤ)
    (h : Positive (intFreq B (fun _ => e))) :
    peak (intFreq B (fun _ => e)) = rootFormula (lineTuple B e) := by
  have hp (i : Fin n) : 0 < B i 0 * e := by
    have hi := h i
    simpa only [intFreq,Matrix.mulVec,dotProduct,Fin.sum_univ_one,Int.cast_pos] using hi
  have he : intFreq B (fun _ => e) = ofNat (lineTuple B e) := by
    funext i
    simp only [intFreq,Matrix.mulVec,dotProduct,Fin.sum_univ_one,ofNat,lineTuple]
    exact_mod_cast (Int.toNat_of_nonneg (hp i).le).symm
  rw [he]
  apply (rootFormula_eq_peak _).symm
  refine ⟨⟨0,hn⟩,?_⟩
  unfold lineTuple
  have := hp ⟨0,hn⟩
  omega

/-- Every admissible integer direction on a line is a positive multiple of
one of the two tested orientations. -/
theorem lineBase_iff {n : ℕ} (hn : 0<n) (B : IMat n 1) (c : ℝ) :
    LineBase B c ↔ ∀ z, Positive (intFreq B z) → c ≤ peak (intFreq B z) := by
  constructor
  · intro h z hp
    have oriented (e k : ℤ) (he : e ∈ ([1,-1] : List ℤ)) (hk : 0<k)
        (hz : z 0=k*e) : c ≤ peak (intFreq B z) := by
      have hk' : (0:ℝ)<k := by exact_mod_cast hk
      have scale : intFreq B z = (fun i => (k:ℝ)*intFreq B (fun _ => e) i) := by
        funext i
        simp only [intFreq,Matrix.mulVec,dotProduct,Fin.sum_univ_one,hz,Int.cast_mul]
        ring
      have hepos : Positive (intFreq B (fun _ => e)) := by
        intro i
        have hi := hp i
        rw [scale] at hi
        exact (mul_pos_iff_of_pos_left hk').mp hi
      rw [scale,peak_scale _ hk'.ne',line_peak hn B e hepos]
      exact h e he hepos
    rcases lt_trichotomy (z 0) 0 with hneg | hzero | hpos
    · exact oriented (-1) (-(z 0)) (by simp) (by omega) (by ring)
    · have hi := hp ⟨0,hn⟩
      simp [intFreq,Matrix.mulVec,dotProduct,hzero] at hi
    · exact oriented 1 (z 0) (by simp) hpos (by ring)
  · intro h e _ he
    rw [←line_peak hn B e he]
    exact h _ he

/-- Nonempty-dimensional hyperplane certificates with a direct univariate
leaf. A split can only start at dimension at least two. -/
inductive Tree {n : ℕ} (c : ℝ) : {d : ℕ} → IMat n d → Type where
  | line {B : IMat n 1} (base : LineBase B c) : Tree c B
  | modular {d} {B : IMat n (d+2)}
      (leaf : LocalDigits.coneListCheck B (Mann.sineCatalogue B (Mann.sineMinpoly c) c)=false) :
      Tree c B
  | split {d} {B : IMat n (d+2)} (cuts : List (Cut (d+1))) (generic : Generic B c cuts)
      (children : (j : Fin cuts.length) → Tree c (B*cutMatrix (cuts.get j).row (cuts.get j).pivot)) :
      Tree c B

/-- Maximum number of child edges along a branch. A split with no children
has depth zero. -/
def Tree.depth {n d : ℕ} {c : ℝ} {B : IMat n d} (t : Tree c B) : ℕ :=
  match t with
  | .line _ | .modular _ => 0
  | .split cuts _ children => Finset.univ.sup (fun j : Fin cuts.length => (children j).depth+1)

theorem Tree.depth_le {n d : ℕ} {c : ℝ} {B : IMat n d} (t : Tree c B) :
    t.depth ≤ d-1 := by
  induction t with
  | line _ => simp [depth]
  | modular _ => simp [depth]
  | split cuts _ children ih =>
    simp only [depth]
    apply Finset.sup_le
    intro j _
    have := ih j
    omega

theorem Tree.arithmetic {n d : ℕ} (hn : 0<n) {c : ℝ} (hc : c≠0) (ha : IsAlgebraic ℚ c)
    {B : IMat n d} (t : Tree c B) : ArithmeticTree c B := by
  induction t with
  | line base => exact ArithmeticTree.complete hn hc ha _ ((lineBase_iff hn _ c).mp base)
  | modular leaf => exact .modular leaf
  | split cuts generic children ih =>
    refine .split cuts generic ?_
    intro h hm
    obtain ⟨j,rfl⟩ := List.get_of_mem hm
    exact ih j

theorem prune {n : ℕ} (hn : 0<n) {c : ℝ} (hc : c≠0) (ha : IsAlgebraic ℚ c)
    {d : ℕ} {B : IMat n (d+1)} (t : ArithmeticTree c B) : Nonempty (Tree c B) := by
  induction d with
  | zero =>
    exact ⟨.line ((lineBase_iff hn B c).mpr (t.toLowerTree hc ha).sound)⟩
  | succ d ih =>
    cases t with
    | modular leaf => exact ⟨.modular leaf⟩
    | split cuts generic children =>
      exact ⟨.split cuts generic (fun j => Classical.choice (ih (children _ (List.get_mem cuts j))))⟩

/-- At the original identity matrix, a lower bound admits a complete
finite certificate of hyperplane-edge depth at most n−1, and conversely. -/
theorem depth_bounded_iff_lower {n : ℕ} (hn : 0<n) {c : ℝ} (hc : c≠0) (ha : IsAlgebraic ℚ c) :
    (∃ t : Tree c (1 : IMat n n), t.depth ≤ n-1) ↔ c ≤ M n := by
  constructor
  · rintro ⟨t,_⟩
    exact (tree_iff_lower hn hc ha).mp (t.arithmetic hn hc ha)
  · intro h
    cases n with
    | zero => omega
    | succ d =>
      obtain ⟨t⟩ := prune hn hc ha ((tree_iff_lower hn hc ha).mpr h)
      exact ⟨t,t.depth_le⟩

theorem optimizer_iff_depth_bounded {n : ℕ} (hn : 0<n) (b : Fin n → ℕ) (hb : ∀ i, 0<b i) :
    peak (ofNat b)=M n ↔ ∃ t : Tree (rootFormula b) (1 : IMat n n), t.depth ≤ n-1 := by
  have hp : Positive (ofNat b) := fun i => (Nat.cast_pos.mpr (hb i) : (0:ℝ)<(b i:ℝ))
  rw [rootFormula_eq_peak (a:=b) ⟨⟨0,hn⟩,hb _⟩,
    depth_bounded_iff_lower hn (peak_strictly_positive hn hp).ne' (integer_peak_isAlgebraic b)]
  exact ⟨Eq.le,fun h => le_antisymm h (M_le_peak hp)⟩

/-- The exact original optimum admits a depth-bounded certificate together
with a positive integer tuple attaining its value. -/
theorem exact_certificate_at_depth {n : ℕ} (hn : 0<n) :
    ∃ b : Fin n → ℕ, (∀ i, 0<b i) ∧ peak (ofNat b)=M n ∧
      ∃ t : Tree (M n) (1 : IMat n n), t.depth ≤ n-1 := by
  obtain ⟨b,hb,he⟩ := integer_optimizer_exists n
  have hr : rootFormula b=M n := (rootFormula_eq_peak (a:=b) ⟨⟨0,hn⟩,hb _⟩).trans he
  exact ⟨b,hb,he,hr ▸ (optimizer_iff_depth_bounded hn b hb).mp he⟩

end Depth
end SinSum.Descent
