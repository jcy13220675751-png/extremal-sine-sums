import SinSum.CoeffCode
import SinSum.RationalTorsion
import SinSum.DescentComplete

/-! Finite lower-bound trees with executable modular leaves for all nonzero algebraic real levels. -/
open scoped BigOperators Matrix Polynomial
open Polynomial Set
namespace SinSum.Mann

/-- Every nonzero algebraic level admits the finite rational input consumed by the executable checker. -/
theorem exists_certified_root {y : ℝ} (hy : IsAlgebraic ℚ y) (hy0 : y≠0) :
    ∃ (cs : List ℚ) (l u : ℚ), Grid.Isolates (coefficientPolynomial cs) y l u ∧
      aeval (imaginaryValue y) (coefficientPolynomial cs)=0 ∧ CertifiedRoot cs l u := by
  obtain ⟨p,hp,hroot⟩ := imaginary_algebraic hy
  let S := {s : ℝ | aeval (imaginaryValue s) p=0}
  have inj : Function.Injective imaginaryValue := by
    intro a b he; exact Complex.ofReal_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) he)
  have hS : S.Finite := ((p.rootSet_finite ℂ).preimage inj.injOn).subset
    (fun s hs => (mem_rootSet_of_ne hp).mpr hs)
  let others := S \ {y}
  have hopen : IsOpen othersᶜ := (hS.subset (show others ⊆ S from Set.diff_subset)).isClosed.isOpen_compl
  have hmem : y ∈ othersᶜ := by simp [others]
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hopen y hmem
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (sub_lt_self y he)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (lt_add_of_pos_right y he)
  have uniq (s : ℝ) (hs : s ∈ S) (h1 : y-e<s) (h2 : s<y+e) : s=y := by
    by_contra hne
    apply hball (a := s) _ (show s ∈ others from ⟨hs,hne⟩)
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]; constructor <;> linarith
  have iso : Grid.Isolates p y l u := by
    refine ⟨by exact_mod_cast (hl'.trans hu),?_,?_,?_⟩
    · intro hz; exact hl'.ne (uniq _ hz hl (hl'.trans hu |>.trans hu'))
    · intro hz; exact hu.ne' (uniq _ hz (hl.trans (hl'.trans hu)) hu')
    · intro s hz; constructor
      · rintro ⟨a,b⟩; exact uniq s hz (hl.trans a) (b.trans hu')
      · rintro rfl; exact ⟨hl',hu⟩
  obtain ⟨cs,rfl⟩ := exists_coefficients p
  exact ⟨cs,l,u,iso,hroot, ⟨y,iso,hy0,hroot⟩⟩

end SinSum.Mann

namespace SinSum.Descent
open Mann LocalDigits

/-- The split verifier is an independent input. Modular leaves use just rational polynomial
and interval data together with their erased validity proof. -/
inductive RationalTree {n : ℕ} (cs : List ℚ) (l u : ℚ) (h : CertifiedRoot cs l u)
    (splitTest : (d : ℕ) → IMat n (d+1) → List (Cut d) → Prop) : {d : ℕ} → IMat n d → Prop where
  | modular {d} {B : IMat n d} (leaf : torsionAvoidanceCheck B cs l u h = false) :
      RationalTree cs l u h splitTest B
  | split {d} {B : IMat n (d+1)} (cuts : List (Cut d)) (accepted : splitTest d B cuts)
      (children : ∀ k ∈ cuts, RationalTree cs l u h splitTest (B*cutMatrix k.row k.pivot)) :
      RationalTree cs l u h splitTest B

theorem rationalTree_iff {n d : ℕ} {y : ℝ} (ha : IsAlgebraic ℚ y) (hy0 : y≠0)
    {cs : List ℚ} {l u : ℚ} (h : CertifiedRoot cs l u) (sep : Grid.Isolates (coefficientPolynomial cs) y l u)
    (hy : aeval (imaginaryValue y) (coefficientPolynomial cs)=0)
    (splitTest : (k : ℕ) → IMat n (k+1) → List (Cut k) → Prop)
    (hs : ∀ {k} (B : IMat n (k+1)) (cuts : List (Cut k)), splitTest k B cuts ↔ Generic B y cuts)
    (B : IMat n d) : RationalTree cs l u h splitTest B ↔ ArithmeticTree y B := by
  have heq {r : ℕ} (A : IMat n r) :
      torsionAvoidanceCheck A cs l u h=false ↔ coneListCheck A (sineCatalogue A (sineMinpoly y) y)=false :=
    (torsionAvoidanceCheck_all A cs l u h sep hy).trans (all_circles_hit_iff A y hy0 ha).symm
  constructor
  · intro tree
    induction tree with
    | @modular d A hleaf => exact .modular ((heq A).mp hleaf)
    | @split d A cuts hg children ih => exact .split cuts ((hs A cuts).mp hg) ih
  · intro tree
    induction tree with
    | @modular d A hleaf => exact .modular ((heq A).mpr hleaf)
    | @split d A cuts hg children ih => exact .split cuts ((hs A cuts).mpr hg) ih

/-- A single set of rational data works at every node of the entire finite lower-bound proof. -/
theorem rational_tree_for_every_lower {n : ℕ} (hn : 0<n) {y : ℝ} (hy0 : y≠0) (ha : IsAlgebraic ℚ y) :
    ∃ (cs : List ℚ) (l u : ℚ) (h : CertifiedRoot cs l u), Grid.Isolates (coefficientPolynomial cs) y l u ∧
      (RationalTree cs l u h (fun _ B cuts => Generic B y cuts) (1 : IMat n n) ↔ y ≤ M n) := by
  obtain ⟨cs,l,u,sep,hy,h⟩ := exists_certified_root ha hy0
  exact ⟨cs,l,u,h,sep,(rationalTree_iff ha hy0 h sep hy _ (fun _ _ => Iff.rfl) _).trans (tree_iff_lower hn hy0 ha)⟩
end SinSum.Descent
