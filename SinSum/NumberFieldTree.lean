module

public import SinSum.AlgebraicTree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section

/-! Only the number fields Q(y) and Q(y,i) are needed in the finite descent. -/
open scoped Polynomial IntermediateField Matrix
open Polynomial IntermediateField
noncomputable section
namespace SinSum.Descent
open Mann

abbrev realLevelField (y : ℝ) := IntermediateField.adjoin ℚ ({y} : Set ℝ)
abbrev complexLevelField (y : ℝ) := IntermediateField.adjoin ℚ ({(y:ℂ),Complex.I} : Set ℂ)

def levelElement (y : ℝ) : realLevelField y :=
  ⟨y,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y)⟩

def imaginaryElement (y : ℝ) : complexLevelField y :=
  ⟨_,IntermediateField.mem_adjoin_pair_right ℚ (y:ℂ) Complex.I⟩

def levelInclusion (y : ℝ) : realLevelField y →+* complexLevelField y := by
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have incl : realLevelField y ≤ (complexLevelField y).comap f := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro t ht
    have ht' : t=y := Set.mem_singleton_iff.mp ht
    subst t
    exact IntermediateField.mem_adjoin_pair_left ℚ (y:ℂ) Complex.I
  exact (f.toRingHom.comp (realLevelField y).val.toRingHom).codRestrict (complexLevelField y)
    (fun t => incl t.property)

theorem number_fields_finite {y : ℝ} (hy : IsAlgebraic ℚ y) :
    FiniteDimensional ℚ (realLevelField y) ∧ FiniteDimensional ℚ (complexLevelField y) := by
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨X^2+1,?_,by simp [Complex.I_sq]⟩
    intro e
    have at0 := congrArg (fun p : ℚ[X] => p.eval 0) e
    norm_num at at0
  exact ⟨IntermediateField.adjoin.finiteDimensional hy.isIntegral,
    IntermediateField.finiteDimensional_adjoin_pair (hy.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)).isIntegral hI.isIntegral⟩

def NumberFieldTree {n : ℕ} (y : ℝ) (cs : List ℚ) (l u : ℚ) (h : CertifiedRoot cs l u) :=
  PowerTree (complexLevelField y).val.toRingHom (levelInclusion y) (imaginaryElement y)
    (levelElement y) cs l u h (1 : IMat n n)

theorem number_field_tree_iff_lower {n : ℕ} (hn : 0<n) {y : ℝ} (h0 : y≠0) {cs : List ℚ}
    {l u : ℚ} (h : CertifiedRoot cs l u) (sep : Grid.Isolates (coefficientPolynomial cs) y l u)
    (root : aeval (imaginaryValue y) (coefficientPolynomial cs)=0) :
    NumberFieldTree (n:=n) y cs l u h ↔ y≤M n := by
  have hc : levelElement y≠0 := fun he => h0 (congrArg Subtype.val he)
  exact power_tree_iff_lower hn (complexLevelField y).val.toRingHom (realLevelField y).val.toRingHom
    (levelInclusion y) (fun _ => rfl) (imaginaryElement y) rfl hc h sep root

/-- A positive integer tuple is optimal exactly when its finite univariate
critical value has an accepted tree with witnesses in these two number fields. -/
theorem optimizer_iff_number_field_tree {n : ℕ} (hn : 0<n) (b : Fin n → ℕ) (hb : ∀ i,0<b i) :
    let y := rootFormula b
    peak (ofNat b)=M n ↔ ∃ (cs : List ℚ) (l u : ℚ) (h : CertifiedRoot cs l u),
      Grid.Isolates (coefficientPolynomial cs) y l u ∧ aeval (imaginaryValue y) (coefficientPolynomial cs)=0 ∧
      NumberFieldTree (n:=n) y cs l u h := by
  intro y
  have he : y=peak (ofNat b) := rootFormula_eq_peak ⟨⟨0,hn⟩,hb _⟩
  have hp : Positive (ofNat b) := fun i => (Nat.cast_pos.mpr (hb i) : (0:ℝ)<(b i:ℝ))
  have h0 : y≠0 := he ▸ (peak_strictly_positive hn hp).ne'
  constructor
  · intro hM
    have alg : IsAlgebraic ℚ y := he ▸ integer_peak_isAlgebraic b
    obtain ⟨cs,l,u,sep,root,h⟩ := exists_certified_root alg h0
    exact ⟨cs,l,u,h,sep,root,(number_field_tree_iff_lower hn h0 h sep root).mpr (he.trans hM).le⟩
  · rintro ⟨cs,l,u,h,sep,root,tree⟩
    exact le_antisymm (by rw [←he]; exact (number_field_tree_iff_lower hn h0 h sep root).mp tree) (M_le_peak hp)

theorem exact_number_field_tree_exists {n : ℕ} (hn : 0<n) :
    ∃ b : Fin n → ℕ, (∀ i,0<b i) ∧ M n=rootFormula b ∧
      ∃ (cs : List ℚ) (l u : ℚ) (h : CertifiedRoot cs l u),
        Grid.Isolates (coefficientPolynomial cs) (rootFormula b) l u ∧
        aeval (imaginaryValue (rootFormula b)) (coefficientPolynomial cs)=0 ∧
        NumberFieldTree (n:=n) (rootFormula b) cs l u h := by
  obtain ⟨b,hb,hM⟩ := integer_optimizer_exists n
  exact ⟨b,hb,hM.symm.trans (rootFormula_eq_peak (a:=b) ⟨⟨0,hn⟩,hb _⟩).symm,
    (optimizer_iff_number_field_tree hn b hb).mp hM⟩

end SinSum.Descent
