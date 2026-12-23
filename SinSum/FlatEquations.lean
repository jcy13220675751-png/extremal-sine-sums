module

public import SinSum.MatrixModel

@[expose] public section

/-! Integer equations for a flat given by its integer columns. -/
noncomputable section
open scoped BigOperators Matrix
namespace SinSum.Flat

def tailMatrix {n d : ℕ} (B : IMat n (d+1)) : IMat n d :=
  fun i j => B i j.succ

private theorem realize_head {n d : ℕ} (B : IMat n (d+1)) (x : Fin (d+1) → ℝ) (i : Fin n) :
    realize B x i = (B i 0:ℝ)*x 0 + realize (tailMatrix B) (Fin.tail x) i := by
  simp [realize,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,tailMatrix,Fin.tail]

def eliminated {n d : ℕ} (B : IMat n (d+1)) (p : Fin n) : IMat n d :=
  fun i j => B p 0 * B i j.succ - B i 0 * B p j.succ

def subtractPivot {n d : ℕ} (B : IMat n (d+1)) (p : Fin n) (a : Fin n → ℝ) :=
  fun i => (B p 0 : ℝ)*a i - (B i 0 : ℝ)*a p

private theorem eliminated_eval {n d : ℕ} (B : IMat n (d+1)) (p : Fin n)
    (y : Fin d → ℝ) (i : Fin n) :
    realize (eliminated B p) y i = (B p 0 : ℝ)*realize (tailMatrix B) y i -
      (B i 0 : ℝ)*realize (tailMatrix B) y p := by
  simp [realize,Matrix.mulVec,dotProduct,eliminated,tailMatrix,sub_mul,
    Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

private theorem eliminate_first {n d : ℕ} (B : IMat n (d+1)) (p : Fin n)
    (hp : B p 0 ≠ 0) (a : Fin n → ℝ) :
    (∃ x, realize B x = a) ↔ ∃ y, realize (eliminated B p) y = subtractPivot B p a := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨Fin.tail x,?_⟩
    funext i
    rw [eliminated_eval,subtractPivot,realize_head B x i,realize_head B x p]
    ring
  · rintro ⟨y,hy⟩
    have hpR : (B p 0:ℝ) ≠ 0 := by exact_mod_cast hp
    refine ⟨Fin.cons ((a p-realize (tailMatrix B) y p)/(B p 0:ℝ)) y,?_⟩
    funext i
    rw [realize_head]
    simp only [Fin.cons_zero,Fin.tail_cons]
    have he := congrFun hy i
    rw [eliminated_eval] at he
    change _ = (B p 0:ℝ)*a i-(B i 0:ℝ)*a p at he
    field_simp
    linarith

def pullRow {n d : ℕ} (B : IMat n (d+1)) (p : Fin n) (h : Fin n → ℤ) :
    Fin n → ℤ := fun j => B p 0 * h j - if j = p then ∑ i, h i * B i 0 else 0

private theorem pullRow_eval {n d : ℕ} (B : IMat n (d+1)) (p : Fin n)
    (h : Fin n → ℤ) (a : Fin n → ℝ) :
    (∑ j, ((pullRow B p h j : ℤ):ℝ)*a j) =
      ∑ j, (h j:ℝ)*subtractPivot B p a j := by
  classical
  have point (j : Fin n) : ((pullRow B p h j : ℤ):ℝ)*a j =
      (h j:ℝ)*((B p 0:ℝ)*a j) -
        (if j=p then (∑ i, (h i:ℝ)*(B i 0:ℝ))*a j else 0) := by
    by_cases hj : j=p <;> simp [pullRow,hj] <;> ring
  simp_rw [point]
  simp [subtractPivot,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]

private theorem matrix_equations {n d : ℕ} (B : IMat n d) :
    ∃ S : Finset (Fin n → ℤ), ∀ a : Fin n → ℝ,
      (∃ x, realize B x = a) ↔ ∀ h ∈ S, (∑ i, (h i:ℝ)*a i) = 0 := by
  classical
  induction d with
  | zero =>
    let row (j : Fin n) := fun i : Fin n => if i=j then (1:ℤ) else 0
    refine ⟨Finset.univ.image row,?_⟩
    intro a
    constructor
    · rintro ⟨x,rfl⟩ h _
      simp [realize,Matrix.mulVec,dotProduct]
    · intro h
      refine ⟨0,?_⟩
      funext i
      have hi := h (row i) (Finset.mem_image_of_mem row (Finset.mem_univ i))
      simpa [row,ite_mul,realize,Matrix.mulVec,dotProduct] using hi.symm
  | succ d ih =>
    by_cases hk : ∃ p, B p 0 ≠ 0
    · obtain ⟨p,hp⟩ := hk
      obtain ⟨s,hs⟩ := ih (eliminated B p)
      refine ⟨s.image (pullRow B p),?_⟩
      intro a
      rw [eliminate_first B p hp, hs]
      constructor
      · intro hx g hg
        obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hg
        rw [pullRow_eval]; exact hx h hh
      · intro hx h hh
        rw [← pullRow_eval]
        exact hx _ (Finset.mem_image_of_mem _ hh)
    · push_neg at hk
      obtain ⟨s,hs⟩ := ih (tailMatrix B)
      refine ⟨s,?_⟩
      intro a
      rw [← hs]
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨Fin.tail x, funext fun i => by simp [realize_head B x i,hk]⟩
      · rintro ⟨y,rfl⟩
        exact ⟨Fin.cons 0 y, funext fun i => by simp [realize_head,hk]⟩

/-- Every integer-column flat admits finitely many homogeneous integer row equations. -/
theorem exists_integer_equations {n : ℕ} (W : Flat n) :
    ∃ S : Finset (Fin n → ℤ), ∀ a : Fin n → ℝ, a ∈ W.space ↔
      ∀ h ∈ S, (∑ i, (h i:ℝ)*a i) = 0 :=
  matrix_equations W.2

/-- A finite family admits one common bound on the ℓ¹ lengths of its equations. -/
theorem exists_uniform_equations {n : ℕ} (F : Finset (Flat n)) :
    ∃ R : ℕ, ∀ W ∈ F, ∃ S : Finset (Fin n → ℤ),
      (∀ h ∈ S, (∑ i, (h i).natAbs) ≤ R) ∧
      ∀ a : Fin n → ℝ, a ∈ W.space ↔ ∀ h ∈ S, (∑ i, (h i:ℝ)*a i) = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert W F _ ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := exists_integer_equations W
    let len (h : Fin n → ℤ) := ∑ i, (h i).natAbs
    refine ⟨max r (s.sup len),?_⟩
    intro V hV
    rcases Finset.mem_insert.mp hV with rfl|hf
    · exact ⟨s,fun h hh => (Finset.le_sup (f := len) hh).trans (le_max_right _ _),hs⟩
    · obtain ⟨t,ht,he⟩ := hr V hf
      exact ⟨t,fun h hh => (ht h hh).trans (le_max_left _ _),he⟩

end SinSum.Flat
