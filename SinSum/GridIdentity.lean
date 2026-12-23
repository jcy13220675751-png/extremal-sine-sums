module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Tactic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Rat.Encodable

@[expose] public section

/-! An executable rational-grid polynomial identity check. A degree-D expression needs
only D+1 rational coordinate values. The proof uses the finite Schwartz--Zippel bound. -/
namespace SinSum.IdentityGrid
open MvPolynomial
open scoped BigOperators

inductive Term (σ : Type) where
  | c (q : ℚ)
  | x (i : σ)
  | add (a b : Term σ)
  | sub (a b : Term σ)
  | mul (a b : Term σ)
  deriving Repr

namespace Term
variable {σ : Type}

/-- Prefix notation over rational constants, variables, and binary operators. -/
def prefixCode : Term σ → List (ℚ ⊕ σ ⊕ ℕ)
  | .c q => [.inl q]
  | .x i => [.inr (.inl i)]
  | .add a b => .inr (.inr 0) :: (a.prefixCode ++ b.prefixCode)
  | .sub a b => .inr (.inr 1) :: (a.prefixCode ++ b.prefixCode)
  | .mul a b => .inr (.inr 2) :: (a.prefixCode ++ b.prefixCode)

/-- Read from right to left, storing completed subexpressions on a stack. -/
def readToken : (ℚ ⊕ σ ⊕ ℕ) → List (Term σ) → List (Term σ)
  | .inl q, s => .c q :: s
  | .inr (.inl i), s => .x i :: s
  | .inr (.inr 0), a :: b :: s => .add a b :: s
  | .inr (.inr 1), a :: b :: s => .sub a b :: s
  | .inr (.inr 2), a :: b :: s => .mul a b :: s
  | _, _ => []

theorem read_prefix (a : Term σ) (s : List (Term σ)) :
    a.prefixCode.foldr readToken s = a :: s := by
  induction a generalizing s <;> simp_all [prefixCode, List.foldr_append, readToken]

instance [Encodable σ] : Encodable (Term σ) :=
  Encodable.ofLeftInjection prefixCode (fun ts => (ts.foldr readToken []).head?)
    (by intro a; simp [read_prefix])

def eval {R : Type*} [CommRing R] [Algebra ℚ R] (v : σ → R) : Term σ → R
  | .c q => algebraMap ℚ R q
  | .x i => v i
  | .add a b => a.eval v + b.eval v
  | .sub a b => a.eval v - b.eval v
  | .mul a b => a.eval v * b.eval v

noncomputable def poly (a : Term σ) : MvPolynomial σ ℝ := a.eval X

theorem eval_poly (a : Term σ) (v : σ→ℝ) : MvPolynomial.eval v a.poly = a.eval v := by
  induction a <;> simp_all [poly,eval,IsScalarTower.algebraMap_eq ℚ ℝ (MvPolynomial σ ℝ),
    MvPolynomial.algebraMap_eq]

def degree : Term σ → ℕ
  | .c _ => 0
  | .x _ => 1
  | .add a b | .sub a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

theorem degree_bound (a : Term σ) : a.poly.totalDegree ≤ a.degree := by
  induction a with
  | c q => simp [poly,eval,degree,IsScalarTower.algebraMap_eq ℚ ℝ (MvPolynomial σ ℝ),
      MvPolynomial.algebraMap_eq]
  | x i => simp [poly,eval,degree]
  | add a b ha hb => exact (totalDegree_add _ _).trans (max_le_max ha hb)
  | sub a b ha hb => exact (totalDegree_sub _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (totalDegree_mul _ _).trans (add_le_add ha hb)

theorem eval_cast (a : Term σ) (v : σ→ℚ) :
    ((a.eval v : ℚ):ℝ) = a.eval (fun i => (v i:ℝ)) := by
  induction a <;> simp_all [eval]

def zeroCheck [Fintype σ] [DecidableEq σ] (a : Term σ) : Bool :=
  decide (∀ v : σ → Fin (a.degree+1), a.eval (fun i => ((v i).val:ℚ))=0)

theorem zeroCheck_iff [Fintype σ] [DecidableEq σ] (a : Term σ) :
    a.zeroCheck=true ↔ ∀ v : σ→ℝ, a.eval v=0 := by
  classical
  simp only [zeroCheck,decide_eq_true_eq]
  constructor
  · intro h v
    suffices hp : a.poly=0 by rw [←eval_poly,hp,map_zero]
    by_contra hp
    let e := Fintype.equivFin σ
    let P := renameEquiv ℝ e a.poly
    have hn : P≠0 := (map_ne_zero_iff _ (renameEquiv ℝ e).injective).mpr hp
    let f : Fin (a.degree+1) ↪ ℝ := ⟨fun j => (j.val:ℝ),fun j k hk => Fin.ext (by change (j.val:ℝ)=(k.val:ℝ) at hk; exact_mod_cast hk)⟩
    let S := Finset.univ.map f
    have card : S.card=a.degree+1 := by simp [S]
    have hit (g : Fin (Fintype.card σ)→ℝ) (hg : g∈Fintype.piFinset (fun _ => S)) :
        MvPolynomial.eval g P=0 := by
      have hm (i : σ) : ∃ u : Fin (a.degree+1), f u = g (e i) := by
        have hi := Fintype.mem_piFinset.mp hg (e i)
        simpa [S] using hi
      choose u hu using hm
      change MvPolynomial.eval g (rename e a.poly)=0
      rw [eval_rename,eval_poly]
      have hv : (g ∘ e) = fun i => ((u i).val:ℝ) := funext (fun i => (hu i).symm)
      rw [hv]
      simpa using (a.eval_cast (fun i => ((u i).val:ℚ))).symm.trans (by exact_mod_cast h u)
    have hs := schwartz_zippel_totalDegree hn S
    rw [Finset.filter_true_of_mem hit,Fintype.card_piFinset] at hs
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,card] at hs
    have hpos : (0:NNRat) < (a.degree+1:ℕ) := by positivity
    rw [div_self (pow_ne_zero _ hpos.ne'),one_le_div₀ hpos] at hs
    have hd : P.totalDegree≤a.degree := (totalDegree_renameEquiv e a.poly).le.trans a.degree_bound
    have hc : a.degree+1 ≤ P.totalDegree := by exact_mod_cast hs
    omega
  · intro h v
    have he := a.eval_cast (fun i => ((v i).val:ℚ))
    rw [h] at he
    exact_mod_cast he

end Term
end SinSum.IdentityGrid
