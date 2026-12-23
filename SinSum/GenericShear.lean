module
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Order.Filter.FilterProduct
public import SinSum.SineSlice

@[expose] public section
open Filter MvPolynomial
open scoped BigOperators
noncomputable section
namespace SinSum

/-- If every projected tuple satisfies some fixed relation among each
coordinate-deleted subtuple after one common multiplicative shear,
the projected set lies in a proper hypersurface. -/
theorem projection_by_shear {d : ℕ} (v : Fin (d+1) → ℤ)
    (h_ind : ∀ {E : Type} [Field E] [Algebra ℂ E]
      {z y : Fin (d+1) → E} {x : E}, (∀ i, z i = y i * x ^ (-(v i))) →
      AlgebraicIndependent ℂ z → ∃ i : Fin (d+1),
        AlgebraicIndependent ℂ (fun j : Fin d => y (i.succAbove j)))
    (Z : ℂ → (Fin (d+1) → ℂ) → Prop)
    (R : Fin (d+1) → MvPolynomial (Fin d) ℂ) (hR : ∀ i, R i ≠ 0)
    (hZ : ∀ x z, Z x z → ∃ y : Fin (d+1) → ℂ,
      (∀ i, z i = y i * x ^ (-(v i))) ∧
      ∀ i : Fin (d+1), eval (fun j => y (i.succAbove j)) (R i) = 0) :
    ∃ Q : MvPolynomial (Fin (d+1)) ℂ, Q ≠ 0 ∧ ∀ x z, Z x z → eval z Q = 0 := by
  classical
  by_contra! h
  let T := {p : MvPolynomial (Fin (d+1)) ℂ // p ≠ 0}
  let I := Finset T
  have witness (s : I) : ∃ x : ℂ, ∃ z y : Fin (d+1) → ℂ,
      (∀ i, z i = y i * x ^ (-(v i))) ∧
      (∀ i : Fin (d+1), eval (fun j => y (i.succAbove j)) (R i) = 0) ∧
      ∀ p ∈ s, eval z p.val ≠ 0 := by
    have hne : (∏ p ∈ s, p.val) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => p.property)
    obtain ⟨x,z,hz,hn⟩ := h _ hne
    obtain ⟨y,he,hr⟩ := hZ _ _ hz
    rw [map_prod] at hn
    exact ⟨x,z,y,he,hr,Finset.prod_ne_zero_iff.mp hn⟩
  choose x z y hs using witness
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter I)
  let E := Germ (U : Filter I) ℂ
  let ψ : ℂ →+* E := (Germ.coeRingHom (U : Filter I)).comp (Pi.constRingHom I ℂ)
  let : Algebra ℂ E := ψ.toAlgebra
  have ev {ι : Type} (a : I → ι → ℂ) (p : MvPolynomial ι ℂ) :
      aeval (fun i => (Germ.ofFun (fun s => a s i) : E)) p =
        (Germ.ofFun (fun s => eval (a s) p) : E) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [aeval_C,eval_C]; rfl
    | add p q hp hq => simp only [map_add,hp,hq]; rfl
    | mul_X p i hp => simp only [map_mul,hp,aeval_X,eval_X]; rfl
  let z' := fun i => (Germ.ofFun (fun s => z s i) : E)
  let y' := fun i => (Germ.ofFun (fun s => y s i) : E)
  let x' : E := Germ.ofFun x
  have hz : AlgebraicIndependent ℂ z' := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra hn
    rw [show z' = (fun i => (Germ.ofFun (fun s => z s i) : E)) from rfl, ev] at hp
    have he : ∀ᶠ s in (U : Filter I), eval (z s) p = 0 := Germ.coe_eq.mp hp
    let t : T := ⟨p,hn⟩
    obtain ⟨s,heq,hmem⟩ := (he.and ((eventually_ge_atTop ({t} : I)).filter_mono hU)).exists
    exact (hs s).2.2 t (hmem (Finset.mem_singleton_self _)) heq
  have he : ∀ i, z' i = y' i * x' ^ (-(v i)) := by
    intro i
    have eq : (fun s => z s i) = (fun s => y s i) * x ^ (-(v i)) :=
      funext (fun s => (hs s).1 i)
    unfold z' y' x'
    rw [eq]
    rfl
  obtain ⟨i,hi⟩ := h_ind he hz
  apply hR i
  apply algebraicIndependent_iff.mp hi
  refine (ev (fun s j => y s (i.succAbove j)) (R i)).trans ?_
  exact Germ.coe_eq.mpr (Eventually.of_forall fun s => (hs s).2.1 i)

end SinSum
