module

public import SinSum.ChartSlice
public import SinSum.TwoTorusAvoidance
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-! Returning from a finite algebraic slice to a primitive admissible circle. -/
open scoped BigOperators
open Set
noncomputable section
namespace SinSum.Elimination
open Torsion

def complexPhase (x : UnitAddCircle) : ℂ := ((AddCircle.toCircle x : Circle) : ℂ)

theorem complexPhase_injective : Function.Injective complexPhase :=
  Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

theorem complexPhase_pow (m : ℕ) (x : UnitAddCircle) :
    complexPhase ((m:ℤ) • x) = complexPhase x^m := by
  rw [natCast_zsmul]
  have he := AddCircle.toCircle_addChar.map_nsmul_eq_pow m x
  change (↑(AddCircle.toCircle (m • x)) : ℂ) = _
  change AddCircle.toCircle (m • x) = AddCircle.toCircle x^m at he
  rw [he]
  rfl

def slicePhase {d : ℕ} (m : Fin d → ℕ) (s : Fin 2 → UnitAddCircle) : Fin (d+1) → UnitAddCircle :=
  Fin.cons (s 0) (fun j => (m j:ℤ) • s 1)

def liftDirection {d : ℕ} (m : Fin d → ℕ) (e : Fin 2 → ℤ) : Fin (d+1) → ℤ :=
  Fin.cons (e 0) (fun j => (m j:ℤ)*e 1)

theorem slice_continuous {d : ℕ} (m : Fin d → ℕ) : Continuous (slicePhase m) := by
  apply continuous_pi
  intro i
  refine Fin.cases (continuous_apply 0) (fun j => ?_) i
  exact (continuous_zsmul (m j:ℤ)).comp (continuous_apply 1)

private theorem lift_primitive {d : ℕ} (m : Fin (d+1) → ℕ) (hm : m 0=1)
    (e : Fin 2 → ℤ) (he : Primitive e) : Primitive (liftDirection m e) := by
  obtain ⟨w,hw⟩ := he
  refine ⟨Fin.cons (w 0) (Fin.cons (w 1) 0),?_⟩
  simpa [Fin.sum_univ_succ,liftDirection,hm] using hw

private theorem slice_direction {d : ℕ} (m : Fin d → ℕ) (e : Fin 2 → ℤ) (t : UnitAddCircle) :
    slicePhase m (fun i => e i • t) = fun i => (liftDirection m e i) • t := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [slicePhase,liftDirection,mul_smul]

/-- Injectivity of the compact phase parametrization transfers finiteness of
the complex algebraic slice to the actual set of maximizing torus phases. -/
theorem phase_slice_finite {d : ℕ} (m : Fin d → ℕ) (Z : ℂ → (Fin d → ℂ) → Prop)
    (hfin : {s : ℂ × ℂ | s.2 ≠ 0 ∧ Z s.1 (fun i => s.2 ^ (m i))}.Finite)
    (f : C(Fin (d+1) → UnitAddCircle, ℝ)) (c : ℝ)
    (hz : ∀ θ, f θ=c → Z (complexPhase (θ 0)) (fun i => complexPhase (θ i.succ))) :
    {s : Fin 2 → UnitAddCircle | f (slicePhase m s)=c}.Finite := by
  let φ (s : Fin 2 → UnitAddCircle) := (complexPhase (s 0),complexPhase (s 1))
  have hi : Function.Injective φ := by
    intro a b h
    funext i
    fin_cases i
    · exact complexPhase_injective (congrArg Prod.fst h)
    · exact complexPhase_injective (congrArg Prod.snd h)
  apply (hfin.preimage hi.injOn).subset
  intro s hs
  refine ⟨?_,?_⟩
  · exact Circle.coe_ne_zero _
  · have he := hz (slicePhase m s) hs
    simpa only [φ,slicePhase,Fin.cons_zero,Fin.cons_succ,complexPhase_pow] using he

/-- A finite maximizing set on a primitive monomial slice gives a strict
improvement in the original positive cone when the reference coordinate
circle avoids all torsion maximizing phases. -/
theorem strict_improvement_of_finite_slice {n d : ℕ} (m : Fin (d+1) → ℕ) (hm : m 0=1)
    (A : Fin n → Fin (d+2) → ℤ) (ha : ∀ j,0<A j 0)
    (f : C(Fin (d+2) → UnitAddCircle,ℝ)) (c : ℝ)
    (hmax : ∀ θ, f θ ≤ c) (hfin : {s | f (slicePhase m s)=c}.Finite)
    (href : ∀ t : UnitAddCircle, (∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) →
      f (Fin.cons t (fun _ => 0)) ≠ c) :
    ∃ w : Fin (d+2) → ℤ, Primitive w ∧ (∀ j,0 < ∑ i, A j i*w i) ∧
      ∃ b < c, ∀ t : UnitAddCircle, f (fun i => w i • t) ≤ b := by
  classical
  let P (j : Fin n) : Fin 2 → ℤ := ![A j 0,∑ i, A j i.succ*(m i:ℤ)]
  let e : Fin 2 → ℤ := ![1,0]
  have ep : Primitive e := ⟨![1,0],by simp [e,Fin.sum_univ_two]⟩
  have heC (j : Fin n) : 0 < ∑ i, P j i*e i := by simpa [P,e,Fin.sum_univ_two] using ha j
  let F : C(Fin 2 → UnitAddCircle,ℝ) := f.comp ⟨_,slice_continuous m⟩
  let S := hfin.toFinset
  have him (s : Fin 2 → UnitAddCircle) : F s=c ↔ s∈S := by simp [S,F]
  have avoid (s) (hs : s∈S) (hT : torsionPoint s) : ¬ liesOn e s := by
    rintro ⟨t,ht⟩
    obtain ⟨N,hN,hNt⟩ := hT
    have he0 : t=s 0 := by simpa [e] using ht 0
    have he1 : (0:UnitAddCircle)=s 1 := by simpa [e] using ht 1
    have atref : slicePhase m s=Fin.cons t (fun _ => 0) := by simp [slicePhase,he0,← he1]
    exact href t ⟨N,hN,he0 ▸ hNt 0⟩ (by rw [← atref]; exact (him s).mpr hs)
  obtain ⟨w,hw,hpos,b,hb,hval⟩ := finite_two_torus_strict_improvement P e ep heC F c S
    (fun t => hmax _) (fun s => (him s).mp) avoid
  refine ⟨liftDirection m w,lift_primitive m hm w hw,?_,b,hb,?_⟩
  · intro j
    have h := hpos j
    simp only [P,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Finset.sum_mul] at h
    rw [Fin.sum_univ_succ]
    simpa only [liftDirection,Fin.cons_zero,Fin.cons_succ,mul_assoc] using h
  · intro t
    rw [← slice_direction m w t]
    exact hval t

end SinSum.Elimination
