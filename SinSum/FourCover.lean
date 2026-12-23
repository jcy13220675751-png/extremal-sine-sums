module

public import SinSum.FourPlane
public import SinSum.FourScreenData

@[expose] public section

namespace SinSum.FourCover
open FourPlane FourFinite FourScreen FourCutoff

/-- A single lookup identifies the arithmetic witness for each pair of rows.
    Codes 1 through 8 give a nonnegative linear combination of the rows.
    Larger codes give a plane and two coordinate permutations. -/
def net (h g : Quad) (i : Fin 4) (sg : ℤ) (j : Fin 4) : ℤ :=
  (sg*asVec g i)*asVec h j + (-(sg*asVec h i))*asVec g j

def z4 (h A : Fin 4 → ℤ) : ℤ :=
  h 0*A 0 + h 1*A 1 + h 2*A 2 + h 3*A 3

private theorem z4_eq (h A : Fin 4 → ℤ) : z4 h A = zdot h A := by
  simp [z4,zdot,Fin.sum_univ_four]

def chosen (k : ℕ) : Plane := planes.getD k plane0

def basisOK (h g : Quad) (P : Plane) (p t : ℕ) : Bool :=
  let e := permAt p
  let f := permAt t
  let A := P.A ∘ e
  let B := P.B ∘ e
  let H := asVec h
  let G := asVec g
  decide (z4 H A = 0 ∧ z4 H B = 0 ∧ z4 G A = 0 ∧ z4 G B = 0 ∧
    minor A B (f 0) (f 1) ≠ 0 ∧ minor H G (f 2) (f 3) ≠ 0)

def coverOK (h g : Quad) (k : ℕ) : Bool :=
  if k = 0 then sameLine h g
  else if k ≤ 8 then
    let i : Fin 4 := ⟨((k-1)/2)%4, Nat.mod_lt _ (by decide)⟩
    let s : ℤ := if (k-1)%2 = 0 then 1 else -1
    decide ((∀ j, 0 ≤ net h g i s j) ∧ ∃ j, 0 < net h g i s j)
  else
    let c := k-9
    basisOK h g (chosen (c/576)) ((c/24)%24) (c%24)

private theorem chosen_mem (k : ℕ) : chosen k ∈ planes := by
  by_cases hk : k < planes.length
  · simp [chosen,List.getD, List.getElem?_eq_getElem hk]
  · have he : planes[k]? = none := List.getElem?_eq_none (le_of_not_gt hk)
    simp only [chosen,List.getD,he,Option.getD_none]
    have hz : plane0 ∈ group0 := .head _
    simp only [planes,List.mem_append]
    tauto

theorem covered_of_check {a : Fin 4 → ℝ} (ha : Positive a) {h g : Quad}
    (hh : dotR a h = 0) (hg : dotR a g = 0) (indep : sameLine h g = false)
    {k : ℕ} (hc : coverOK h g k = true) :
    ∃ P ∈ planes, ∃ (e : Equiv.Perm (Fin 4)) (r s : ℝ), a ∘ e = linearInput P.A P.B r s := by
  unfold coverOK at hc
  split at hc
  · simp_all
  split at hc
  · dsimp only at hc
    have good := of_decide_eq_true hc
    let j : Fin 4 := ⟨((k-1)/2)%4, Nat.mod_lt _ (by decide)⟩
    let sg : ℤ := if (k-1)%2 = 0 then 1 else -1
    exfalso
    exact impossible_of_nonnegative_row ha ((rdot_quad h a).trans hh) ((rdot_quad g a).trans hg)
      (sg * asVec g j) (-(sg * asVec h j)) good.1 good.2
  · let c := k-9
    let P := chosen (c/576)
    let e := Equiv.ofBijective (permAt ((c/24)%24)) (permAt_bij _)
    let f := Equiv.ofBijective (permAt (c%24)) (permAt_bij _)
    change basisOK h g P ((c/24)%24) (c%24) = true at hc
    obtain ⟨hA,hB,gA,gB,mp,mq⟩ := of_decide_eq_true hc
    obtain ⟨r,s,hs⟩ := basis_of_minors
      ((z4_eq _ _).symm.trans hA) ((z4_eq _ _).symm.trans hB)
      ((z4_eq _ _).symm.trans gA) ((z4_eq _ _).symm.trans gB) f mp mq
      ((rdot_quad h a).trans hh) ((rdot_quad g a).trans hg)
    refine ⟨P, chosen_mem _, e.symm, r,s,?_⟩
    funext i
    have he := congrFun hs (e.symm i)
    change a (e.symm i) = r*P.A (e (e.symm i)) + s*P.B (e (e.symm i)) at he
    simpa [linearInput] using he

def checkChunk (h : Quad) : List Quad → ℕ → Bool
  | [], _ => true
  | g :: gs, z => coverOK h g (z % 262144) && checkChunk h gs (z / 262144)

theorem chunk_sound {h : Quad} {gs : List Quad} {z : ℕ} (hc : checkChunk h gs z = true) :
    ∀ g ∈ gs, ∃ k, coverOK h g k = true := by
  induction gs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [checkChunk, Bool.and_eq_true] at hc
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_,hc.1⟩
    · exact ih hc.2 g hg

theorem append_sound {h : Quad} {l r : List Quad}
    (hl : ∀ g ∈ l, ∃ k, coverOK h g k = true)
    (hr : ∀ g ∈ r, ∃ k, coverOK h g k = true) :
    ∀ g ∈ l++r, ∃ k, coverOK h g k = true := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hl g) (hr g)

end SinSum.FourCover
