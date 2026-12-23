import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Sparse Laurent coefficients and finite integer certificates for three sine terms. -/

namespace SinSum.ThreeFinite

abbrev Triple := ℤ × ℤ × ℤ
abbrev Rows := List (Triple × ℤ)

def dot (a b : Triple) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def cross (a b : Triple) : Triple :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)

def lex (a b : Triple) : Bool :=
  if a.1 == b.1 then (if a.2.1 == b.2.1 then a.2.2 < b.2.2 else a.2.1 < b.2.1)
  else a.1 < b.1

def mergeAux : ℕ → Rows → Rows → Rows
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, (a,u)::xs, (b,v)::ys =>
    if a == b then (a,u+v) :: mergeAux n xs ys
    else if lex a b then (a,u) :: mergeAux n xs ((b,v)::ys)
    else (b,v) :: mergeAux n ((a,u)::xs) ys

def mergeRows (xs ys : Rows) := mergeAux (xs.length + ys.length) xs ys

def scaleRows (k : ℤ) (xs : Rows) : Rows := xs.map (fun r => (r.1, k*r.2))
def translateRows (a : Triple) (xs : Rows) : Rows := xs.map (fun r => (r.1+a, r.2))

def evalRows {R : Type*} [Ring R] (er : Triple → R) : Rows → R
  | [] => 0
  | (a,u)::xs => (u:R) * er a + evalRows er xs

private theorem eval_append {R : Type*} [Ring R] (er : Triple → R) (xs ys : Rows) :
    evalRows er (xs ++ ys) = evalRows er xs + evalRows er ys := by
  induction xs with
  | nil => simp [evalRows]
  | cons r rs ih => rcases r with ⟨h,u⟩; simp [evalRows,ih,add_assoc]

private theorem eval_merge_aux {R : Type*} [Ring R] (er : Triple → R)
    (n : ℕ) (xs ys : Rows) :
    evalRows er (mergeAux n xs ys) = evalRows er xs + evalRows er ys := by
  induction n generalizing xs ys with
  | zero => exact eval_append er xs ys
  | succ n ih =>
    cases xs with
    | nil => simp [mergeAux,evalRows]
    | cons r xs =>
      cases ys with
      | nil => simp [mergeAux,evalRows]
      | cons s ys =>
        rcases r with ⟨a,u⟩
        rcases s with ⟨b,v⟩
        by_cases he : a = b
        · subst b; simp [mergeAux,evalRows,ih,add_mul,add_assoc,add_left_comm]
        · by_cases hl : lex a b
          all_goals simp [mergeAux,he,hl,evalRows,ih,add_assoc,add_left_comm]

theorem eval_mergeRows {R : Type*} [Ring R] (er : Triple → R) (xs ys : Rows) :
    evalRows er (mergeRows xs ys) = evalRows er xs + evalRows er ys :=
  eval_merge_aux er _ _ _

theorem eval_scaleRows {R : Type*} [Ring R] (er : Triple → R) (k : ℤ) (xs : Rows) :
    evalRows er (scaleRows k xs) = (k:R)*evalRows er xs := by
  induction xs with
  | nil => simp [evalRows,scaleRows]
  | cons r xs ih =>
    rcases r with ⟨h,u⟩
    change (↑(k*u):R)*er h + evalRows er (scaleRows k xs) = _
    simp [evalRows,ih,mul_add,mul_assoc]

theorem eval_translateRows {R : Type*} [Ring R] (er : Triple → R) (a : Triple) (xs : Rows) :
    evalRows er (translateRows a xs) = evalRows (fun h => er (h+a)) xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨h,u⟩
    change (u:R)*er (h+a) + evalRows er (translateRows a xs) = _
    rw [ih]; rfl

theorem eval_const_mul {R : Type*} [CommRing R] (er : Triple → R) (c : R) (xs : Rows) :
    evalRows (fun h => er h * c) xs = evalRows er xs * c := by
  induction xs with
  | nil => simp [evalRows]
  | cons r xs ih => rcases r with ⟨h,u⟩; simp [evalRows,ih,add_mul,mul_assoc]

def e1 : Triple := (1,0,0)
def e2 : Triple := (0,1,0)
def e3 : Triple := (0,0,1)

def stepAxis (a : Triple) (xs : Rows) : Rows :=
  mergeRows (translateRows a xs) (scaleRows (-1) (translateRows (-a) xs))

def walk : ℕ → Rows
  | 0 => [(0,1)]
  | k+1 =>
    let xs := walk k
    mergeRows (stepAxis e1 xs) (mergeRows (stepAxis e2 xs) (stepAxis e3 xs))

theorem walk_succ (k : ℕ) :
    walk (k+1) = mergeRows (stepAxis e1 (walk k))
      (mergeRows (stepAxis e2 (walk k)) (stepAxis e3 (walk k))) := rfl

def momentRows10 : Rows := mergeRows (scaleRows (-1) (walk 10)) (scaleRows (-16) (walk 8))
def portion (p : Triple → Bool) : Rows → ℤ := evalRows (fun a => if p a then 1 else 0)
def ct (a : Triple) (xs : Rows) : ℤ := portion (fun h => dot h a == 0) xs

def mixed (a : Triple) : Bool :=
  min a.1 (min a.2.1 a.2.2) < 0 && 0 < max a.1 (max a.2.1 a.2.2)

def negativeRows : List Triple :=
  (momentRows10.filter (fun r => r.2 < 0 && mixed r.1)).map Prod.fst

def sameLine (a b : Triple) : Bool := cross a b == 0

def orderedPositive (a : Triple) : Bool :=
  0 < a.1 && a.1 ≤ a.2.1 && a.2.1 ≤ a.2.2

def orientedCross (a b : Triple) : Triple :=
  let v := cross a b
  if v.1 < 0 then -v else v

def exceptional (a : Triple) : Bool :=
  ((a.2.1 == 2*a.1) && (a.2.2 == 5*a.1)) ||
  ((a.2.1 == 3*a.1) && (a.2.2 == 7*a.1)) ||
  ((a.2.1 == 7*a.1) && (a.2.2 == 9*a.1))

private theorem portion_le (p q : Triple → Bool) (xs : Rows)
    (hs : ∀ a, q a = true → p a = true)
    (hn : ∀ r ∈ xs, p r.1 = true → q r.1 = false → 0 ≤ r.2) :
    portion q xs ≤ portion p xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨a,v⟩
    have htail := ih (fun r hr => hn r (List.mem_cons_of_mem _ hr))
    change v*(if q a then 1 else 0) + portion q xs ≤
      v*(if p a then 1 else 0) + portion p xs
    apply add_le_add _ htail
    by_cases hq : q a = true
    · simp [hq,hs a hq]
    · by_cases hp : p a = true
      · simpa [hp,hq] using hn (a,v) (by simp) hp (Bool.eq_false_iff.mpr hq)
      · simp [hp,hq]

private theorem negative_witness (p q : Triple → Bool) (xs : Rows)
    (hs : ∀ a, q a = true → p a = true) (hsub : 0 < portion q xs)
    (hall : portion p xs ≤ 0) :
    ∃ r ∈ xs, p r.1 = true ∧ q r.1 = false ∧ r.2 < 0 := by
  classical
  by_contra h
  have hn (r) (hr : r ∈ xs) (hp : p r.1 = true) (hq : q r.1 = false) : 0 ≤ r.2 := by
    by_contra! hv
    exact h ⟨r,hr,hp,hq,hv⟩
  exact (not_lt_of_ge hall) (hsub.trans_le (portion_le p q xs hs hn))

private theorem mem_negative {r : Triple × ℤ} (h : r ∈ momentRows10)
    (hw : r.2 < 0) (hm : mixed r.1 = true) : r.1 ∈ negativeRows := by
  apply List.mem_map.mpr
  exact ⟨r, List.mem_filter.mpr ⟨h, by simp [hw,hm]⟩, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem constantTerm_origin : portion (· == 0) momentRows10 = 456876 := by decide +kernel

private def pairsList : List Triple :=
  negativeRows.flatMap fun h =>
    (negativeRows.map (orientedCross h)).filter orderedPositive


/-! The following quotations materialize *data*, never proofs. The two
finite covering tests and the equalities back to the walk are all kernel
checked. The balanced tree only makes membership testing faster. -/

private inductive RayTree where
  | empty
  | node (v : Triple) (left right : RayTree)
  deriving Lean.ToExpr

private def RayTree.nodes : RayTree → List Triple
  | .empty => []
  | .node x l r => x :: (l.nodes ++ r.nodes)

private def RayTree.has (v : Triple) : RayTree → Bool
  | .empty => false
  | .node x l r => if x == v then true else if lex v x then l.has v else r.has v

private theorem RayTree.mem_nodes {v : Triple} (tree : RayTree) (h : tree.has v = true) :
    v ∈ tree.nodes := by
  induction tree with
  | empty => simp [has] at h
  | node x l r il ir =>
    by_cases eq : x = v
    · simp [nodes,eq]
    · by_cases lt : lex v x
      · have hh : l.has v = true := by simpa [has,eq,lt] using h
        simp [nodes,il hh]
      · have hh : r.has v = true := by simpa [has,eq,lt] using h
        simp [nodes,ir hh]

private def balance : ℕ → List Triple → RayTree
  | 0, _ => .empty
  | _+1, [] => .empty
  | n+1, xs =>
    let i := xs.length / 2
    .node xs[i]! (balance n (xs.take i)) (balance n (xs.drop (i+1)))

private def treeData : RayTree :=
  balance 32 (pairsList.eraseDups.mergeSort lex)

open Lean Elab Command in
elab "fourierTableData%" : term => pure (toExpr momentRows10)
open Lean Elab Command in
elab "negativeTableData%" : term => pure (toExpr negativeRows)
open Lean Elab Command in
elab "candidateTreeData%" : term => pure (toExpr treeData)

private def table : Rows := fourierTableData%
private def neg : List Triple := negativeTableData%
private def tree : RayTree := candidateTreeData%
private def rays := tree.nodes

set_option maxRecDepth 100000
set_option maxHeartbeats 64000000
set_option Elab.async false

private theorem table_spec : table = momentRows10 := by decide +kernel
private theorem neg_spec : neg = negativeRows := by
  unfold negativeRows
  rw [← table_spec]
  decide +kernel

private def lineOK (h : Triple) : Bool := 0 < portion (sameLine h) table
private def pairOK (h : Triple) : Bool := neg.all fun g =>
  let v := orientedCross h g
  !orderedPositive v || tree.has v
private def rayOK (v : Triple) : Bool := exceptional v || 0 < ct v table

open Lean Elab Command in
elab "tripleChunk% " ident:ident off:num len:num : term => do
  let xs := if ident.getId.toString == "neg" then negativeRows else treeData.nodes
  pure (toExpr ((xs.drop off.getNat).take len.getNat))

/- Each independent certificate covers a handful of rows, which bounds
the size of any one kernel reduction. -/
open Lean Elab Command in
elab "verify_chunks " thm:ident tbl:ident pred:ident typ:ident : command => do
  let total := if typ.getId.toString == "neg" then negativeRows.length else treeData.nodes.length
  let size := 4
  let mut parts : Array (TSyntax `term) := #[]
  let mut proofs : Array (TSyntax `ident) := #[]
  for i in [:((total+size-1)/size)] do
    let ix := quote (i*size)
    let len := quote size
    let part ← `(tripleChunk% $typ $ix $len)
    let nm := mkIdent (Name.mkSimple (thm.getId.toString ++ "_block_" ++ toString i))
    elabCommand (← `(private theorem $nm : List.all $part $pred = true := by decide +kernel))
    parts := parts.push part
    proofs := proofs.push nm
  let mut proof ← `(rfl)
  for nm in proofs.reverse do
    proof ← `(Bool.and_eq_true_iff.mpr ⟨$nm, $proof⟩)
  elabCommand (← `(private theorem $thm : List.all $tbl $pred = true := by
    have hchunks : $tbl = List.flatten [$[$parts],*] := by decide +kernel
    rw [hchunks,List.all_flatten]
    exact $proof))

verify_chunks lines_checked neg lineOK neg
verify_chunks pairs_checked neg pairOK neg
verify_chunks rays_checked rays rayOK rays

theorem negative_pair (p : Triple → Bool) (hp0 : p 0 = true)
    (hmix : ∀ h, p h = true → h ≠ 0 → mixed h = true)
    (hline : ∀ h ∈ negativeRows, p h = true → ∀ g, sameLine h g = true → p g = true)
    (hct : portion p momentRows10 ≤ 0) :
    ∃ h ∈ negativeRows, ∃ g ∈ negativeRows,
      p h = true ∧ p g = true ∧ sameLine h g = false := by
  obtain ⟨r,hr,hpr,hor,hwr⟩ := negative_witness p (· == 0) momentRows10
    (by
      intro x hx
      have he : x = 0 := by simpa using hx
      simpa [he] using hp0)
    (by rw [constantTerm_origin]; decide) hct
  have hnr : r.1 ≠ 0 := by simpa using hor
  have hneg := mem_negative hr hwr (hmix _ hpr hnr)
  have hpos : 0 < portion (sameLine r.1) momentRows10 := by
    have ht := List.all_eq_true.mp lines_checked _ (neg_spec.symm ▸ hneg)
    simpa [lineOK,table_spec] using ht
  obtain ⟨s,hs,hps,hls,hws⟩ := negative_witness p (sameLine r.1) momentRows10
    (hline _ hneg hpr) hpos hct
  have hns : s.1 ≠ 0 := by
    intro hz
    simp [sameLine,cross,hz] at hls
  exact ⟨_,hneg,_,mem_negative hs hws (hmix _ hps hns),hpr,hps,hls⟩

theorem classify_pair {h g : Triple} (hh : h ∈ negativeRows) (hg : g ∈ negativeRows)
    (hs : orderedPositive (orientedCross h g) = true)
    (hb : ct (orientedCross h g) momentRows10 ≤ 0) :
    exceptional (orientedCross h g) = true := by
  have hmem := List.all_eq_true.mp pairs_checked _ (neg_spec.symm ▸ hh)
  have hv := List.all_eq_true.mp hmem _ (neg_spec.symm ▸ hg)
  have hv' : tree.has (orientedCross h g) = true := by simpa [hs] using hv
  have hh' := List.all_eq_true.mp rays_checked _ (RayTree.mem_nodes tree hv')
  simpa [rayOK,table_spec,not_lt.mpr hb] using hh'


end SinSum.ThreeFinite

