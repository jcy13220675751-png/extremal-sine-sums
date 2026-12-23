module

public import SinSum.FourFinite
public import Std.Data.TreeMap.Basic
public meta import SinSum.FourFinite
public meta import Std.Data.TreeMap.Basic
public meta import Batteries.Data.List.Basic
public meta import Lean

@[expose] public section

/-! Proposal generation uses a balanced tree, independently of the
list merges in the Laurent recurrence checked by the kernel. -/
namespace SinSum.FourFinite
open Lean Elab Command

private meta def cmp (a b : Quad) : Ordering :=
  if a == b then .eq else if lex a b then .lt else .gt
private meta abbrev Coeffs := Std.TreeMap Quad ℤ cmp

private meta def addWeight (t : Coeffs) (h : Quad) (v : ℤ) : Coeffs :=
  t.insert h (t.getD h 0 + v)

private meta def proposeWalk : ℕ → Coeffs
  | 0 => (∅ : Coeffs).insert 0 1
  | k+1 => Id.run do
    let mut t : Coeffs := ∅
    for (h,v) in (proposeWalk k).toList do
      for e in [e1,e2,e3,e4] do
        t := addWeight t (h+e) v
        t := addWeight t (h-e) (-v)
    return t

private meta def proposeMoment (j : ℕ) : Rows := Id.run do
  let mut t : Coeffs := ∅
  let sign : ℤ := (-1)^j
  for (h,v) in (proposeWalk (2*j)).toList do
    t := addWeight t h (25*sign*v)
  for (h,v) in (proposeWalk (2*(j-1))).toList do
    t := addWeight t h (576*sign*v)
  return t.toList

/-- Short literal lists keep the elaborated expression depth bounded. -/
private meta def quoteBlocks {α : Type} [ToExpr α] (l : List α) : Expr :=
  mkApp2 (mkConst ``List.flatten [0]) (toTypeExpr α) (toExpr (List.toChunks 64 l))

elab "proposedWalk4% " n:num : term =>
  pure (quoteBlocks (proposeWalk n.getNat).toList)
elab "proposedMoment4% " n:num : term =>
  pure (quoteBlocks (proposeMoment n.getNat))
elab "proposedNeg4% " n:num : term =>
  pure (quoteBlocks (((proposeMoment n.getNat).filter (fun r => r.2 < 0 && mixed r.1)).map Prod.fst))

private meta def proposePart (k mask : ℕ) : Rows := Id.run do
  let mut t : Coeffs := ∅
  for (h,v) in (proposeWalk (k-1)).toList do
    for (i,e) in ([e1,e2,e3,e4].zipIdx.map Prod.swap) do
      if mask.testBit i then
        t := addWeight t (h+e) v
        t := addWeight t (h-e) (-v)
  return t.toList

elab "proposedPart4% " k:num mask:num : term =>
  pure (quoteBlocks (proposePart k.getNat mask.getNat))

end SinSum.FourFinite
