import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Sparse signed Laurent coefficients for four integer or real frequencies. -/

namespace SinSum.FourFinite

abbrev Quad := ℤ × ℤ × ℤ × ℤ
abbrev Rows := List (Quad × ℤ)

def asVec (h : Quad) : Fin 4 → ℤ := ![h.1,h.2.1,h.2.2.1,h.2.2.2]
def dotR (a : Fin 4 → ℝ) (h : Quad) : ℝ :=
  (h.1:ℝ)*a 0 + h.2.1*a 1 + h.2.2.1*a 2 + h.2.2.2*a 3

def lex (a b : Quad) : Bool :=
  if a.1 == b.1 then
    if a.2.1 == b.2.1 then
      if a.2.2.1 == b.2.2.1 then a.2.2.2 < b.2.2.2 else a.2.2.1 < b.2.2.1
    else a.2.1 < b.2.1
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
def translateRows (a : Quad) (xs : Rows) : Rows := xs.map (fun r => (r.1+a, r.2))

def evalRows {R : Type*} [Ring R] (er : Quad → R) : Rows → R
  | [] => 0
  | (a,u)::xs => (u:R) * er a + evalRows er xs

private theorem eval_append {R : Type*} [Ring R] (er : Quad → R) (xs ys : Rows) :
    evalRows er (xs ++ ys) = evalRows er xs + evalRows er ys := by
  induction xs with
  | nil => simp [evalRows]
  | cons r rs ih => rcases r with ⟨h,u⟩; simp [evalRows,ih,add_assoc]

private theorem eval_merge_aux {R : Type*} [Ring R] (er : Quad → R)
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

theorem eval_mergeRows {R : Type*} [Ring R] (er : Quad → R) (xs ys : Rows) :
    evalRows er (mergeRows xs ys) = evalRows er xs + evalRows er ys :=
  eval_merge_aux er _ _ _

theorem eval_scaleRows {R : Type*} [Ring R] (er : Quad → R) (k : ℤ) (xs : Rows) :
    evalRows er (scaleRows k xs) = (k:R)*evalRows er xs := by
  induction xs with
  | nil => simp [evalRows,scaleRows]
  | cons r xs ih =>
    rcases r with ⟨h,u⟩
    change (↑(k*u):R)*er h + evalRows er (scaleRows k xs) = _
    simp [evalRows,ih,mul_add,mul_assoc]

theorem eval_translateRows {R : Type*} [Ring R] (er : Quad → R) (a : Quad) (xs : Rows) :
    evalRows er (translateRows a xs) = evalRows (fun h => er (h+a)) xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨h,u⟩
    change (u:R)*er (h+a) + evalRows er (translateRows a xs) = _
    rw [ih]; rfl

theorem eval_const_mul {R : Type*} [CommRing R] (er : Quad → R) (c : R) (xs : Rows) :
    evalRows (fun h => er h * c) xs = evalRows er xs * c := by
  induction xs with
  | nil => simp [evalRows]
  | cons r xs ih => rcases r with ⟨h,u⟩; simp [evalRows,ih,add_mul,mul_assoc]

def e1 : Quad := (1,0,0,0)
def e2 : Quad := (0,1,0,0)
def e3 : Quad := (0,0,1,0)
def e4 : Quad := (0,0,0,1)

def stepAxis (a : Quad) (xs : Rows) : Rows :=
  mergeRows (translateRows a xs) (scaleRows (-1) (translateRows (-a) xs))

def walk : ℕ → Rows
  | 0 => [(0,1)]
  | k+1 =>
    let xs := walk k
    mergeRows (mergeRows (stepAxis e1 xs) (stepAxis e2 xs))
      (mergeRows (stepAxis e3 xs) (stepAxis e4 xs))

theorem walk_succ (k : ℕ) : walk (k+1) =
    mergeRows (mergeRows (stepAxis e1 (walk k)) (stepAxis e2 (walk k)))
      (mergeRows (stepAxis e3 (walk k)) (stepAxis e4 (walk k))) := rfl

/-- Test 25(2F)^(2j) − 576(2F)^(2j−2); parity factors convert Laurent powers to sine powers. -/
def momentRows (j : ℕ) : Rows := mergeRows
  (scaleRows (25*(-1)^j) (walk (2*j))) (scaleRows (576*(-1)^j) (walk (2*(j-1))))

def portion (p : Quad → Bool) : Rows → ℤ := evalRows (fun a => if p a then 1 else 0)

def mixed (a : Quad) : Bool :=
  min a.1 (min a.2.1 (min a.2.2.1 a.2.2.2)) < 0 &&
    0 < max a.1 (max a.2.1 (max a.2.2.1 a.2.2.2))

def negativeRows (j : ℕ) : List Quad :=
  ((momentRows j).filter (fun r => r.2 < 0 && mixed r.1)).map Prod.fst

def sameLine (a b : Quad) : Bool :=
  (a.1*b.2.1 == b.1*a.2.1) && (a.1*b.2.2.1 == b.1*a.2.2.1) &&
  (a.1*b.2.2.2 == b.1*a.2.2.2) && (a.2.1*b.2.2.1 == b.2.1*a.2.2.1) &&
  (a.2.1*b.2.2.2 == b.2.1*a.2.2.2) && (a.2.2.1*b.2.2.2 == b.2.2.1*a.2.2.2)

/-- The equal-magnitude direction needs the twelfth-order test; the other nine need the sixth. -/
def nextOrder (a : Quad) : ℕ :=
  if a.1.natAbs == a.2.1.natAbs && a.1.natAbs == a.2.2.1.natAbs &&
      a.1.natAbs == a.2.2.2.natAbs then 6 else 3

def canonicalFirst : List Quad :=
  [(-4,0,1,1),(-3,-1,0,2),(-3,-1,1,1),(-3,0,0,1),(-2,-2,1,1),
   (-2,-1,-1,2),(-2,-1,0,1),(-2,0,0,1),(-1,-1,-1,1),(-1,-1,0,1)]

theorem mem_negative {j : ℕ} {r : Quad × ℤ} (h : r ∈ momentRows j)
    (hw : r.2 < 0) (hm : mixed r.1 = true) : r.1 ∈ negativeRows j := by
  apply List.mem_map.mpr
  exact ⟨r,List.mem_filter.mpr ⟨h,by simp [hw,hm]⟩,rfl⟩

private theorem portion_le (p q : Quad → Bool) (xs : Rows)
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

theorem negative_witness (p q : Quad → Bool) (xs : Rows)
    (hs : ∀ a, q a = true → p a = true) (hsub : 0 < portion q xs)
    (hall : portion p xs ≤ 0) :
    ∃ r ∈ xs, p r.1 = true ∧ q r.1 = false ∧ r.2 < 0 := by
  classical
  by_contra h
  have hn (r) (hr : r ∈ xs) (hp : p r.1 = true) (hq : q r.1 = false) : 0 ≤ r.2 := by
    by_contra! hv
    exact h ⟨r,hr,hp,hq,hv⟩
  exact (not_lt_of_ge hall) (hsub.trans_le (portion_le p q xs hs hn))

end SinSum.FourFinite
