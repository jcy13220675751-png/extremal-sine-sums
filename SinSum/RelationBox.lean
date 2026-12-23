import SinSum.ConstantTerm

/-! A uniform constructive box for every finite system of bounded integer relations.
Reading ordinary binary digits preserves a finite table of truncated scalar products. -/

open scoped BigOperators
namespace SinSum.Moments

theorem shorten_fold {S D : Type*} [Fintype S] (step : S → D → S) (s : S) (w : List D) :
    ∃ v : List D, v.length < Fintype.card S ∧ v.foldl step s = w.foldl step s := by
  classical
  let P (l : ℕ) := ∃ v : List D, v.length = l ∧ v.foldl step s = w.foldl step s
  have hx : ∃ l, P l := ⟨w.length, w, rfl, rfl⟩
  obtain ⟨u, hu, hreach⟩ := Nat.find_spec hx
  refine ⟨u, ?_, hreach⟩
  by_contra! hbig
  let states (i : Fin (u.length + 1)) := (u.take i.val).foldl step s
  have hc : Fintype.card S < Fintype.card (Fin (u.length+1)) := by simp; omega
  obtain ⟨i,j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt states hc
  have cut (i j : Fin (u.length+1)) (hlt : i < j) (he : states i = states j) : False := by
    let v := u.take i.val ++ u.drop j.val
    have hv : v.foldl step s = u.foldl step s := by
      dsimp [v]
      rw [List.foldl_append]
      change (u.drop j.val).foldl step (states i) = _
      rw [he]
      change (u.drop j.val).foldl step ((u.take j.val).foldl step s) = _
      rw [← List.foldl_append, List.take_append_drop]
    have hlen : v.length < Nat.find hx := by
      rw [← hu]
      simp only [v, List.length_append, List.length_take, List.length_drop]
      have hi := i.isLt
      have hj := j.isLt
      change i.val < j.val at hlt
      omega
    exact (Nat.find_min hx hlen) ⟨v,rfl,hv.trans hreach⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact cut i j hij heq
  · exact cut j i hji heq.symm

abbrev Digit (n : ℕ) := Fin n → Fin 2

private def addDigit {n : ℕ} (a : Fin n → ℕ) (d : Digit n) : Fin n → ℕ :=
  fun i => 2*a i + (d i).val

private def evalBits {n : ℕ} (w : List (Digit n)) : Fin n → ℕ := w.foldl addDigit 0

private theorem encode {n : ℕ} (k : ℕ) (a : Fin n → ℕ) (ha : ∀ i, a i < 2^k) :
    ∃ w : List (Digit n), evalBits w = a := by
  induction k generalizing a with
  | zero =>
    refine ⟨[], ?_⟩
    funext i
    change 0 = a i
    have h := ha i
    simpa using (Nat.eq_zero_of_le_zero (by simpa using h : a i ≤ 0)).symm
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih (fun i => a i / 2) (fun i => by
      have h := ha i
      change a i / 2 < 2^k
      rw [pow_succ] at h
      omega)
    let d : Digit n := fun i => ⟨a i % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨u++[d], ?_⟩
    have he : evalBits (u++[d]) = addDigit (evalBits u) d := by simp [evalBits]
    rw [he,hu]
    funext i
    dsimp [addDigit,d]
    omega

private theorem evalBits_lt {n : ℕ} (w : List (Digit n)) (i : Fin n) :
    evalBits w i < 2^w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [evalBits]
  | append_singleton u d ih =>
    have he : evalBits (u++[d]) = addDigit (evalBits u) d := by simp [evalBits]
    rw [he]
    simp only [List.length_append,List.length_singleton,pow_succ,addDigit]
    have hd := (d i).isLt
    omega

abbrev Form (n R : ℕ) := Fin n → Set.Icc (-(R:ℤ)) (R:ℤ)
abbrev Register (n R : ℕ) := Set.Icc (-((n*R:ℕ):ℤ)-1) (((n*R:ℕ):ℤ)+1)
abbrev State (n R : ℕ) := Form n R → Register n R

private def clip (C : ℕ) (z : ℤ) : ℤ := max (-(C:ℤ)-1) (min ((C:ℤ)+1) z)

private theorem clip_step (C : ℕ) (x y : ℤ) (hy : -(C:ℤ) ≤ y ∧ y ≤ C) :
    clip C (2 * clip C x + y) = clip C (2*x+y) := by
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

private theorem clip_zero (C : ℕ) (z : ℤ) : clip C z = 0 ↔ z = 0 := by
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

def relationDot {n : ℕ} (h : Fin n → ℤ) (a : Fin n → ℕ) : ℤ := ∑ i, h i * a i

private def state {n : ℕ} (R : ℕ) (a : Fin n → ℕ) : State n R := fun h =>
  ⟨clip (n*R) (relationDot (fun i => h i) a),
    le_max_left .., max_le (by omega) (min_le_left ..)⟩

private def transition {n R : ℕ} (s : State n R) (d : Digit n) : State n R := fun h =>
  ⟨clip (n*R) (2*(s h).val + relationDot (fun i => h i) (fun i => (d i).val)),
    le_max_left .., max_le (by omega) (min_le_left ..)⟩

private theorem state_step {n R : ℕ} (a : Fin n → ℕ) (d : Digit n) :
    state R (addDigit a d) = transition (state R a) d := by
  funext h
  apply Subtype.ext
  have hd (i : Fin n) : -(R:ℤ) ≤ (h i).val * (d i : ℕ) ∧ (h i).val * (d i : ℕ) ≤ R := by
    have h1 := (h i).property
    have h2 := (d i).isLt
    rcases (show (d i).val = 0 ∨ (d i).val = 1 by omega) with hz | ho
    · simp [hz]
    · rw [ho]; simp only [Nat.cast_one,mul_one]; exact ⟨h1.1,h1.2⟩
  have hy : -((n*R:ℕ):ℤ) ≤ relationDot (fun i => (h i).val) (fun i => (d i).val) ∧
      relationDot (fun i => (h i).val) (fun i => (d i).val) ≤ ((n*R:ℕ):ℤ) := by
    constructor
    · simpa [relationDot] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hd i).1)
    · simpa [relationDot] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hd i).2)
  have hs : relationDot (fun i => (h i).val) (addDigit a d) =
      2 * relationDot (fun i => (h i).val) a + relationDot (fun i => (h i).val) (fun i => (d i).val) := by
    simp only [relationDot,addDigit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change clip _ (relationDot _ (addDigit a d)) = clip _ (2*clip _ _ + _)
  rw [hs,clip_step _ _ _ hy]

private theorem fold_state {n R : ℕ} (w : List (Digit n)) (a : Fin n → ℕ) :
    state R (w.foldl addDigit a) = w.foldl transition (state R a) := by
  induction w generalizing a with
  | nil => rfl
  | cons d w ih => simp only [List.foldl_cons]; rw [ih,state_step]

/-- Maximum frequency needed to preserve every integer relation with coefficients in [-R,R]. -/
def relationHeight (n R : ℕ) := 2^(Fintype.card (State n R))

theorem relation_compression {n : ℕ} (a : Fin n → ℕ) (R : ℕ) :
    ∃ b : Fin n → ℕ, (∀ i, b i < relationHeight n R) ∧
      ∀ h : Fin n → ℤ, (∀ i, -(R:ℤ) ≤ h i ∧ h i ≤ R) →
        (relationDot h a = 0 ↔ relationDot h b = 0) := by
  classical
  obtain ⟨w,hw⟩ := encode (∑ i, a i) a (fun i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
      (Nat.lt_two_pow_self))
  obtain ⟨v,hlen,hv⟩ := shorten_fold (@transition n R) (state R 0) w
  have hstate : state R (evalBits v) = state R a := by
    rw [← hw]
    exact (fold_state v 0).trans (hv.trans (fold_state w 0).symm)
  refine ⟨evalBits v, fun i => (evalBits_lt v i).trans_le ?_, ?_⟩
  · exact Nat.pow_le_pow_right (by decide) hlen.le
  · intro h hh
    let h' : Form n R := fun i => ⟨h i, hh i⟩
    have he := congrArg Subtype.val (congrFun hstate h')
    change clip (n*R) (relationDot h (evalBits v)) = clip (n*R) (relationDot h a) at he
    rw [← clip_zero (n*R) (relationDot h a), ← clip_zero (n*R) (relationDot h (evalBits v)),he]

/-- A closed expression for the number-of-states height. -/
theorem relationHeight_eq (n R : ℕ) :
    relationHeight n R = 2^((2*(n*R)+3)^((2*R+1)^n)) := by
  simp only [relationHeight, State, Form, Register, Fintype.card_fun, Fintype.card_Icc,
    Int.card_Icc, Fintype.card_fin]
  congr 1
  congr 1 <;> congr 1 <;> omega

private def shifted {n : ℕ} (h : Fin n → ℤ) (i : Fin n) (e : ℤ) : Fin n → ℤ :=
  fun j => h j + if j=i then e else 0

private theorem shifted_dot {n : ℕ} (a : Fin n → ℕ) (h : Fin n → ℤ) (i : Fin n) (e : ℤ) :
    relationDot (shifted h i e) a = relationDot h a + e * a i := by
  simp [relationDot, shifted, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem walks_congr {n : ℕ} {a b : Fin n → ℕ} {R : ℕ}
    (hrel : ∀ h : Fin n → ℤ, (∀ i, -(R:ℤ) ≤ h i ∧ h i ≤ R) →
        (relationDot h a = 0 ↔ relationDot h b = 0))
    (s : ℕ) (h : Fin n → ℤ) (hs : ∀ i, -(R:ℤ)+s ≤ h i ∧ h i ≤ (R:ℤ)-s) :
    signedWalk a s (relationDot h a) = signedWalk b s (relationDot h b) := by
  induction s generalizing h with
  | zero =>
    have he := hrel h (by simpa using hs)
    simp only [signedWalk, he]
  | succ s ih =>
    simp only [signedWalk]
    apply Finset.sum_congr rfl
    intro i _
    have hb (e : ℤ) (he : -1 ≤ e ∧ e ≤ 1) (j : Fin n) :
        -(R:ℤ)+s ≤ shifted h i e j ∧ shifted h i e j ≤ (R:ℤ)-s := by
      have hj := hs j
      dsimp [shifted]
      split <;> omega
    have h1 := ih (shifted h i (-1)) (hb _ (by norm_num))
    have h2 := ih (shifted h i 1) (hb _ (by norm_num))
    simp only [shifted_dot, neg_one_mul, one_mul, ← sub_eq_add_neg] at h1 h2
    rw [h1,h2]

/-- All integer tuples have positive, bounded replacements with exactly the same even moment. -/
theorem evenMoment_compression {n r : ℕ} (hr : 0 < r)
    (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ b : Fin n → ℕ, (∀ i, 0 < b i ∧ b i < relationHeight n (2*r)) ∧
      evenMoment b r = evenMoment a r := by
  obtain ⟨b,hb,hrel⟩ := relation_compression a (2*r)
  refine ⟨b, fun i => ⟨?_,hb i⟩, ?_⟩
  · let h : Fin n → ℤ := fun j => if j=i then 1 else 0
    have he := hrel h (fun j => by dsimp [h]; split <;> omega)
    have hd (c : Fin n → ℕ) : relationDot h c = (c i : ℤ) := by
      simp [relationDot,h,ite_mul]
    rw [hd,hd] at he
    have hpos := ha i
    omega
  · rw [evenMoment_eq_signedWalk, evenMoment_eq_signedWalk]
    congr 1
    have he := walks_congr hrel (2*r) (fun _ => 0) (by simp)
    simpa [relationDot] using congrArg (fun z : ℤ => (z:ℝ)) he.symm

end SinSum.Moments


