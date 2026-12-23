import SinSum.DigitCarry
import SinSum.RelationBox

/-! A synchronized finite graph recognizes simultaneous normalized matrix residues. -/

namespace SinSum.LocalDigits

variable {B r d : ℕ}

instance {s : ℕ} (b : ℕ) (v : IntVector s) : Decidable (divisible b v) :=
  inferInstanceAs (Decidable (∀ i, (b:ℤ) ∣ v i))

@[simp] theorem liftCarry_zero {s d : ℕ} (A : Fin s → IntVector d) :
    liftCarry (zeroCarry A) = 0 := rfl

def advance (hB : 0 < B) (A : Fin r → IntVector d) (s : Option (Carry A))
    (x : Digit B d) : Option (Carry A) := match s with
  | none => none
  | some c => if divisible B (blockSum A c x) then some (nextCarry hB A c x) else none

def allowed (A : Fin r → IntVector d) (test : Residue B r → Bool) (s : Option (Carry A))
    (x y : Digit B d) : Bool := match s with
  | none => true
  | some c => if divisible B (blockSum A c x) then true
    else test (residue B (blockSum A c x + times B (mulRows A (liftDigit y))))

def need (A : Fin r → IntVector d) (test : Residue B r → Bool) (s : Option (Carry A))
    (z : IntVector d) (N : ℕ) : Prop := match s with
  | none => True
  | some c => Before B test (liftCarry c+mulRows A z) N

private theorem lifted (A : Fin r → IntVector d) (c : Carry A) (x : Digit B d) (v : IntVector d) :
    liftCarry c + mulRows A (liftDigit x + times B v) = blockSum A c x + times B (mulRows A v) := by
  rw [mulRows_add,mulRows_times, ← add_assoc]
  rfl

private theorem divisible_carry (hB : 0 < B) (A : Fin r → IntVector d) (c : Carry A) (x : Digit B d)
    (h : divisible B (blockSum A c x)) (v : IntVector d) :
    blockSum A c x + times B (mulRows A v) = times B (liftCarry (nextCarry hB A c x)+mulRows A v) := by
  funext i
  change blockSum A c x i + (B:ℤ)*mulRows A v i = (B:ℤ)*(blockSum A c x i/(B:ℤ)+mulRows A v i)
  rw [mul_add,Int.mul_ediv_cancel' (h i)]

private theorem two_block_residue (A : Fin r → IntVector d) (c : Carry A) (x y : Digit B d) (u : IntVector d) :
    residue B (blockSum A c x + times B (mulRows A (liftDigit y + times B u))) =
      residue B (blockSum A c x + times B (mulRows A (liftDigit y))) := by
  rw [mulRows_add,mulRows_times]
  apply Eq.trans _ (residue_add_blocks _ (mulRows A u))
  congr 1
  funext i
  simp only [Pi.add_apply,times]
  ring

/-- Reading one digit preserves the simultaneous test, and reduces its remaining
block count by one. One extra digit settles every newly nonzero residue. -/
theorem digit_step (hB : 0 < B) (A : Fin r → IntVector d) (test : Residue B r → Bool)
    (s : Option (Carry A)) (x y : Digit B d) (u : IntVector d) (N : ℕ) :
    need A test s (liftDigit x + times B (liftDigit y + times B u)) (N+1) ↔
      allowed A test s x y = true ∧ need A test (advance hB A s x) (liftDigit y + times B u) N := by
  cases s with
  | none => simp [need,allowed,advance]
  | some c =>
    by_cases h : divisible B (blockSum A c x)
    · simp only [need,allowed,advance,if_pos h,true_and]
      rw [lifted,divisible_carry hB A c x h,before_times hB]
    · simp only [need,allowed,advance,if_neg h,and_true]
      rw [lifted,before_indivisible (fun he => h ((div_add_block _ _).mp he)),two_block_residue]

abbrev Node (B d : ℕ) {m : ℕ} {rows : Fin m → ℕ} (A : (j : Fin m) → Fin (rows j) → IntVector d) :=
  Digit B d × ((j : Fin m) → Option (Carry (A j)))

variable {m : ℕ} {rows : Fin m → ℕ}

def machine (hB : 0 < B) (A : (j : Fin m) → Fin (rows j) → IntVector d)
    (tests : (j : Fin m) → Residue B (rows j) → Bool)
    (s : Option (Node B d A)) (y : Digit B d) : Option (Node B d A) := match s with
  | none => none
  | some (x,reg) => if ∀ j, allowed (A j) (tests j) (reg j) x y = true
      then some (y,fun j => advance hB (A j) (reg j) x) else none

def initial (A : (j : Fin m) → Fin (rows j) → IntVector d) (x : Digit B d) : Option (Node B d A) :=
  some (x,fun j => some (zeroCarry (A j)))

def finished {A : (j : Fin m) → Fin (rows j) → IntVector d} : Option (Node B d A) → Bool
  | none => false
  | some (_,reg) => decide (∀ j, (reg j).isNone)

private def canFinish (hB : 0 < B) (A : (j : Fin m) → Fin (rows j) → IntVector d)
    (tests : (j : Fin m) → Residue B (rows j) → Bool) (s : Option (Node B d A)) (N : ℕ) : Prop :=
  ∃ w : List (Digit B d), w.length = N ∧ finished (w.foldl (machine hB A tests) s) = true

private theorem no_failure (hB : 0 < B) (A : (j : Fin m) → Fin (rows j) → IntVector d)
    (tests : (j : Fin m) → Residue B (rows j) → Bool) (w : List (Digit B d)) :
    w.foldl (machine hB A tests) none = none := by
  induction w with | nil => rfl | cons x w ih => exact ih

private theorem spec_graph (hB : 0 < B) (A : (j : Fin m) → Fin (rows j) → IntVector d)
    (tests : (j : Fin m) → Residue B (rows j) → Bool)
    (x : Digit B d) (reg : (j : Fin m) → Option (Carry (A j))) (N : ℕ) :
    (∃ tail : IntVector d, ∀ j, need (A j) (tests j) (reg j) (liftDigit x + times B tail) N) ↔
      canFinish hB A tests (some (x,reg)) N := by
  induction N generalizing x reg with
  | zero =>
    have hn (tail : IntVector d) (j : Fin m) :
        need (A j) (tests j) (reg j) (liftDigit x+times B tail) 0 ↔ (reg j).isNone = true := by
      cases h : reg j with
      | none => simp [need]
      | some c => simp [need,Before]
    simp only [hn,canFinish,List.length_eq_zero_iff,finished]
    constructor
    · rintro ⟨_,h⟩; exact ⟨[],rfl,by simpa [finished] using h⟩
    · rintro ⟨w,rfl,hw⟩; exact ⟨0,by simpa [finished] using hw⟩
  | succ N ih =>
    constructor
    · rintro ⟨z,hz⟩
      let y := low hB z
      let u := high B z
      have he : z = liftDigit y+times B u := split_blocks hB z
      have hstep (j) := (digit_step hB (A j) (tests j) (reg j) x y u N).mp (he ▸ hz j)
      obtain ⟨w,hw,hpass⟩ := (ih y (fun j => advance hB (A j) (reg j) x)).mp ⟨u,fun j => (hstep j).2⟩
      exact ⟨y::w,by simp [hw],by simpa only [List.foldl_cons,machine,if_pos (fun j => (hstep j).1)] using hpass⟩
    · rintro ⟨w,hw,hpass⟩
      cases w with
      | nil => simp at hw
      | cons y w =>
        have hw' : w.length = N := by simpa using hw
        by_cases hy : ∀ j, allowed (A j) (tests j) (reg j) x y = true
        · simp only [List.foldl_cons,machine,if_pos hy] at hpass
          obtain ⟨u,hu⟩ := (ih y (fun j => advance hB (A j) (reg j) x)).mpr ⟨w,hw',hpass⟩
          exact ⟨liftDigit y+times B u,fun j => (digit_step hB (A j) (tests j) (reg j) x y u N).mpr ⟨hy j,hu j⟩⟩
        · simp only [List.foldl_cons,machine,if_neg hy,no_failure,finished] at hpass
          contradiction

/-- The finite decision predicate enumerates words shorter than the number of graph
states. The input dimension, matrices, digit alphabets, and local tests are all data. -/
def graphCheck (hB : 0 < B) (A : (j : Fin m) → Fin (rows j) → IntVector d)
    (tests : (j : Fin m) → Residue B (rows j) → Bool) : Bool :=
  decide (∃ x : Digit B d, ∃ k : Fin (Fintype.card (Option (Node B d A))),
    ∃ w : Fin k.val → Digit B d, finished ((List.ofFn w).foldl (machine hB A tests) (initial A x)) = true)

theorem graphCheck_correct (hB : 0 < B) (A : (j : Fin m) → Fin (rows j) → IntVector d)
    (tests : (j : Fin m) → Residue B (rows j) → Bool) :
    graphCheck hB A tests = true ↔ ∃ z : IntVector d, ∀ j, Accepts B (tests j) (mulRows (A j) z) := by
  simp only [graphCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨x,k,w,hw⟩
    obtain ⟨tail, ht⟩ := (spec_graph hB A tests x (fun j => some (zeroCarry (A j))) k.val).mpr
      ⟨List.ofFn w,by simp,hw⟩
    refine ⟨liftDigit x+times B tail,fun j => ?_⟩
    apply (accepts_iff_before ..).mpr
    refine ⟨k.val,?_⟩
    simpa only [need,liftCarry_zero,zero_add] using ht j
  · rintro ⟨z,hz⟩
    choose ns hns using fun j => (accepts_iff_before ..).mp (hz j)
    let N := ∑ j, ns j
    have hk (j) : Before B (tests j) (mulRows (A j) z) N :=
      before_mono (hns j) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    let x := low hB z
    obtain ⟨w,_,hw⟩ := (spec_graph hB A tests x (fun j => some (zeroCarry (A j))) N).mp
      ⟨high B z,fun j => by
        change Before B _ (liftCarry (zeroCarry _) + _) N
        simpa only [x,← split_blocks hB z,liftCarry_zero,zero_add] using hk j⟩
    obtain ⟨v,hv,he⟩ := SinSum.Moments.shorten_fold (machine hB A tests) (initial A x) w
    refine ⟨x,⟨v.length,hv⟩,v.get,?_⟩
    rw [List.ofFn_get,he]
    exact hw

end SinSum.LocalDigits
