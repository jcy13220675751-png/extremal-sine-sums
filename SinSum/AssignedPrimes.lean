import SinSum.PrimeAvoidance
import SinSum.TorsionFactors

/-! Choosing a witnessing prime factor for each torsion coset gives a finite
collection of synchronized graph checks. -/
open scoped BigOperators
namespace SinSum.LocalDigits

private def assignedOrder {g m : ℕ} (k : Fin g → Fin m → ℕ) (c : Fin m → Fin g) (l : Fin g) (j : Fin m) :=
  if c j = l then k l j else 1

private def assignedTest {g m : ℕ} {s : Fin m → ℕ} (p : Fin g → ℕ) (hp : ∀ l, 0 < p l)
    (k : Fin g → Fin m → ℕ) (c : Fin m → Fin g) (u : (j : Fin m) → IntVector (s j))
    (l : Fin g) (j : Fin m) (v : Fin (s j) → ZMod ((p l)^(assignedOrder k c l j))) : Bool :=
  if c j = l then misses _ (pow_pos (hp l) _) (u j) v else true

/-- The executable search enumerates assignments to primes and finite local graphs. -/
def familyCheck {g m d : ℕ} {s : Fin m → ℕ} (p : Fin g → ℕ) (hp : ∀ l, 0 < p l)
    (k : Fin g → Fin m → ℕ) (A : (j : Fin m) → Fin (s j) → IntVector d)
    (u : (j : Fin m) → IntVector (s j)) : Bool :=
  decide (∃ c : Fin m → Fin g, (∀ j, 0 < k (c j) j) ∧ ∀ l,
    groupCheck (p l) (hp l) A (assignedOrder k c l) (assignedTest p hp k c u l) = true)

private theorem layer_ne_zero {s p k e : ℕ} (hp : 0 < p) {f : (Fin s → ZMod (p^k)) → Bool}
    {v : IntVector s} (h : Layer p k e f v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨w,hw,hn,_⟩ := h
  apply hn
  intro i
  have he := congrFun hw i
  change 0 = (p:ℤ)^e*w i at he
  rw [(mul_eq_zero.mp he.symm).resolve_left (by positivity)]
  exact dvd_zero _

/-- Existence for a given assignment is equivalent to a genuine simultaneous geometric
miss at the assigned prime power, with all images nonzero. -/
private theorem assignment_correct {g m d n : ℕ} {s : Fin m → ℕ} (p : Fin g → ℕ) (hp : ∀ l, (p l).Prime)
    (hc : Pairwise (fun l t => (p l).Coprime (p t))) (k : Fin g → Fin m → ℕ)
    (A : (j : Fin m) → Fin (s j) → IntVector d) (u : (j : Fin m) → IntVector (s j))
    (C : Fin n → IntVector d) (w : IntVector d) (hcone : ∀ i, 0 < mulRows C w i)
    (c : Fin m → Fin g) (hk : ∀ j, 0 < k (c j) j) :
    (∀ l, groupCheck (p l) (hp l).pos A (assignedOrder k c l)
      (assignedTest p (fun l => (hp l).pos) k c u l) = true) ↔
      ∃ z : IntVector d, (∀ i, 0 < mulRows C z i) ∧ ∀ j,
        mulRows (A j) z ≠ 0 ∧ ¬Torsion.Hits (mulRows (A j) z) ((p (c j))^(k (c j) j)) (u j) := by
  have hord (l : Fin g) (j : Fin m) : 0 < assignedOrder k c l j := by
    unfold assignedOrder; split_ifs with h
    · simpa [←h] using hk j
    · decide
  rw [joint_graph_correct p (fun l => (hp l).pos) hc (fun _ => A) (assignedOrder k c) hord
        (assignedTest p (fun l => (hp l).pos) k c u) C w hcone]
  have agree (z : IntVector d) (j : Fin m) : (∃ e, Layer (p (c j)) (assignedOrder k c (c j) j) e
      (assignedTest p (fun l => (hp l).pos) k c u (c j) j) (mulRows (A j) z)) ↔
      ∃ e, Layer (p (c j)) (k (c j) j) e
        (misses _ (pow_pos (hp (c j)).pos _) (u j)) (mulRows (A j) z) := by
    have eqo : assignedOrder k c (c j) j = k (c j) j := if_pos rfl
    have heq := congrArg (fun b : ℕ => ∃ e, Layer (p (c j)) b e
      (misses _ (pow_pos (hp (c j)).pos b) (u j)) (mulRows (A j) z)) eqo
    simpa only [Layer,assignedTest,if_pos rfl] using heq.to_iff
  constructor
  · rintro ⟨z,hz,ht⟩
    refine ⟨z,hz,fun j => ?_⟩
    have h := ht (c j) j
    obtain ⟨e,he⟩ := (agree z j).mp h
    have hn := layer_ne_zero (hp (c j)).pos he
    exact ⟨hn,(layer_miss_iff (hp (c j)) _ _ hn).mp ⟨e,he⟩⟩
  · rintro ⟨z,hz,ht⟩
    refine ⟨z,hz,fun l j => ?_⟩
    by_cases he : c j = l
    · subst l
      exact (agree z j).mpr ((layer_miss_iff (hp (c j)) _ _ (ht j).1).mpr (ht j).2)
    · obtain ⟨e,v,hev,hv⟩ := normalized_exists (hp l).one_lt _ (ht j).1
      exact ⟨e,v,hev,hv,by simp [assignedTest,he]⟩

theorem familyCheck_correct_factors {g m d n : ℕ} {s : Fin m → ℕ} (p : Fin g → ℕ) (hp : ∀ l, (p l).Prime)
    (hc : Pairwise (fun l t => (p l).Coprime (p t))) (k : Fin g → Fin m → ℕ)
    (A : (j : Fin m) → Fin (s j) → IntVector d) (u : (j : Fin m) → IntVector (s j))
    (C : Fin n → IntVector d) (w : IntVector d) (hcone : ∀ i, 0 < mulRows C w i) :
    familyCheck p (fun l => (hp l).pos) k A u = true ↔
      ∃ z : IntVector d, (∀ i, 0 < mulRows C z i) ∧ ∀ j, mulRows (A j) z ≠ 0 ∧
        ∃ l, 0 < k l j ∧ ¬Torsion.Hits (mulRows (A j) z) ((p l)^(k l j)) (u j) := by
  simp only [familyCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨c,hk,h⟩
    obtain ⟨z,hz,hj⟩ := (assignment_correct p hp hc k A u C w hcone c hk).mp h
    exact ⟨z,hz,fun j => ⟨(hj j).1,c j,hk j,(hj j).2⟩⟩
  · rintro ⟨z,hz,hj⟩
    choose c hk hm using fun j => (hj j).2
    exact ⟨c,hk,(assignment_correct p hp hc k A u C w hcone c hk).mpr ⟨z,hz,fun j => ⟨(hj j).1,hm j⟩⟩⟩

/-- The full modular test for a finite family of torsion constraints. Each order
is specified by its finite prime factorization. Images at zero are excluded explicitly. -/
theorem familyCheck_correct {g m d n : ℕ} {s : Fin m → ℕ} (p : Fin g → ℕ) (hp : ∀ l, (p l).Prime)
    (hc : Pairwise (fun l t => (p l).Coprime (p t))) (k : Fin g → Fin m → ℕ)
    (A : (j : Fin m) → Fin (s j) → IntVector d) (u : (j : Fin m) → IntVector (s j))
    (C : Fin n → IntVector d) (w : IntVector d) (hcone : ∀ i, 0 < mulRows C w i) :
    familyCheck p (fun l => (hp l).pos) k A u = true ↔
      ∃ z : IntVector d, (∀ i, 0 < mulRows C z i) ∧ ∀ j, mulRows (A j) z ≠ 0 ∧
        ¬Torsion.Hits (mulRows (A j) z) (∏ l, (p l)^(k l j)) (u j) := by
  rw [familyCheck_correct_factors p hp hc k A u C w hcone]
  have hlocal (j : Fin m) (v : IntVector (s j)) :
      (∃ l, 0 < k l j ∧ ¬ Torsion.Hits v ((p l)^(k l j)) (u j)) ↔
        ¬ Torsion.Hits v (∏ l, (p l)^(k l j)) (u j) := by
    have hcop : Set.Pairwise ((Finset.univ : Finset (Fin g)) : Set (Fin g))
        (fun l t => ((p l)^(k l j)).Coprime ((p t)^(k t j))) :=
      fun l _ t _ hlt => ((hc hlt).pow_left _).pow_right _
    rw [Torsion.hits_prod_iff Finset.univ (fun l => (p l)^(k l j)) v (u j)
          (fun l _ => pow_pos (hp l).pos _) hcop]
    simp only [Finset.mem_univ,true_implies,not_forall]
    constructor
    · rintro ⟨l,_,hl⟩; exact ⟨l,hl⟩
    · rintro ⟨l,hl⟩
      refine ⟨l,Nat.pos_of_ne_zero (fun h => ?_),hl⟩
      simpa [h,Torsion.hits_one] using hl
  simp_rw [hlocal]

end SinSum.LocalDigits
