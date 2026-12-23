module

public import SinSum.PrimeDigits
public import SinSum.LocalCRT

@[expose] public section

/-! Independent local digit graphs, glued inside a prescribed strict cone. -/
namespace SinSum.LocalDigits
open scoped BigOperators

/-- The finite projective non-incidence test for one potential torsion point. -/
def misses {s : ℕ} (q : ℕ) (hq : 0 < q) (u : IntVector s) (v : Fin s → ZMod q) : Bool :=
  letI : NeZero q := ⟨hq.ne'⟩
  decide (¬∃ t : ZMod q, ∀ i, v i * t = (u i : ZMod q))

theorem misses_primitive {q s : ℕ} (hq : 0 < q) (u e : IntVector s)
    (he : Torsion.Primitive e) :
    misses q hq u (modVector q e) = true ↔ ¬Torsion.Hits e q u := by
  rw [Torsion.hits_iff_residue hq he]
  letI : NeZero q := ⟨hq.ne'⟩
  unfold misses
  exact Iff.of_eq decide_eq_true_eq

private theorem mulRows_congr {s d : ℕ} (A : Fin s → IntVector d) (Q : ℤ)
    {v w : IntVector d} (hh : ∀ i, Q ∣ w i - v i) :
    ∀ j, Q ∣ mulRows A w j - mulRows A v j := by
  intro j
  simp only [mulRows,← Finset.sum_sub_distrib,← mul_sub]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hh i) _

def groupCheck {d m : ℕ} (p : ℕ) (hp : 0 < p) {rows : Fin m → ℕ}
    (A : (j : Fin m) → Fin (rows j) → IntVector d) (k : Fin m → ℕ)
    (tests : (j : Fin m) → (Fin (rows j) → ZMod (p^(k j))) → Bool) : Bool :=
  let K := ∑ j, k j
  graphCheck (show 0 < p^K by positivity) A (fun j => inspect p K (k j) (tests j))

theorem groupCheck_correct {d m : ℕ} {p : ℕ} (hp : 0 < p) {rows : Fin m → ℕ}
    (A : (j : Fin m) → Fin (rows j) → IntVector d) (k : Fin m → ℕ) (hk : ∀ j, 0 < k j)
    (tests : (j : Fin m) → (Fin (rows j) → ZMod (p^(k j))) → Bool) :
    groupCheck p hp A k tests = true ↔
      ∃ z : IntVector d, ∀ j, ∃ e, Layer p (k j) e (tests j) (mulRows (A j) z) :=
  prime_graph_correct hp A k hk
    (fun j => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) tests

/-- Simultaneous digit tests at pairwise coprime bases give a terminating decision
even after requiring the common integer parameter to lie in any feasible strict cone. -/
theorem joint_graph_correct {d n g : ℕ} (p : Fin g → ℕ) (hp : ∀ l, 0 < p l)
    (hc : Pairwise (fun l t => (p l).Coprime (p t)))
    {m : Fin g → ℕ} {rows : (l : Fin g) → Fin (m l) → ℕ}
    (A : (l : Fin g) → (j : Fin (m l)) → Fin (rows l j) → IntVector d)
    (k : (l : Fin g) → Fin (m l) → ℕ) (hk : ∀ l j, 0 < k l j)
    (tests : (l : Fin g) → (j : Fin (m l)) → (Fin (rows l j) → ZMod ((p l)^(k l j))) → Bool)
    (C : Fin n → IntVector d) (w : IntVector d) (hcone : ∀ i, 0 < mulRows C w i) :
    (∀ l, groupCheck (p l) (hp l) (A l) (k l) (tests l) = true) ↔
      ∃ z : IntVector d, (∀ i, 0 < mulRows C z i) ∧
        ∀ l j, ∃ e, Layer (p l) (k l j) e (tests l j) (mulRows (A l j) z) := by
  constructor
  · intro h
    choose v hv using fun l => (groupCheck_correct (hp l) (A l) (k l) (hk l) (tests l)).mp (h l)
    choose e he using hv
    let N (l : Fin g) := ∑ j, (e l j + k l j)
    let Q (l : Fin g) := (p l)^(N l)
    have hQ (l : Fin g) : 0 < Q l := pow_pos (hp l) _
    have hcop : Set.Pairwise ((Finset.univ : Finset (Fin g)) : Set (Fin g))
        (fun l t => (Q l).Coprime (Q t)) := by
      intro l _ t _ hlt
      exact ((hc hlt).pow_left _).pow_right _
    obtain ⟨z,hz,hpos⟩ := Torsion.cone_has_local_residues Finset.univ Q (fun l _ => hQ l)
      hcop v C w hcone
    refine ⟨z,hpos,fun l j => ⟨e l j,layer_congr (hk l j) (tests l j) ?_ (he l j)⟩⟩
    apply mulRows_congr
    intro i
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (Q l)).mp ((hz l (Finset.mem_univ _) i).symm)
    apply dvd_trans _ hdiv
    change (p l:ℤ)^(e l j+k l j) ∣ (((p l)^(N l):ℕ):ℤ)
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ (Finset.single_le_sum (f := fun i => e l i+k l i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  · rintro ⟨z,_,hz⟩ l
    exact (groupCheck_correct (hp l) (A l) (k l) (hk l) (tests l)).mpr ⟨z,hz l⟩

end SinSum.LocalDigits
