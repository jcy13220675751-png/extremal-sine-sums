module

public import SinSum.FractionReduction

@[expose] public section

/-! Clearing Laurent monomials in an admissible coordinate for the actual sine sum. -/
noncomputable section
open Polynomial
open scoped BigOperators Polynomial
namespace SinSum.Elimination
variable {n d : ℕ} {K : Type*} [Field K]

def base (v : Fin n → Fin d → ℤ) (j : Fin d) := ∑ i, (v i j).natAbs

private theorem base_le (v : Fin n → Fin d → ℤ) (i : Fin n) (j : Fin d) :
    |v i j| ≤ (base v j : ℤ) := by
  have h := Finset.single_le_sum (fun k _ => Nat.zero_le ((v k j).natAbs)) (Finset.mem_univ i)
  simpa only [Int.natCast_natAbs] using (show (((v i j).natAbs:ℕ):ℤ) ≤ (base v j:ℤ) by exact_mod_cast h)

def mon (b : Fin d → ℕ) : MvPolynomial (Fin d) K := ∏ j, MvPolynomial.X j ^ b j

def shifted (b : Fin d → ℕ) (v : Fin d → ℤ) : MvPolynomial (Fin d) K :=
  mon (fun j => ((b j:ℤ)+v j).toNat)

private theorem shifted_eval (b : Fin d → ℕ) (v : Fin d → ℤ) (z : Fin d → K)
    (hz : ∀ j, z j ≠ 0) (hb : ∀ j, 0 ≤ (b j:ℤ)+v j) :
    MvPolynomial.eval z (shifted b v) = (∏ j, z j^b j) * ∏ j, z j^v j := by
  simp only [shifted,mon,map_prod,map_pow,MvPolynomial.eval_X,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_natCast,Int.toNat_of_nonneg (hb j),zpow_add₀ (hz j),zpow_natCast]

/-- Clearing the monomial denominators of Σ(zᵇ−z⁻ᵇ)−c. Positivity of
the first frequency coordinate will isolate its −c coefficient. -/
def clearedSine (p : Fin n → ℕ) (v : Fin n → Fin d → ℤ) (c : K) :
    (MvPolynomial (Fin d) K)[X] :=
  let N := ∑ i, p i
  (∑ i, (Polynomial.monomial (N+p i) (shifted (base v) (v i)) -
    Polynomial.monomial (N-p i) (shifted (base v) (fun j => -(v i j))))) -
    Polynomial.monomial N (MvPolynomial.C c * mon (base v))

def sineLevel (p : Fin n → ℕ) (v : Fin n → Fin d → ℤ) (c x : K) (z : Fin d → K) : K :=
  (∑ i, (x^(p i) * (∏ j, z j^(v i j)) -
    x^(-(p i:ℤ)) * (∏ j, z j^(-(v i j)))))-c

theorem clearedSine_eval (p : Fin n → ℕ) (v : Fin n → Fin d → ℤ) (c x : K)
    (z : Fin d → K) (hx : x≠0) (hz : ∀ j,z j≠0) :
    (clearedSine p v c).eval₂ (MvPolynomial.eval z) x =
      (x^(∑ i, p i) * ∏ j, z j^(base v j)) * sineLevel p v c x z := by
  let N := ∑ i, p i
  have pos (i j) : 0 ≤ (base v j:ℤ)+v i j := by have := (abs_le.mp (base_le v i j)).1; omega
  have neg (i j) : 0 ≤ (base v j:ℤ)+ -(v i j) := by have := (abs_le.mp (base_le v i j)).2; omega
  have term (i : Fin n) : x^(N-p i) = x^N*x^(-(p i:ℤ)) := by
    have hp : p i ≤ N := Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← zpow_natCast,Int.natCast_sub hp,sub_eq_add_neg,zpow_add₀ hx,zpow_natCast]
  simp only [clearedSine,Polynomial.eval₂_sub,Polynomial.eval₂_finsetSum,Polynomial.eval₂_monomial,
    shifted_eval _ _ _ hz (pos _),shifted_eval _ _ _ hz (neg _),map_mul,MvPolynomial.eval_C,
    mon,map_prod,map_pow,MvPolynomial.eval_X,sineLevel,mul_sub,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [term i,pow_add]
    ring
  · ring

theorem central_coefficient (p : Fin n → ℕ) (hp : ∀ i, 0<p i) (v : Fin n → Fin d → ℤ) (c : K) :
    (clearedSine p v c).coeff (∑ i,p i) = -(MvPolynomial.C c * mon (base v)) := by
  let N := ∑ i,p i
  have h1 (i) : N + p i ≠ N := by have := hp i; omega
  have h2 (i) : N - p i ≠ N := by
    have hle : p i ≤ N := Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    have := hp i; omega
  simp only [clearedSine,Polynomial.coeff_sub,Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  dsimp [N] at h1 h2
  simp [h2,fun i => (hp i).ne']

/-- The cleared original equation has a nonzero coefficient everywhere on the
base torus, including every exceptional fiber of the relative squarefree part. -/
theorem central_coefficient_nonzero (p : Fin n → ℕ) (hp : ∀ i, 0<p i)
    (v : Fin n → Fin d → ℤ) {c : K} (hc : c≠0) (z : Fin d → K) (hz : ∀ i,z i≠0) :
    MvPolynomial.eval z ((clearedSine p v c).coeff (∑ i,p i)) ≠ 0 := by
  rw [central_coefficient p hp]
  simp [mon,hc,Finset.prod_ne_zero_iff,hz]

/-- The finite-slice reduction specialized to the original Laurent sine equation.
A simple root of the chosen relative squarefree part off the explicit exceptional
fibers is the remaining alternative to a finite two-dimensional intersection. -/
theorem sine_singular_branch [CharZero K] (p : Fin n → ℕ) (hp : ∀ i,0<p i)
    (v : Fin n → Fin d → ℤ) {c : K} (hc : c≠0) :
    ∃ (D : (MvPolynomial (Fin d) K)[X]) (E : MvPolynomial (Fin d) K), E≠0 ∧
      (∀ x z, x≠0 → (∀ i,z i≠0) → MvPolynomial.eval z E≠0 →
        (D.eval₂ (MvPolynomial.eval z) x=0 ↔ sineLevel p v c x z=0)) ∧
      ∀ Z : K → (Fin d → K) → Prop,
        (∀ x z, Z x z → x≠0 ∧ (∀ i,z i≠0) ∧ sineLevel p v c x z=0) →
        (∀ x z, Z x z → MvPolynomial.eval z E≠0 → D.derivative.eval₂ (MvPolynomial.eval z) x=0) →
        ∃ B : ℕ, 2 ≤ B ∧ {s : K×K | s.2≠0 ∧ Z s.1 (fun i => s.2^(B^i.val))}.Finite := by
  let H := clearedSine p v c
  have hf := central_coefficient_nonzero p hp v hc
  have hH : H≠0 := by
    intro e
    have h := hf (fun _ => (1:K)) (fun _ => one_ne_zero)
    change MvPolynomial.eval _ (H.coeff _) ≠ 0 at h
    simp [e] at h
  obtain ⟨D,E,hE,_,he,hs⟩ := singular_branch_reduction H hH _ hf
  refine ⟨D,E,hE,?_,?_⟩
  · intro x z hx hz hE2
    rw [he _ _ hE2,show H=clearedSine p v c from rfl,clearedSine_eval _ _ _ _ _ hx hz]
    exact mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero _ hx) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (hz i))))
  · intro Z hZ hd
    apply hs Z _ hd
    intro x z hx
    obtain ⟨hx,hz,hzero⟩ := hZ _ _ hx
    rw [show H=clearedSine p v c from rfl,clearedSine_eval _ _ _ _ _ hx hz,hzero,mul_zero]

end SinSum.Elimination
