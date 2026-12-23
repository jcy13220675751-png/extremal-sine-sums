module

public import SinSum.MannBlocks

@[expose] public section

/-! Finite character equations for torsion zeros, indexed by partitions
and bounded integer exponents. Their validity tests use rational polynomials. -/
noncomputable section
open scoped BigOperators Polynomial
open Polynomial
namespace SinSum.Mann

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev labelOrder (ι : Type*) [Fintype ι] := primorial (Fintype.card ι)
abbrev Pattern (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Finpartition (Finset.univ : Finset ι) × (ι → Fin (labelOrder ι))

def blockPolynomial (c : ι → ℚ) (lab : ι → Fin (labelOrder ι)) (b : Finset ι) : ℚ[X] :=
  ∑ i ∈ b, C (c i) * X^(lab i).val

def validPattern (c : ι → ℚ) (P : Pattern ι) : Prop :=
  ∀ b ∈ P.1.parts, cyclotomic (labelOrder ι) ℚ ∣ blockPolynomial c P.2 b

/-- Enumerate all partitions and all labels with the single primorial denominator. -/
def patterns (c : ι → ℚ) : Finset (Pattern ι) := by
  classical
  exact Finset.univ.filter (validPattern c)

/-- Within each part, all ratios of term values agree with the ratios of fixed labels. -/
def Matches (ω : ℂ) (P : Pattern ι) (z : ι → ℂ) : Prop :=
  ∀ b ∈ P.1.parts, ∀ i ∈ b, ∀ j ∈ b, z i * ω^(P.2 j).val = z j * ω^(P.2 i).val

omit [DecidableEq ι] in
private theorem block_criterion {ω : ℂ} (hw : IsPrimitiveRoot ω (labelOrder ι))
    (c : ι → ℚ) (lab : ι → Fin (labelOrder ι)) (b : Finset ι) :
    cyclotomic (labelOrder ι) ℚ ∣ blockPolynomial c lab b ↔
    ∑ i ∈ b, (c i:ℂ)*ω^(lab i).val = 0 := by
  rw [cyclotomic_eq_minpoly_rat hw (primorial_pos _),minpoly.dvd_iff]
  simp [blockPolynomial]

private theorem primorial_dvd {l n : ℕ} (h : l ≤ n) : primorial l ∣ primorial n := by
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro i hi
  obtain ⟨hran,hp⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp hran).trans_le (Nat.succ_le_succ h)), hp⟩

/-- Every point satisfying one of the finite systems is a zero, even when
its coordinates have infinite order. -/
theorem zero_of_matches {ω : ℂ} (hw : IsPrimitiveRoot ω (labelOrder ι))
    (c : ι → ℚ) (z : ι → ℂ) {P : Pattern ι} (hp : P ∈ patterns c) (hm : Matches ω P z) :
    ∑ i, (c i : ℂ)*z i = 0 := by
  classical
  have valid : validPattern c P := (Finset.mem_filter.mp hp).2
  rw [← P.1.biUnion_parts,Finset.sum_biUnion P.1.disjoint]
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨j,hj⟩ := P.1.nonempty_of_mem_parts hb
  have he := (block_criterion hw c P.2 b).mp (valid b hb)
  have hmul : (∑ i ∈ b,(c i:ℂ)*z i)*ω^(P.2 j).val =
      (∑ i ∈ b,(c i:ℂ)*ω^(P.2 i).val)*z j := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc,hm b hb i hi j hj,mul_assoc,mul_comm (z j)]
  rw [he,zero_mul] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ (hw.ne_zero (primorial_pos _).ne'))

theorem matches_of_torsion_zero {ω : ℂ} (hw : IsPrimitiveRoot ω (labelOrder ι))
    (c : ι → ℚ) (z : ι → ℂ) (ht : ∀ i, ∃ m : ℕ, 0 < m ∧ z i^m = 1)
    (hz : ∑ i, (c i:ℂ)*z i = 0) : ∃ P ∈ patterns c, Matches ω P z := by
  classical
  letI : NeZero (labelOrder ι) := ⟨(primorial_pos _).ne'⟩
  obtain ⟨Q,hQ⟩ := blocks_of_zero (fun i => (c i:ℂ)*z i) Finset.univ hz
  let anchor (b : Finset ι) (hb : b ∈ Q.parts) := (Q.nonempty_of_mem_parts hb).choose
  have ha (b : Finset ι) (hb : b ∈ Q.parts) : anchor b hb ∈ b :=
    (Q.nonempty_of_mem_parts hb).choose_spec
  let ref (i : ι) := anchor (Q.part i) (Q.part_mem.mpr (Finset.mem_univ i))
  have href (b : Finset ι) (hb : b ∈ Q.parts) (i : ι) (hi : i ∈ b) : ref i = anchor b hb := by
    obtain rfl := (Q.part_eq_of_mem hb hi).symm
    rfl
  have zne (i : ι) : z i ≠ 0 := by
    obtain ⟨m,hm,he⟩ := ht i
    intro h
    rw [h,zero_pow hm.ne'] at he
    exact zero_ne_one he
  have roots (i : ι) : (z i / z (ref i))^(labelOrder ι) = 1 := by
    let b := Q.part i
    have hb : b ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ i)
    have hzero : ∑ k : b, (c k:ℂ)*z k = 0 := by
      exact (Finset.sum_coe_sort b (fun j => (c j:ℂ)*z j)).trans (hQ b hb).1
    have hr := ratio_order_bound (fun j : b => c j) (fun j : b => z j) (fun j => ht j)
      hzero (hQ b hb).2 ⟨i,Q.mem_part (Finset.mem_univ i)⟩ ⟨ref i,ha b hb⟩
    obtain ⟨d,hd⟩ := primorial_dvd (Fintype.card_le_of_injective (fun k : b => (k:ι))
      Subtype.val_injective)
    change (z i / z (ref i))^(primorial (Fintype.card ι)) = 1
    rw [hd,pow_mul,hr,one_pow]
  choose e elt he using fun i => hw.eq_pow_of_pow_eq_one (roots i)
  let lab (i : ι) : Fin (labelOrder ι) := ⟨e i,elt i⟩
  let P : Pattern ι := ⟨Q,lab⟩
  refine ⟨P,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · intro b hb
    apply (block_criterion hw c lab b).mpr
    calc
      _ = (∑ i ∈ b,(c i:ℂ)*z i) / z (anchor b hb) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        change (c i:ℂ)*ω^e i = _
        rw [he,href b hb i hi,mul_div_assoc']
      _ = 0 := by rw [(hQ b hb).1,zero_div]
  · intro b hb i hi j hj
    change z i * ω^e j = z j * ω^e i
    rw [he,he,href b hb i hi,href b hb j hj]
    ring

/-- On torsion points the finite union of the certified character systems
equals the complete zero set of the rational sum. -/
theorem torsion_zero_iff {ω : ℂ} (hw : IsPrimitiveRoot ω (labelOrder ι))
    (c : ι → ℚ) (z : ι → ℂ) (ht : ∀ i, ∃ m : ℕ, 0 < m ∧ z i^m = 1) :
    (∑ i, (c i:ℂ)*z i = 0) ↔ ∃ P ∈ patterns c, Matches ω P z :=
  ⟨matches_of_torsion_zero hw c z ht,fun ⟨_,h,hm⟩ => zero_of_matches hw c z h hm⟩

/-- Evaluation of an integer character at a point of the complex algebraic torus. -/
def monomial {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℂˣ) : ℂˣ := ∏ j, x j ^ u j

/-- Laurent-polynomial specialization of the finite torsion cover. -/
theorem laurent_torsion_zero_iff {d : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω (labelOrder ι))
    (c : ι → ℚ) (u : ι → Fin d → ℤ) (x : Fin d → ℂˣ)
    (ht : ∀ j, ∃ m : ℕ, 0 < m ∧ x j ^ m = 1) :
    (∑ i, (c i:ℂ)*(monomial (u i) x : ℂ) = 0) ↔
      ∃ P ∈ patterns c, Matches ω P (fun i => (monomial (u i) x : ℂ)) := by
  classical
  apply torsion_zero_iff hw
  choose m hm he using ht
  let M := ∏ j, m j
  have hM : 0 < M := Finset.prod_pos fun j _ => hm j
  have hx (j : Fin d) : x j ^ M = 1 := by
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ j)
    change x j ^ (∏ j, m j) = 1
    rw [ha,pow_mul,he,one_pow]
  intro i
  refine ⟨M,hM,?_⟩
  have hg : (monomial (u i) x)^M = 1 := by
    rw [monomial,← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro j _
    rw [← zpow_natCast,← zpow_mul,Int.mul_comm,zpow_mul,zpow_natCast,hx,one_zpow]
  simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val hg

end SinSum.Mann
