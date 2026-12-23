module

public import SinSum.KernelBasis
public import SinSum.Stabilization
public import SinSum.CayleyRepresentation

@[expose] public section

/-! A sufficient and eventually successful classification test once the exact
value is known. It uses one compact-torus polynomial inequality per candidate. -/
open Filter
open scoped Matrix BigOperators
namespace SinSum

theorem torus_bound_iff {n d : ℕ} (B : IMat n d) (c : ℝ) :
    (∀ θ, torusWave B θ ≤ c) ↔ ∀ v, peak (realize B v) ≤ c := by
  constructor
  · intro ht v
    apply peak_le_iff.mpr
    intro x
    have h := ht (fun i => ((v i*(x/(2*Real.pi)):ℝ):UnitAddCircle))
    rwa [torusWave_line,show 2*Real.pi*(x/(2*Real.pi))=x by field_simp] at h
  · intro h θ
    choose v hv he using fun i => AddCircle.eq_coe_Ico (θ i)
    have hh := (wave_le_peak _ (2*Real.pi)).trans (h v)
    have e : (fun i => ((v i*(1:ℝ):ℝ):UnitAddCircle)) = θ := by
      funext i; simpa using he i
    rw [← e,torusWave_line,mul_one]
    exact hh

namespace Moments

def upperTest {n : ℕ} (r : ℕ) (c : ℝ) : Prop :=
  ∀ A ∈ spaceCandidates n r, ∀ θ, torusWave (Fiber.kernelMatrix (Fiber.rowsMatrix A)) θ ≤ c

theorem upperTest_iff {n r : ℕ} (c : ℝ) :
    upperTest (n := n) r c ↔ ∀ a, accepted (spaceCandidates n r) a → peak a ≤ c := by
  constructor
  · rintro h a ⟨A,hm,ha⟩
    obtain ⟨v,rfl⟩ := (Fiber.rows_kernel A a).mpr ha
    exact (torus_bound_iff _ _).mp (h A hm) v
  · intro h A hm
    apply (torus_bound_iff _ _).mpr
    intro v
    exact h _ ⟨A,hm,(Fiber.rows_kernel A _).mp ⟨v,rfl⟩⟩

theorem upperTest_eventually {n : ℕ} (hn : 0<n) : ∀ᶠ r in atTop, upperTest r (M n) (n := n) := by
  filter_upwards [candidates_eventually_bounded hn] with r hr using (upperTest_iff _).mpr hr

theorem full_classification_at {n r : ℕ} (hr : 0<r) (ht : upperTest (n := n) r (M n))
    {a : Fin n → ℝ} (ha : Positive a) :
    peak a = M n ↔ accepted (spaceCandidates n r) a :=
  ⟨optimizer_accepted hr ha,fun h => le_antisymm ((upperTest_iff _).mp ht _ h) (M_le_peak ha)⟩

/-- For a supplied exact upper-bound test on integer matrices, the search
for the whole equality set terminates, including higher-dimensional spaces. -/
def coverStop {n : ℕ} (test : IMat n n → Bool) (r : ℕ) : Bool :=
  (spaceCandidates n r).all (fun A => test (Fiber.kernelMatrix (Fiber.rowsMatrix A)))

theorem coverStop_spec {n r : ℕ} (test : IMat n n → Bool) {c : ℝ}
    (correct : ∀ K, test K = true ↔ ∀ θ, torusWave K θ ≤ c) :
    coverStop test r = true ↔ upperTest (n := n) r c := by
  simp only [coverStop,List.all_eq_true,correct,upperTest]

theorem coverStop_exists {n : ℕ} (hn : 0<n) (test : IMat n n → Bool)
    (correct : ∀ K, test K = true ↔ ∀ θ, torusWave K θ ≤ M n) :
    ∃ r, coverStop test (r+1) = true := by
  obtain ⟨r,h,hr⟩ := ((upperTest_eventually hn).and (eventually_gt_atTop 0)).exists
  cases r with
  | zero => omega
  | succ r => exact ⟨r,(coverStop_spec test correct).mpr h⟩

def classificationOrder {n : ℕ} (hn : 0<n) (test : IMat n n → Bool)
    (correct : ∀ K, test K = true ↔ ∀ θ, torusWave K θ ≤ M n) : ℕ :=
  Nat.find (coverStop_exists hn test correct) + 1

theorem classificationOrder_spec {n : ℕ} (hn : 0<n) (test : IMat n n → Bool)
    (correct : ∀ K, test K = true ↔ ∀ θ, torusWave K θ ≤ M n)
    {a : Fin n → ℝ} (ha : Positive a) :
    peak a=M n ↔ accepted (spaceCandidates n (classificationOrder hn test correct)) a :=
  full_classification_at (Nat.zero_lt_succ _) ((coverStop_spec test correct).mp
    (Nat.find_spec (coverStop_exists hn test correct))) ha

end Moments
end SinSum
