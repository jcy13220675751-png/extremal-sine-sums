import SinSum.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace SinSum.ThreeMoments

/-- Real-frequency character with angular period 2π. -/
def character (u x : ℝ) : ℂ := Complex.exp ((u*x : ℝ) * Complex.I)

@[simp] theorem character_zero (x : ℝ) : character 0 x = 1 := by simp [character]

theorem character_add_time (u x t : ℝ) :
    character u (x+t) = character u x * character u t := by
  simp [character, mul_add, add_mul, Complex.exp_add]

theorem character_add_frequency (u v x : ℝ) :
    character (u+v) x = character u x * character v x := by
  simp [character, add_mul, Complex.exp_add]

theorem character_half_period {u : ℝ} (hu : u ≠ 0) :
    character u (Real.pi/u) = -1 := by
  rw [character, show u * (Real.pi / u) = Real.pi by field_simp]
  exact Complex.exp_pi_mul_I

def sample (xs : List ℝ) (f : ℝ → ℂ) : ℂ := (xs.map f).sum

private theorem sample_mul_add (xs : List ℝ) (c : ℂ) (f g : ℝ → ℂ) :
    sample xs (fun x => c*f x + g x) = c * sample xs f + sample xs g := by
  induction xs with
  | nil => simp [sample]
  | cons x xs ih => simp only [sample, List.map_cons, List.sum_cons] at *; rw [ih]; ring

private theorem sample_translate (xs : List ℝ) (u t : ℝ) :
    sample (xs.map (·+t)) (character u) = sample xs (character u) * character u t := by
  induction xs with
  | nil => simp [sample]
  | cons x xs ih =>
    simp only [sample, List.map_cons, List.sum_cons, character_add_time] at *
    rw [ih]; ring

/-- This finite sample annihilates every specified nonzero Fourier mode,
    whether or not the frequencies are commensurable. -/
def nodes : List ℝ → List ℝ
  | [] => [0]
  | u :: us => if u = 0 then nodes us else nodes us ++ (nodes us).map (· + Real.pi/u)

private theorem nodes_length_pos (us : List ℝ) : 0 < (nodes us).length := by
  induction us with
  | nil => simp [nodes]
  | cons u us ih => by_cases h : u = 0 <;> simp [nodes, h, ih]

theorem sample_nodes {u : ℝ} (us : List ℝ) (hu : u ∈ us) (hu0 : u ≠ 0) :
    sample (nodes us) (character u) = 0 := by
  induction us with
  | nil => simp at hu
  | cons v vs ih =>
    by_cases hv : v = 0
    · subst v
      simp only [List.mem_cons] at hu
      simpa [nodes] using ih (hu.resolve_left hu0)
    · rw [nodes, if_neg hv]
      have happ (s t : List ℝ) (f : ℝ → ℂ) :
          sample (s++t) f = sample s f + sample t f := by simp [sample]
      rw [happ, sample_translate]
      rcases List.mem_cons.mp hu with he | hm
      · subst v; rw [character_half_period hu0]; ring
      · rw [ih hm]; ring

private theorem sample_constant (xs : List ℝ) (c : ℂ) :
    sample xs (fun _ => c) = (xs.length : ℂ) * c := by
  induction xs with
  | nil => simp [sample]
  | cons x xs ih =>
    simp only [sample, List.map_cons, List.length_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one] at *
    rw [ih]; ring

private theorem sample_real_nonpos (xs : List ℝ) (f : ℝ → ℂ) (h : ∀ x, (f x).re ≤ 0) :
    (sample xs f).re ≤ 0 := by
  induction xs with
  | nil => simp [sample]
  | cons x xs ih =>
    simp only [sample, List.map_cons, List.sum_cons, Complex.add_re] at *
    exact add_nonpos (h x) ih

/-- Evaluation of a finite integer-weighted Fourier expansion. -/
def expansion {α : Type*} (freq : α → ℝ) (rows : List (α × ℤ)) (x : ℝ) : ℂ :=
  (rows.map (fun row => (row.2 : ℂ) * character (freq row.1) x)).sum

def constTerm {α : Type*} (freq : α → ℝ) (rows : List (α × ℤ)) : ℤ :=
  (rows.map (fun row => if freq row.1 = 0 then row.2 else 0)).sum

private theorem expansion_sample {α : Type*} (freq : α → ℝ) (us : List ℝ)
    (rows : List (α × ℤ)) (hs : ∀ r ∈ rows, freq r.1 ∈ us) :
    sample (nodes us) (expansion freq rows) =
      ((nodes us).length : ℂ) * (constTerm freq rows : ℂ) := by
  induction rows with
  | nil =>
    change sample (nodes us) (fun _ => 0) = _ * ((0 : ℤ) : ℂ)
    simp [sample_constant]
  | cons r rs ih =>
    obtain ⟨h, w⟩ := r
    have hin : freq h ∈ us := hs _ (.head _)
    specialize ih (fun r hr => hs r (.tail _ hr))
    change sample _ (fun x => (w : ℂ) * character (freq h) x + expansion freq rs x) = _
    rw [sample_mul_add, ih]
    change _ = ((nodes us).length : ℂ) *
      ((↑((if freq h = 0 then w else 0) + constTerm freq rs) : ℂ))
    by_cases hz : freq h = 0
    · simp only [hz, if_true, Int.cast_add]
      rw [show character 0 = (fun _ => 1) by funext x; exact character_zero x]
      rw [sample_constant]; ring
    · rw [sample_nodes us hin hz, if_neg hz]
      simp

/-- A pointwise nonpositive real part forces a nonpositive constant
    coefficient, including all frequency collisions. -/
theorem constTerm_nonpos {α : Type*} (freq : α → ℝ) (rows : List (α × ℤ))
    (h : ∀ x, (expansion freq rows x).re ≤ 0) : constTerm freq rows ≤ 0 := by
  let us := rows.map (fun r => freq r.1)
  have hs : ∀ r ∈ rows, freq r.1 ∈ us := fun r hr => List.mem_map_of_mem hr
  have hh := sample_real_nonpos (nodes us) _ h
  rw [expansion_sample freq us rows hs] at hh
  norm_cast at hh
  have hn : (0 : ℤ) < (nodes us).length := by exact_mod_cast nodes_length_pos us
  by_contra! hc
  exact (not_lt_of_ge hh) (mul_pos hn hc)

end SinSum.ThreeMoments
