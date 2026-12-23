module

public import SinSum.RootCertificates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Executable rational power-basis multiplication and inversion.
The inverse uses Cramer's rule on the matrix of multiplication. -/
open scoped BigOperators Matrix
namespace SinSum.OrderedRoot

abbrev Vec (d : ℕ) := Fin (d+1)→ℚ

def embedRat {d : ℕ} (r : ℚ) : Vec d := Fin.cases r (fun _ => 0)

theorem value_embedRat (d : ℕ) (r : ℚ) (x : ℝ) : value (embedRat (d:=d) r) x=r := by
  simp [value,embedRat,Fin.sum_univ_succ]

theorem value_add {m : ℕ} (a b : Fin m→ℚ) (x : ℝ) :
    value (a+b) x=value a x+value b x := by
  simp [value,add_mul,Finset.sum_add_distrib]

theorem value_sub {m : ℕ} (a b : Fin m→ℚ) (x : ℝ) :
    value (a-b) x=value a x-value b x := by
  simp [value,sub_mul,Finset.sum_sub_distrib]

theorem value_neg {m : ℕ} (a : Fin m→ℚ) (x : ℝ) : value (-a) x= -value a x := by
  simp [value,Finset.sum_neg_distrib]

theorem value_smul {m : ℕ} (r : ℚ) (a : Fin m→ℚ) (x : ℝ) :
    value (r • a) x=(r:ℝ)*value a x := by
  simp [value,Finset.mul_sum,mul_assoc]

theorem value_injective {d : ℕ} {g : Vec d} {l u : ℚ} {x : ℝ}
    (cert : RootCertificate g l u x) : Function.Injective (fun a : Vec d => value a x) := by
  intro a b h
  change value a x=value b x at h
  apply sub_eq_zero.mp
  apply (value_eq_zero_iff x cert.degree (a-b)).mp
  rw [value_sub,h,sub_self]

def shifted {d : ℕ} (g a : Vec d) : ℕ → Vec d
  | 0 => a
  | k+1 => step g (shifted g a k) 0

theorem value_shifted {d : ℕ} (g a : Vec d) (x : ℝ) (hx : defining g x=0) (k : ℕ) :
    value (shifted g a k) x = x^k*value a x := by
  induction k with
  | zero => simp [shifted]
  | succ k ih =>
    rw [shifted,value_step g _ _ x hx,ih,pow_succ]
    push_cast
    ring

def mulMatrix {d : ℕ} (g a : Vec d) : Matrix (Fin (d+1)) (Fin (d+1)) ℚ :=
  fun i j => shifted g a j.val i

def mul {d : ℕ} (g a b : Vec d) : Vec d := mulMatrix g a *ᵥ b

theorem value_mul {d : ℕ} (g a b : Vec d) (x : ℝ) (hx : defining g x=0) :
    value (mul g a b) x=value a x*value b x := by
  unfold mul value
  simp only [Matrix.mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul]
  conv_lhs => simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h (i : Fin (d+1)) :
      ((mulMatrix g a i j:ℚ):ℝ)*(b j:ℝ)*x^i.val =
      (b j:ℝ)*((shifted g a j.val i:ℝ)*x^i.val) := by unfold mulMatrix; ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  change (b j:ℝ)*value (shifted g a j.val) x=value a x*((b j:ℝ)*x^j.val)
  rw [value_shifted g a x hx]
  ring

def det : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → ℚ
  | 0,_ => 1
  | m+1,A => ∑ j : Fin (m+1), (-1)^j.val*A 0 j*det m (A.submatrix Fin.succ j.succAbove)

theorem det_eq (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) : det m A = A.det := by
  induction m with
  | zero => simp [det]
  | succ m ih =>
    rw [det,Matrix.det_succ_row_zero]
    simp_rw [ih]

def inverse {d : ℕ} (g a : Vec d) : Vec d :=
  if a=0 then 0 else
    let M := mulMatrix g a
    let z := (det (d+1) M)⁻¹
    fun i => z*det (d+1) (M.updateCol i (embedRat 1))

theorem value_inverse {d : ℕ} (g a : Vec d) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) : value (inverse g a) x = (value a x)⁻¹ := by
  by_cases ha : a=0
  · subst a
    simp [inverse,value]
  let M := mulMatrix g a
  have hva := mt (value_eq_zero_iff x cert.degree a).1 ha
  have inj : Function.Injective M.mulVec := by
    intro w z h
    have he := congrArg (fun b => value b x) h
    change value (mul g a w) x=value (mul g a z) x at he
    rw [value_mul g a w x cert.root,value_mul g a z x cert.root] at he
    exact value_injective cert (mul_left_cancel₀ hva he)
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
  have calcInv : inverse g a = M.det⁻¹ • M.cramer (embedRat 1) := by
    funext i
    simp [inverse,ha,det_eq,M,Matrix.cramer_apply]
  have prod : mul g a (inverse g a)=embedRat 1 := by
    change M *ᵥ inverse g a = _
    rw [calcInv,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ hdet,one_smul]
  have hh := congrArg (fun b => value b x) prod
  change value (mul g a (inverse g a)) x=value (embedRat 1) x at hh
  rw [value_mul g a _ x cert.root,value_embedRat,Rat.cast_one] at hh
  apply mul_left_cancel₀ hva
  rw [hh,mul_inv_cancel₀ hva]

end SinSum.OrderedRoot
