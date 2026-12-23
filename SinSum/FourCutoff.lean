module

public import SinSum.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Int.GCD

@[expose] public section

namespace SinSum.FourCutoff
open scoped BigOperators
noncomputable section

/-- A sine chord lies at most a quadratic amount below the sine curve.
    This is the second-derivative estimate used for the planar sieve. -/
theorem sine_chord (u v t : ℝ) (hlo : 0 ≤ t) (hhi : t ≤ 1) :
    Real.sin (u+t*v) ≤ (1-t)*Real.sin u + t*Real.sin (u+v) + t*(1-t)*v^2/2 := by
  let f (z : ℝ) := Real.sin (u+z*v) + (v*z)^2/2
  let g (z : ℝ) := v*Real.cos (u+z*v) + v^2*z
  have harg (z : ℝ) : HasDerivAt (fun y : ℝ => u+y*v) v z := by
    simpa using ((hasDerivAt_id z).mul_const v).const_add u
  have hfun (z : ℝ) : HasDerivAt f (g z) z := by
    convert (harg z).sin.add ((((hasDerivAt_id z).const_mul v).pow 2).div_const 2) using 1
    all_goals first | rfl | (funext x; simp [f,g]; ring) | (dsimp [f,g]; ring)
  have hder (z : ℝ) : HasDerivAt g (v^2*(1-Real.sin (u+z*v))) z := by
    convert ((harg z).cos.const_mul v).add ((hasDerivAt_id z).const_mul (v^2)) using 1
    all_goals first | rfl | (funext x; simp [g]; ring) | ring
  have he : deriv f = g := funext fun z => (hfun z).deriv
  have hc : ConvexOn ℝ Set.univ f := by
    apply convexOn_of_deriv2_nonneg' convex_univ
    · exact fun z _ => (hfun z).differentiableAt.differentiableWithinAt
    · rw [he]; exact fun z _ => (hder z).differentiableAt.differentiableWithinAt
    · intro z _
      change 0 ≤ deriv (deriv f) z
      rw [he,(hder z).deriv]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.sin_le_one _))
  have h := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hhi) hlo (by ring)
  simp only [smul_eq_mul] at h
  dsimp [f] at h
  simp only [zero_mul, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, one_mul, mul_one, zero_add] at h
  linarith only [h]

def planar {n : ℕ} (A B : Fin n → ℤ) (u v : ℝ) : ℝ :=
  ∑ i, Real.sin ((A i : ℝ)*u + (B i : ℝ)*v)

def circle {n : ℕ} (A B : Fin n → ℤ) (p q : ℤ) : Fin n → ℝ :=
  fun i => (p : ℝ)*A i + (q : ℝ)*B i

def energy {n : ℕ} (A B : Fin n → ℤ) : ℝ :=
  ∑ i, ((A i : ℝ)^2 + (B i : ℝ)^2)

/-- Bezout's identity puts every point on this lifted parallel line on
    the primitive circle modulo full turns in both coordinates. -/
theorem planar_line_le_peak {n : ℕ} (A B : Fin n → ℤ) {p q : ℤ} (hg : p.gcd q = 1)
    {u v : ℝ} {k : ℤ} (hk : (q:ℝ)*u - p*v = (k:ℝ)*(2*Real.pi)) :
    planar A B u v ≤ peak (circle A B p q) := by
  let i := Int.gcdA p q
  let j := Int.gcdB p q
  have hb : (1 : ℤ) = p*i+q*j := by
    have e := Int.gcd_eq_gcd_ab p q
    simpa [hg,i,j] using e
  have hbr : (1 : ℝ) = (p:ℝ)*i+(q:ℝ)*j := by exact_mod_cast hb
  let θ := (i:ℝ)*u+(j:ℝ)*v
  have hp : (p:ℝ)*θ = u - ((j*k:ℤ):ℝ)*(2*Real.pi) := by
    dsimp [θ]; push_cast
    linear_combination -u*hbr - (j:ℝ)*hk
  have hq : (q:ℝ)*θ = v + ((i*k:ℤ):ℝ)*(2*Real.pi) := by
    dsimp [θ]; push_cast
    linear_combination -v*hbr + (i:ℝ)*hk
  have hsame : wave (circle A B p q) θ = planar A B u v := by
    unfold wave planar
    apply Finset.sum_congr rfl
    intro r _
    have ha : circle A B p q r * θ =
        ((A r:ℝ)*u+(B r:ℝ)*v) + (((B r*i-A r*j)*k:ℤ):ℝ)*(2*Real.pi) := by
      unfold circle; push_cast at hp hq ⊢
      linear_combination (A r:ℝ)*hp + (B r:ℝ)*hq
    rw [ha,Real.sin_add_int_mul_two_pi]
  exact hsame ▸ wave_le_peak (circle A B p q) θ

private theorem chord_cost (P Q A B r : ℝ) (hD : 0 < P^2+Q^2) :
    r*(1-r)*((A*Q-B*P)*(2*Real.pi/(P^2+Q^2)))^2/2 ≤
      5*(A^2+B^2)/(P^2+Q^2) := by
  let D := P^2+Q^2
  have hd : 0 < D := hD
  have hpi : Real.pi^2/2 ≤ 5 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos,
      mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le) (show 0 ≤ (3.15:ℝ)+Real.pi by positivity)]
  have hgeom : (A*Q-B*P)^2 ≤ D*(A^2+B^2) := by
    dsimp [D]; nlinarith [sq_nonneg (A*P+B*Q)]
  calc
    _ ≤ ((A*Q-B*P)*(2*Real.pi/D))^2/8 := by
      nlinarith only [mul_nonneg (sq_nonneg (r-1/2)) (sq_nonneg ((A*Q-B*P)*(2*Real.pi/D)))]
    _ = Real.pi^2/(2*D^2)*(A*Q-B*P)^2 := by field_simp; ring
    _ ≤ Real.pi^2/(2*D^2)*(D*(A^2+B^2)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (Real.pi^2/2)*(A^2+B^2)/D := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (by positivity)) hd.le

/-- A finite planar sample bounds the size of every primitive circle with
    peak below that sample. The estimate holds in every ambient dimension. -/
theorem planar_circle_cutoff {n : ℕ} (A B : Fin n → ℤ) (p q : ℤ) (hg : p.gcd q = 1)
    (hD : 0 < (p:ℝ)^2+(q:ℝ)^2) (u v : ℝ) :
    (planar A B u v - peak (circle A B p q))*((p:ℝ)^2+(q:ℝ)^2) ≤ 5*energy A B := by
  let D := (p:ℝ)^2+(q:ℝ)^2
  have hd : 0 < D := hD
  let T := 2*Real.pi/D
  let y := ((q:ℝ)*u-(p:ℝ)*v)/(2*Real.pi)
  let k : ℤ := ⌊y⌋
  let r := y - (k : ℝ)
  have hrl : 0 ≤ r := sub_nonneg.mpr (Int.floor_le y)
  have hrh : r ≤ 1 := (Int.fract_lt_one y).le
  let U := u-r*q*T
  let V := v+r*p*T
  have hTD : T*D = 2*Real.pi := by dsimp [T]; field_simp
  have hy : y*(2*Real.pi) = (q:ℝ)*u-(p:ℝ)*v := by dsimp [y]; field_simp
  have hline : (q:ℝ)*U-p*V = (k:ℝ)*(2*Real.pi) := by
    dsimp [U,V]
    have h : r*(2*Real.pi) = (q:ℝ)*u-p*v-(k:ℝ)*(2*Real.pi) := by
      dsimp [r]; linear_combination hy
    dsimp [D] at hTD
    linear_combination -h - r*hTD
  have hline' : (q:ℝ)*(U+q*T)-p*(V-p*T) = ((k+1:ℤ):ℝ)*(2*Real.pi) := by
    push_cast; dsimp [D] at hTD
    linear_combination hline + hTD
  have hL := planar_line_le_peak A B hg hline
  have hR := planar_line_le_peak A B hg hline'
  have hterm (i : Fin n) :
      Real.sin ((A i:ℝ)*u+(B i:ℝ)*v) ≤
      (1-r)*Real.sin ((A i:ℝ)*U+(B i:ℝ)*V) +
        r*Real.sin ((A i:ℝ)*(U+q*T)+(B i:ℝ)*(V-p*T)) +
        5*((A i:ℝ)^2+(B i:ℝ)^2)/D := by
    have hh := sine_chord ((A i:ℝ)*U+(B i:ℝ)*V) (((A i:ℝ)*q-(B i:ℝ)*p)*T) r hrl hrh
    have he1 : (A i:ℝ)*U+(B i:ℝ)*V+r*(((A i:ℝ)*q-(B i:ℝ)*p)*T) =
        (A i:ℝ)*u+(B i:ℝ)*v := by dsimp [U,V]; ring
    have he2 : (A i:ℝ)*U+(B i:ℝ)*V+(((A i:ℝ)*q-(B i:ℝ)*p)*T) =
        (A i:ℝ)*(U+q*T)+(B i:ℝ)*(V-p*T) := by ring
    rw [he1, he2] at hh
    exact hh.trans (add_le_add_right (chord_cost p q (A i) (B i) r hD) _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  rw [← Finset.sum_add_distrib (f := fun i => (A i : ℝ)^2) (g := fun i => (B i : ℝ)^2)] at hsum
  change planar A B u v ≤ (1-r)*planar A B U V + r*planar A B (U+q*T) (V-p*T) +
      5*energy A B/D at hsum
  have hmul := add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hrh))
    (mul_le_mul_of_nonneg_left hR hrl)
  apply (le_div_iff₀ hd).mp
  linarith

end
end SinSum.FourCutoff
