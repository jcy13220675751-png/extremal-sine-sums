import SinSum.RawArithmetic

/-! A rational-arithmetic test for a strictly positive excursion of a real Laurent polynomial. -/
open scoped BigOperators
open UnitAddTorus
namespace SinSum.RawLower
open MomentCuts OrderedRoot
variable {m d : ℕ}

def shift (l u : ℚ) (p : Rows m d) : ℕ := (p.map (fun a => pairUpper l u a.2)).sum
def shiftedRows (l u : ℚ) (p : Rows m d) := (0,pairRat (shift l u p))::p
def powerTest (a : Arithmetic m) (p : Rows m d) (k : ℕ) : Bool :=
  a.positive ((coeff (power a.g (shiftedRows a.l a.u p) k) 0).1 - embedRat ((shift a.l a.u p:ℚ)^k))
def cutsOf (g : Vec m) (l u : ℚ) (p : Rows m d) (k : ℕ) : List (Direction d) :=
  ((power g (shiftedRows l u p) k).map Prod.fst).filter (· != 0)

theorem cut_proper (g : Vec m) (l u : ℚ) (p : Rows m d) (k : ℕ) {h} (hh : h∈cutsOf g l u p k) :
    h≠0 := by simpa using (List.mem_filter.mp hh).2

theorem shift_bounds (a : Arithmetic m) (x : ℝ) (valid : Valid a x)
    (p : Rows m d) (θ : UnitAddTorus (Fin d)) :
    ‖ev (RingHom.id ℂ) θ (poly x p)‖ ≤ shift a.l a.u p := by
  induction p with
  | nil => simp [shift,poly,interp,ScalarRows.polynomial]
  | cons v p ih =>
    rw [poly_cons,map_add]
    apply (norm_add_le _ _).trans
    simp only [shift,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    refine add_le_add ((?_ : ‖ev _ _ (AddMonoidAlgebra.single v.1 (pairValue v.2 x))‖ ≤ ‖pairValue v.2 x‖).trans
      (pairUpper_spec_of_bounds valid.lo valid.hi v.2)) ih
    rw [ev_single,RingHom.id_apply,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((mFourier v.1).norm_coe_le_norm θ).trans_eq mFourier_norm)

theorem powerTest_iff (a : Arithmetic m) (x : ℝ) (valid : Valid a x)
    (p : Rows m d) (k : ℕ) : powerTest a p k=true ↔
    (shift a.l a.u p:ℝ)^k < (((poly x (shiftedRows a.l a.u p))^k) 0).re := by
  rw [powerTest,valid.positive_iff,value_sub,value_embedRat,sub_pos]
  have he := congrArg Complex.re (coeff_correct x (power a.g (shiftedRows a.l a.u p) k) 0)
  change value _ x = _ at he
  rw [he]
  simp [poly,interp_power a.g x valid.root,ScalarRows.polynomial_power]

private def offset (p : Rows m d) (l u : ℚ) (f : C(UnitAddTorus (Fin d),ℝ)) :=
  ContinuousMap.const _ (shift l u p:ℝ) + f

private theorem offset_rep (x : ℝ) (p : Rows m d) (l u : ℚ) (f : C(UnitAddTorus (Fin d),ℝ))
    (rep : ∀ θ,ev (RingHom.id ℂ) θ (poly x p)=(f θ:ℂ)) (θ) :
    ev (RingHom.id ℂ) θ (poly x (shiftedRows l u p))=(offset p l u f θ:ℂ) := by
  simp [shiftedRows,offset,poly_cons,ev_single,pairValue_rat,mFourier_zero,rep]

private theorem offset_nonneg (a : Arithmetic m) (x : ℝ) (valid : Valid a x)
    (p : Rows m d) (f : C(UnitAddTorus (Fin d),ℝ)) (rep : ∀ θ, ev (RingHom.id ℂ) θ (poly x p)=(f θ:ℂ))
    (θ) : 0≤offset p a.l a.u f θ := by
  have h := shift_bounds a x valid p θ
  rw [rep,Complex.norm_real,Real.norm_eq_abs] at h
  change 0≤(shift a.l a.u p:ℝ)+f θ
  linarith [(abs_le.mp h).1]

theorem positive_complete (a : Arithmetic m) (x : ℝ) (valid : Valid a x)
    (p : Rows m d) (f : C(UnitAddTorus (Fin d),ℝ)) (rep : ∀ θ,ev (RingHom.id ℂ) θ (poly x p)=(f θ:ℂ))
    (hi : ∃ θ,0<f θ) : ∃ k,powerTest a p k=true := by
  obtain ⟨θ,ht⟩ := hi
  have high : (shift a.l a.u p:ℝ)<offset p a.l a.u f θ := by change _ < (shift a.l a.u p:ℝ)+f θ; linarith
  obtain ⟨k,hk⟩ := power_search (Nat.cast_nonneg (shift a.l a.u p)) _ (offset_nonneg a x valid p f rep)
    ⟨θ,high⟩ (RingHom.id ℂ) _ (offset_rep x p a.l a.u f rep)
  exact ⟨k,(powerTest_iff a x valid p k).mpr hk⟩

theorem positive_sound (a : Arithmetic m) (x : ℝ) (valid : Valid a x)
    (p : Rows m d) (f : C(UnitAddTorus (Fin d),ℝ)) (rep : ∀ θ,ev (RingHom.id ℂ) θ (poly x p)=(f θ:ℂ))
    (k : ℕ) (check : powerTest a p k=true) (z : Direction d)
    (avoid : ∀ h∈cutsOf a.g a.l a.u p k,(∑ i,h i*z i)≠0) : ∃ t,0<f (integerCircle z t) := by
  by_contra! no
  have bound (t) : offset p a.l a.u f (integerCircle z t)≤(shift a.l a.u p:ℝ) := by
    change (shift a.l a.u p:ℝ)+f _≤_; linarith [no t]
  obtain ⟨b,hb,hne,hd⟩ := power_forces_cut _ (offset_nonneg a x valid p f rep)
    (RingHom.id ℂ) _ (offset_rep x p a.l a.u f rep) k ((powerTest_iff a x valid p k).mp check) z bound
  have mem : b∈(poly x (power a.g (shiftedRows a.l a.u p) k)).support := by
    simpa only [poly,interp_power a.g x valid.root,ScalarRows.polynomial_power] using hb
  have hrow := ScalarRows.row_mem _ mem
  apply avoid b (List.mem_filter.mpr ⟨?_,by simpa using hne⟩) hd
  simpa [interp,List.map_map,Function.comp_def] using hrow

end SinSum.RawLower
