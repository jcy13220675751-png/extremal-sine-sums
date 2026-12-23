import SinSum.CriticalValues
import SinSum.TorusIsolation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Expand

/-! Rational arithmetic for an annihilator of a fixed univariate sine-sum maximum. -/
open scoped Polynomial BigOperators
open Polynomial
namespace SinSum.TuplePolynomial
open Mann Coeffs TorusGrid

private def recurrence (a b : List ℚ) : ℕ → List ℚ × List ℚ
  | 0 => (a,b)
  | k+1 =>
    let v := recurrence a b k
    (v.2, add (0 :: scale 2 v.2) (scale (-1) v.1))

private theorem rec_spec (a b : List ℚ) (F : ℕ → ℚ[X])
    (h0 : coefficientPolynomial a=F 0) (h1 : coefficientPolynomial b=F 1)
    (hr : ∀ k, F (k+2)=2*X*F (k+1)-F k) (k : ℕ) :
    coefficientPolynomial (recurrence a b k).1=F k ∧ coefficientPolynomial (recurrence a b k).2=F (k+1) := by
  induction k with
  | zero => exact ⟨h0,h1⟩
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    rw [recurrence,add_spec,coefficientPolynomial,scale_spec,scale_spec,ih.1,ih.2,hr k]
    rw [show (C (2:ℚ):ℚ[X])=2 by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one,one_add_one_eq_two]]; simp; ring

private def termT (k : ℕ) := (recurrence [1] [0,1] k).1
private def termU (k : ℕ) := (recurrence [] [1] k).1

private theorem termT_spec (k : ℕ) : coefficientPolynomial (termT k)=Chebyshev.T ℚ (k:ℤ) :=
  (rec_spec _ _ (fun k => Chebyshev.T ℚ (k:ℤ)) (by simp [coefficientPolynomial]) (by simp [coefficientPolynomial])
    (fun k => by push_cast; exact Chebyshev.T_add_two ℚ (k:ℤ)) k).1

private theorem termU_spec (k : ℕ) : coefficientPolynomial (termU k)=Chebyshev.U ℚ ((k:ℤ)-1) :=
  (rec_spec _ _ (fun k => Chebyshev.U ℚ ((k:ℤ)-1)) (by simp [coefficientPolynomial]) (by simp [coefficientPolynomial])
    (fun k => by
      convert Chebyshev.U_add_two ℚ ((k:ℤ)-1) using 1 <;> push_cast <;> ring_nf) k).1

private def total (xs : List (List ℚ)) := xs.foldr add []

private theorem total_spec (xs : List (List ℚ)) : coefficientPolynomial (total xs)=(xs.map coefficientPolynomial).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,add_spec,total] at ih ⊢; rw [ih]

def stationary {n : ℕ} (a : Fin n → ℕ) : List ℚ :=
  total (List.ofFn (fun i => scale (a i : ℚ) (termT (a i))))

def squared {n : ℕ} (a : Fin n → ℕ) : List ℚ :=
  mul [1,0,-1] (pow (total (List.ofFn (fun i => termU (a i)))) 2)

theorem stationary_spec {n : ℕ} (a : Fin n → ℕ) :
    coefficientPolynomial (stationary a)=stationaryPolynomial a := by
  simp [stationary,total_spec,List.map_ofFn,List.sum_ofFn,Function.comp_def,scale_spec,termT_spec,stationaryPolynomial]

theorem squared_spec {n : ℕ} (a : Fin n → ℕ) :
    coefficientPolynomial (squared a)=squaredWavePolynomial a := by
  simp [squared,mul_spec,pow_spec,total_spec,List.map_ofFn,List.sum_ofFn,Function.comp_def,termU_spec,coefficientPolynomial,squaredWavePolynomial]
  ring_nf; simp

def compose (b : List ℚ) : List ℚ → List ℚ
  | [] => []
  | c::cs => add [c] (mul b (compose b cs))

theorem compose_spec (a b : List ℚ) : coefficientPolynomial (compose b a)=(coefficientPolynomial a).comp (coefficientPolynomial b) := by
  induction a with
  | nil => simp [compose,coefficientPolynomial]
  | cons c cs ih => simp [compose,add_spec,mul_spec,coefficientPolynomial,ih,add_comp,mul_comp]

private theorem eliminable (Q S : ℚ[X]) (hq : Q≠0) : ∃ P L : ℚ[X], P≠0 ∧ P.comp S=Q*L := by
  let x := AdjoinRoot.root Q
  have hi (s : ℚ[X]) : IsIntegral ℚ (aeval x s) := by
    induction s using Polynomial.induction_on' with
    | add f g hf hg => simpa only [map_add] using hf.add hg
    | monomial k c => rw [aeval_monomial]; exact isIntegral_algebraMap.mul ((AdjoinRoot.isIntegral_root hq).pow k)
  obtain ⟨P,mon,hP⟩ := hi S
  obtain ⟨L,hL⟩ := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk Q (P.comp S)=0 by
    rw [←AdjoinRoot.aeval_eq,aeval_comp]; exact hP)
  exact ⟨P,L,mon.ne_zero,hL⟩

private abbrev Candidate := List ℚ × List ℚ
private def candidate (k : ℕ) : Candidate := (Encodable.decode (α:=Candidate) k).getD default
private def good (q s : List ℚ) (c : Candidate) : Bool :=
  !equal c.1 [] && equal (compose s c.1) (mul q c.2)

private theorem good_spec (q s : List ℚ) (c : Candidate) : good q s c=true ↔ coefficientPolynomial c.1≠0 ∧
    (coefficientPolynomial c.1).comp (coefficientPolynomial s)=coefficientPolynomial q*coefficientPolynomial c.2 := by
  obtain ⟨p,l⟩ := c
  have spec : equal p [] = false ↔ coefficientPolynomial p≠0 := by rw [←Bool.not_eq_true,equal_spec]; rfl
  simp [good,spec,equal_spec,compose_spec,mul_spec]

private theorem exists_good (q s : List ℚ) (hq : coefficientPolynomial q≠0) : ∃ k,good q s (candidate k)=true := by
  obtain ⟨P,L,hn,eq⟩ := eliminable _ (coefficientPolynomial s) hq
  obtain ⟨p,rfl⟩ := exists_coefficients P
  obtain ⟨l,rfl⟩ := exists_coefficients L
  refine ⟨Encodable.encode (p,l),?_⟩
  rw [candidate,Encodable.encodek,Option.getD_some]
  exact (good_spec q s (p,l)).mpr ⟨hn,eq⟩

private def eliminator (q s : List ℚ) (hq : coefficientPolynomial q≠0) :=
  let p := characteristicCandidate q s
  let c := (p,(divide (compose s p) q).1)
  if good q s c then c else candidate (Nat.find (exists_good q s hq))

private theorem eliminator_spec (q s : List ℚ) (hq : coefficientPolynomial q≠0) :
    good q s (eliminator q s hq)=true := by
  simp only [eliminator]; split
  · assumption
  · exact Nat.find_spec (exists_good q s hq)

def peakPolynomial {n : ℕ} (a : Fin n → ℕ) : List ℚ :=
  if h : ∃ i,0<a i then
    let p := (eliminator (stationary a) (squared a) (stationary_spec a ▸ stationaryPolynomial_ne_zero h)).1
    compose [0,0,1] p
  else [0,1]

theorem peakPolynomial_spec {n : ℕ} (a : Fin n → ℕ) : Annihilates (column a) (peakPolynomial a) := by
  rw [Annihilates,maximum_column]; unfold peakPolynomial
  split_ifs with h
  · let c := eliminator (stationary a) (squared a) (stationary_spec a ▸ stationaryPolynomial_ne_zero h)
    have hg : good (stationary a) (squared a) c = true := eliminator_spec _ _ _
    obtain ⟨hn,he⟩ := (good_spec (stationary a) (squared a) c).mp hg
    have pol : coefficientPolynomial [0,0,1]=X^2 := by simp [coefficientPolynomial,pow_two]
    change coefficientPolynomial (compose _ c.1)≠0 ∧ _
    rw [compose_spec,pol,←expand_eq_comp_X_pow]
    refine ⟨(expand_eq_zero (by decide : 0<2)).not.mpr hn,?_⟩
    rw [expand_eq_comp_X_pow,aeval_comp,map_pow,aeval_X]
    obtain ⟨x,⟨hx,_⟩,heval⟩ := (peak_sq_isGreatest h).1
    have hroot := (mem_rootSet_of_ne (stationaryPolynomial_ne_zero h)).mp hx
    change aeval x (squaredWavePolynomial a)=peak (ofNat a)^2 at heval
    rw [stationary_spec,squared_spec] at he
    rw [←heval,←aeval_comp,he,map_mul,hroot,zero_mul]
  · have allz : ∀ i,a i=0 := by push_neg at h; intro i; exact Nat.eq_zero_of_le_zero (h i)
    obtain ⟨x,_,hx⟩ := integer_peak_attained a
    have hz : peak (ofNat a)=0 := by rw [←hx]; simp [wave,ofNat,allz]
    simp [coefficientPolynomial,hz]

/-- With the number of frequencies implicit, the natural frequency tuple is the sole runtime input. -/
def peakCode {n : ℕ} (a : Fin n → ℕ) := encode (column a) (peakPolynomial a) (peakPolynomial_spec a)

theorem peakCode_spec {n : ℕ} (a : Fin n → ℕ) : (peakCode a).represents (peak (ofNat a)) :=
  encode_fixed_spec a _ (peakPolynomial_spec a)

end SinSum.TuplePolynomial
