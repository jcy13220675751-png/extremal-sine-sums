module

public import SinSum.StabilizingData

@[expose] public section

/-! A directly enumerable list of homogeneous equations for all permutations
and all positive rescalings of a specified tuple whose first entry equals one. -/
open scoped BigOperators
namespace SinSum.SmallRays
open Moments

def functions (k : ℕ) : (n : ℕ) → List (Fin n → Fin k)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange k).flatMap (fun i => (functions k n).map (Fin.cons (α:=fun _ => Fin k) i))

private theorem functions_complete {k n : ℕ} (f : Fin n → Fin k) : f∈functions k n := by
  induction n with
  | zero => simp [functions,Subsingleton.elim f Fin.elim0]
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨f 0,by simp,List.mem_map.mpr ⟨_,ih (fun i => f i.succ),Fin.cons_self_tail _⟩⟩

def rows {n : ℕ} (b : Fin (n+1)→ℕ) (e : Fin (n+1)→Fin (n+1)) : List (Fin (n+1)→ℤ) :=
  List.ofFn (fun i : Fin n => Pi.single (e i.succ) (1:ℤ) - Pi.single (e 0) (b i.succ:ℤ))

def systems {n : ℕ} (b : Fin (n+1)→ℕ) : List (List (Fin (n+1)→ℤ)) :=
  ((functions (n+1) (n+1)).filter (fun e => decide (Function.Injective e))).map (rows b)

private theorem row_eq {n : ℕ} (a : Fin n→ℝ) (i j : Fin n) (b : ℕ) :
    rowAt (Pi.single i (1:ℤ) - Pi.single j (b:ℤ)) a=a i - b*a j := by
  simp [rowAt,Pi.single_apply,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem systems_spec {n : ℕ} (b : Fin (n+1) → ℕ) (hb : b 0=1) (a : Fin (n+1)→ℝ) (ha : Positive a) :
    accepted (systems b) a ↔ ∃ (e : Equiv.Perm (Fin (n+1))) (c : ℝ),0<c ∧ a∘e=fun i => c*(b i:ℝ) := by
  constructor
  · rintro ⟨S,hS,hzero⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hS
    obtain ⟨_,hinj⟩ := List.mem_filter.mp he
    let E := Equiv.ofBijective e (Finite.injective_iff_bijective.mp (of_decide_eq_true hinj))
    refine ⟨E,a (e 0),ha _,funext (Fin.cases (by simp [E,hb]) (fun i => ?_))⟩
    let h : Fin (n+1)→ℤ := Pi.single (e i.succ) 1-Pi.single (e 0) (b i.succ:ℤ)
    have mem : h∈rows b e := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hz := hzero h mem
    dsimp only [h] at hz
    rw [row_eq,sub_eq_zero] at hz
    exact hz.trans (mul_comm ..)
  · rintro ⟨e,c,hc,he⟩
    refine ⟨rows b e,List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨functions_complete e,decide_eq_true e.injective⟩,rfl⟩,?_⟩
    intro h hh
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    rw [row_eq]
    have h1 := congrFun he i.succ
    have h0 := congrFun he 0
    change a (e i.succ)=_ at h1; change a (e 0)=_ at h0
    rw [h1,h0,hb]; push_cast; ring

end SinSum.SmallRays
