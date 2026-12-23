module

public import SinSum.ComplexPowerArithmetic
public import SinSum.TrigRows

@[expose] public section

/-! Raw finite Laurent arithmetic over rational vectors representing Q(y,i).
All operations above the interpretation preserve the input's finite data. -/
open scoped BigOperators ComplexConjugate
open UnitAddTorus
namespace SinSum.RawLower
open OrderedRoot MomentCuts
variable {m d n : ℕ}

abbrev Direction (d : ℕ) := Fin d → ℤ
abbrev Rows (m d : ℕ) := List (Direction d × Pair m)

def mul (g : Vec m) (p q : Rows m d) : Rows m d :=
  p.flatMap (fun a => q.map (fun b => (a.1+b.1,pairMul g a.2 b.2)))

def power (g : Vec m) (p : Rows m d) : ℕ → Rows m d
  | 0 => [(0,pairRat 1)]
  | k+1 => mul g (power g p k) p

def coeff (p : Rows m d) (h : Direction d) : Pair m :=
  (p.map (fun a => if a.1=h then a.2 else 0)).sum

def equal (p q : Rows m d) : Bool := ((p++q).map Prod.fst).all (fun h => coeff p h == coeff q h)

def neg (p : Rows m d) : Rows m d := p.map (fun a => (a.1,-a.2))

def adjoint (p : Rows m d) : Rows m d := p.map (fun a => (-a.1,(a.2.1,-a.2.2)))

def hermitian (p : Rows m d) : Rows m d := p ++ adjoint p

def sineRows (h : Direction d) : Rows m d :=
  [(h,(0,embedRat (-(1/2)))),(-h,(0,embedRat (1/2)))]

def objective (g : Vec m) (B : IMat n d) : Rows m d :=
  (0,(-(reduce g [0,1]),0)) :: (List.ofFn (fun i => sineRows (m:=m) (B i))).flatten

def doubleObjective (g : Vec m) (B : IMat n d) : Rows m d := objective g (fun i k => 2*B i k)

noncomputable def interp (x : ℝ) (p : Rows m d) : ScalarRows ℂ d :=
  p.map (fun a => (a.1,pairValue a.2 x))

noncomputable def poly (x : ℝ) (p : Rows m d) : Laurent ℂ d := ScalarRows.polynomial (interp x p)

private theorem pair_zero (x : ℝ) : pairValue (0:Pair m) x = 0 := by
  apply Complex.ext <;> simp [pairValue,value]

theorem interp_cons (x : ℝ) (a : Direction d × Pair m) (p : Rows m d) :
    interp x (a::p) = (a.1,pairValue a.2 x)::interp x p := rfl

theorem poly_cons (x : ℝ) (a : Direction d × Pair m) (p : Rows m d) :
    poly x (a::p) = AddMonoidAlgebra.single a.1 (pairValue a.2 x) + poly x p :=
  ScalarRows.polynomial_cons _ _

theorem poly_append (x : ℝ) (p q : Rows m d) : poly x (p++q)=poly x p+poly x q := by
  simp [poly,interp,ScalarRows.polynomial]

theorem interp_mul (g : Vec m) (x : ℝ) (hx : defining g x=0) (p q : Rows m d) :
    interp x (mul g p q) = ScalarRows.mul (interp x p) (interp x q) := by
  simp [interp,mul,ScalarRows.mul,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,
    pairValue_mul g _ _ x hx]

theorem poly_mul (g : Vec m) (x : ℝ) (hx : defining g x=0) (p q : Rows m d) :
    poly x (mul g p q) = poly x p * poly x q := by
  simp only [poly,interp_mul g x hx,ScalarRows.polynomial_mul]

theorem interp_power (g : Vec m) (x : ℝ) (hx : defining g x=0) (p : Rows m d) (k : ℕ) :
    interp x (power g p k)=ScalarRows.power (interp x p) k := by
  induction k with
  | zero => simp [power,ScalarRows.power,interp,pairValue_rat]
  | succ k ih => rw [power,ScalarRows.power,interp_mul g x hx,ih]

theorem coeff_correct (x : ℝ) (p : Rows m d) (h : Direction d) :
    pairValue (coeff p h) x = (poly x p).coeff h := by
  induction p with
  | nil => simp [poly,interp,coeff,ScalarRows.polynomial,pair_zero]
  | cons a p ih =>
    simp only [coeff,List.map_cons,List.sum_cons,pairValue_add,poly_cons,AddMonoidAlgebra.coeff_add,add_apply]
    rw [show (p.map (fun a => if a.1=h then a.2 else 0)).sum=coeff p h from rfl,ih]
    by_cases he : a.1 = h
    · simp [he, AddMonoidAlgebra.coeff_single]
    · simp [he, Ne.symm he, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, pair_zero]

theorem equal_correct (g : Vec m) (l u : ℚ) (x : ℝ) (cert : RootCertificate g l u x) (p q : Rows m d) :
    equal p q=true ↔ poly x p=poly x q := by
  simp only [equal,List.all_eq_true,beq_iff_eq]
  constructor
  · intro e
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro h
    by_cases hm : h∈(p++q).map Prod.fst
    · rw [←coeff_correct,←coeff_correct,e h hm]
    · have zero (a : Rows m d) (ha : h∉a.map Prod.fst) : (poly x a).coeff h=0 := by
        by_contra ne
        have mem := ScalarRows.row_mem (interp x a) (Finsupp.mem_support_iff.mpr ne)
        apply ha; simpa [interp,List.map_map,Function.comp_def] using mem
      have ha : h∉p.map Prod.fst ∧ h∉q.map Prod.fst := by simpa using hm
      rw [zero p ha.1,zero q ha.2]
  · intro e h _
    apply pairValue_injective cert
    change pairValue (coeff p h) x=pairValue (coeff q h) x
    rw [coeff_correct,coeff_correct,e]

theorem poly_neg (x : ℝ) (p : Rows m d) : poly x (neg p) = -(poly x p) := by
  induction p with
  | nil => simp [neg,poly,interp,ScalarRows.polynomial]
  | cons a p ih =>
    rw [show neg (a::p)=(a.1,-a.2)::neg p from rfl,poly_cons,poly_cons,ih,pairValue_neg]
    simp [AddMonoidAlgebra.single_neg,add_comm]

theorem eval_adjoint (x : ℝ) (p : Rows m d) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (poly x (adjoint p))=conj (ev (RingHom.id ℂ) θ (poly x p)) := by
  induction p with
  | nil => simp [adjoint,poly,interp,ScalarRows.polynomial]
  | cons a p ih =>
    rw [show adjoint (a::p)=(-a.1,(a.2.1,-a.2.2))::adjoint p from rfl,poly_cons,poly_cons]
    simp only [map_add,ev_single,RingHom.id_apply,mFourier_neg,ih,map_mul]
    have hz : pairValue (a.2.1,-a.2.2) x=conj (pairValue a.2 x) := by
      apply Complex.ext <;> simp [pairValue,value_neg]
    rw [hz]

theorem eval_hermitian (x : ℝ) (p : Rows m d) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (poly x (hermitian p))=(2*(ev (RingHom.id ℂ) θ (poly x p)).re:ℝ) := by
  rw [hermitian,poly_append,map_add,eval_adjoint,Complex.add_conj]

theorem evaluation_continuous (x : ℝ) (p : Rows m d) :
    Continuous (fun θ => ev (RingHom.id ℂ) θ (poly x p)) := by
  simp only [ev_eq]
  exact continuous_finsetSum _ fun h _ => continuous_const.mul (mFourier h).continuous

noncomputable def realFactor (x : ℝ) (p : Rows m d) : C(UnitAddTorus (Fin d),ℝ) :=
  ⟨fun θ => 2*(ev (RingHom.id ℂ) θ (poly x p)).re,
   continuous_const.mul (Complex.continuous_re.comp (evaluation_continuous x p))⟩

theorem eval_sineRows (x : ℝ) (h : Direction d) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (poly x (sineRows (m:=m) h))=((mFourier h θ).im:ℂ) := by
  have cval (a : ℚ) : pairValue ((0:Vec m),embedRat a) x=(a:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [pairValue,value_embedRat,show value (0:Vec m) x=0 by simp [value]]
  have polyNil : poly x ([]:Rows m d)=0 := rfl
  simp only [sineRows,poly_cons,polyNil,add_zero,map_add,ev_single,RingHom.id_apply,cval,mFourier_neg]
  have he := Complex.sub_conj (mFourier h θ)
  push_cast at he ⊢
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem eval_objective (g : Vec m) (x : ℝ) (hx : defining g x=0) (B : IMat n d) (θ : UnitAddTorus (Fin d)) :
    ev (RingHom.id ℂ) θ (poly x (objective g B))=((torusWave B θ-x:ℝ):ℂ) := by
  let f (a : Direction d) := poly x (sineRows (m:=m) a)
  have flatten (a : List (Direction d)) :
      poly x ((a.map (sineRows (m:=m))).flatten) = (a.map f).sum := by
    induction a with
    | nil => rfl
    | cons a k ih => simpa [poly_append,f] using (congrArg (poly x (sineRows (m:=m) a) + ·) ih)
  have terms : poly x (List.ofFn (fun i => sineRows (m:=m) (B i))).flatten=∑ i,f (B i) := by
    simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using flatten (List.ofFn (fun i j => B i j))
  have valueX : pairValue (-(reduce g [0,1]),(0:Vec m)) x= -(x:ℂ) := by
    apply Complex.ext <;> simp [pairValue,value_neg,value_reduce g x hx,horner,show value (0:Vec m) x=0 by simp [value]]
  have actual := ev_wavePoly (RingHom.id ℂ) Complex.I rfl B θ
  simp only [wavePoly,map_sum,ev_sinePoly (RingHom.id ℂ) Complex.I rfl (x:=θ)] at actual
  rw [objective,poly_cons,terms,map_add,ev_single,mFourier_zero,ContinuousMap.one_apply,mul_one,
    RingHom.id_apply,valueX,map_sum]
  simp only [f,eval_sineRows,Complex.ofReal_sub,←actual]
  ring

end SinSum.RawLower
