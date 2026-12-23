module

public import SinSum.DyadicData
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

namespace SinSum.FourScreen

/-- A basis, a certified planar sample, a square search radius and
    base-2048-encoded certificates for the potential primitive directions. -/
structure Plane where
  A : Fin 4 → ℤ
  B : Fin 4 → ℤ
  u : ℤ
  v : ℤ
  rad : ℕ
  limit : ℕ
  codes : Array ℕ

def fourSum (f : Fin 4 → ℤ) := f 0 + f 1 + f 2 + f 3
def ints (P : Plane) (p q : ℤ) (i : Fin 4) := P.A i*p + P.B i*q
def sampleValue (P : Plane) := fourSum (fun i => Dyadic.lower (ints P P.u P.v i))
def intEnergy (P : Plane) := fourSum (fun i => P.A i ^ 2 + P.B i ^ 2)
def gap (P : Plane) := sampleValue P - 2400000
def squares (p q : ℤ) := p^2 + q^2

def code (P : Plane) (i j : ℕ) : ℕ := ((P.codes[i]! >>> (11*j)) % 2048)
def target : Fin 4 → ℤ := ![1,3,7,17]

def permutations : Array (Fin 4 → Fin 4) :=
  #[![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],
    ![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],
    ![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],
    ![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]

def permAt (k : ℕ) : Fin 4 → Fin 4 := permutations[k % 24]!
theorem permAt_bij (k : ℕ) : Function.Bijective (permAt k) := by
  have h : ∀ z : Fin 24, Function.Bijective (permutations[z.val]!) := by decide
  exact h ⟨k%24,Nat.mod_lt _ (by decide)⟩

def tokenValid (a : Fin 4 → ℤ) (k : ℕ) : Bool :=
  if k < 1024 then decide (2400000 < fourSum (fun i => Dyadic.lower (a i * k)))
  else let e := permAt (k-1024)
       decide (∀ i, a (e i) = a (e 0)*target i)

def cellOK (P : Plane) (i j : ℕ) :=
  let p : ℤ := (i:ℤ) - P.rad
  let q : ℤ := (j:ℤ) - P.rad
  let a := ints P p q
  if squares p q > (P.limit : ℤ) then true
  else if !(0 < a 0 && 0 < a 1 && 0 < a 2 && 0 < a 3) then true
  else if p.gcd q != 1 then true
  else tokenValid a (code P i j)

def rowOK (P : Plane) (i : ℕ) :=
  (List.range (2*P.rad+1)).all (cellOK P i)

def frameOK (P : Plane) := decide (0 < gap P ∧
  5000000 * intEnergy P < ((P.limit:ℤ)+1) * gap P ∧ P.limit < (P.rad+1)^2)

def verifiedPlane (P : Plane) : Prop :=
  frameOK P = true ∧ ∀ i < 2*P.rad+1, rowOK P i = true

end SinSum.FourScreen
