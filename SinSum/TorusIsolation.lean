module

public import SinSum.CompareRoots
public import SinSum.ImaginaryInterval
public import SinSum.TorusWindows
public import SinSum.RationalTorsion

@[expose] public section

/-! Executable real-root comparisons and imaginary-axis certificates for arbitrary torus maxima. -/
open Polynomial
namespace SinSum.TorusGrid
open Mann RootInterval

structure LevelCode where
  coeffs : List ℚ
  lower : ℚ
  upper : ℚ
  deriving Repr, DecidableEq

def LevelCode.represents (D : LevelCode) (m : ℝ) : Prop :=
  Grid.Isolates (coefficientPolynomial D.coeffs) m D.lower D.upper ∧
  aeval (imaginaryValue m) (coefficientPolynomial D.coeffs)=0

theorem LevelCode.certified {D : LevelCode} {m : ℝ} (h : D.represents m) (hn : m≠0) :
    CertifiedRoot D.coeffs D.lower D.upper := ⟨m,h.1,hn,h.2⟩

def Annihilates {n d : ℕ} (B : IMat n d) (p : List ℚ) : Prop :=
  coefficientPolynomial p≠0 ∧ aeval (maximum B) (coefficientPolynomial p)=0

/-- An ordinary rational annihilator and an integer matrix suffice to compute all rational input
for the torsion algorithm. Only the proof that the polynomial annihilates the maximum is erased. -/
def encode {n d : ℕ} (B : IMat n d) (p : List ℚ) (valid : Annihilates B p) : LevelCode :=
  let cs := rotationNorm (-(1/2)) p
  let I := imaginaryInterval cs (windows B) (rotationNorm_ne_zero (by norm_num) valid.1)
    ⟨maximum B,windows_maximum B,real_as_imaginary _ valid.2⟩
  ⟨cs,I.1,I.2⟩

theorem encode_spec {n d : ℕ} (B : IMat n d) (p : List ℚ) (valid : Annihilates B p) :
    (encode B p valid).represents (maximum B) := by
  let cs := rotationNorm (-(1/2)) p
  have root : aeval (imaginaryValue (maximum B)) (coefficientPolynomial cs)=0 :=
    real_as_imaginary _ valid.2
  exact ⟨imaginaryInterval_spec cs (windows B) (rotationNorm_ne_zero (by norm_num) valid.1)
    ⟨maximum B,windows_maximum B,root⟩ (windows_maximum B) root,root⟩

theorem encode_fixed_spec {n : ℕ} (a : Fin n → ℕ) (p : List ℚ) (valid : Annihilates (column a) p) :
    (encode (column a) p valid).represents (peak (ofNat a)) :=
  maximum_column a ▸ encode_spec (column a) p valid

def compareMaxima {n d n' d' : ℕ} (B : IMat n d) (C : IMat n' d') (p q : List ℚ)
    (hp : Annihilates B p) (hq : Annihilates C q) : Ordering :=
  compareRoots p q (windows B) (windows C) hp.1 hq.1
    ⟨_,windows_maximum B,hp.2⟩ ⟨_,windows_maximum C,hq.2⟩

theorem compareMaxima_spec {n d n' d' : ℕ} (B : IMat n d) (C : IMat n' d') (p q : List ℚ)
    (hp : Annihilates B p) (hq : Annihilates C q) :
    compareMaxima B C p q hp hq = orderValue (maximum B) (maximum C) :=
  compareRoots_spec p q (windows B) (windows C) hp.1 hq.1 (windows_maximum B) (windows_maximum C) hp.2 hq.2

end SinSum.TorusGrid
