module

public import SinSum.CoefficientBounds
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

/-! Enumeration of the exact real and complex coefficient fields by natural numbers. -/
namespace SinSum.OrderedRoot

def vectorAt (d k : ℕ) : Vec d := (Encodable.decode (α:=Vec d) k).getD 0
def pairAt (d k : ℕ) : Pair d := (Encodable.decode (α:=Pair d) k).getD 0

theorem vectorAt_encode {d : ℕ} (a : Vec d) : vectorAt d (Encodable.encode a)=a := by
  simp [vectorAt]

theorem pairAt_encode {d : ℕ} (a : Pair d) : pairAt d (Encodable.encode a)=a := by
  simp [pairAt]

theorem real_field_enumerated {d : ℕ} (g : Vec d) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) {z : ℝ} :
    (∃ k, value (vectorAt d k) x=z) ↔ z∈IntermediateField.adjoin ℚ ({x} : Set ℝ) := by
  rw [← real_range g l u x cert]
  exact ⟨fun ⟨k,h⟩ => ⟨_,h⟩,fun ⟨a,h⟩ => ⟨Encodable.encode a,by simpa only [vectorAt_encode] using h⟩⟩

theorem complex_field_enumerated {d : ℕ} (g : Vec d) (l u : ℚ) (x : ℝ)
    (cert : RootCertificate g l u x) {z : ℂ} :
    (∃ k, pairValue (pairAt d k) x=z) ↔ z∈IntermediateField.adjoin ℚ ({(x:ℂ),Complex.I} : Set ℂ) := by
  rw [← complex_range g l u x cert]
  exact ⟨fun ⟨k,h⟩ => ⟨_,h⟩,fun ⟨a,h⟩ => ⟨Encodable.encode a,by simpa only [pairAt_encode] using h⟩⟩

end SinSum.OrderedRoot
