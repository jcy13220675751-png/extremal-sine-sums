module

public import SinSum.FourFast

@[expose] public section

namespace SinSum.FourScreen

def lowerEndpoint (c v R : ℤ) : ℤ :=
  if 0 < v then max (-R) ((-c)/v + 1) else if v = 0 ∧ c ≤ 0 then R+1 else -R

private theorem endpoint_le {c v R q : ℤ} (hc : 0 < c+v*q) (hq : -R ≤ q) :
    lowerEndpoint c v R ≤ q := by
  unfold lowerEndpoint
  split_ifs with hv hzero
  · apply max_le hq
    have ht : (-c)/v < q := by
      apply lt_of_not_ge
      intro h
      have hq' := (Int.le_ediv_iff_mul_le hv).mp h
      rw [mul_comm] at hq'
      omega
    omega
  · obtain ⟨rfl,hh⟩ := hzero
    simp at hc
    omega
  · exact hq

def start (P : Plane) (p sign : ℤ) : ℤ :=
  let f := fun i => lowerEndpoint (P.A i*p) (sign*P.B i) P.rad
  max (max (f 0) (f 1)) (max (f 2) (f 3))

private theorem start_le (P : Plane) (p q v : ℤ) (hR : -(P.rad:ℤ) ≤ q)
    (h : ∀ i, 0 < P.A i*p + (v*P.B i)*q) : start P p v ≤ q := by
  have e (i : Fin 4) := endpoint_le (h i) hR
  exact max_le (max_le (e 0) (e 1)) (max_le (e 2) (e 3))

/-- Scan only the interval where all four coordinates can be positive. -/
def compactRow (P : Plane) (i : ℕ) : Bool :=
  let p : ℤ := (i:ℤ)-P.rad
  let low := start P p 1
  let high := -start P p (-1)
  (List.range (high-low+1).toNat).all fun d =>
    let q : ℤ := low+d
    if squares p q > (P.limit:ℤ) || p.gcd q != 1 then true
    else quickToken (ints P p q) (code P i (q+P.rad).toNat)

theorem compactRow_valid {P : Plane} {i : ℕ} (h : compactRow P i = true) : rowOK P i = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  let p : ℤ := (i:ℤ)-P.rad
  let q : ℤ := (j:ℤ)-P.rad
  change cellOK P i j = true
  unfold cellOK
  dsimp only
  change (if squares p q > (P.limit:ℤ) then true else _) = true
  split_ifs with hlim hnonpos hgcd
  any_goals rfl
  have hz : ∀ k, 0 < ints P p q k := by
    have hall : 0 < ints P p q 0 ∧ 0 < ints P p q 1 ∧ 0 < ints P p q 2 ∧ 0 < ints P p q 3 := by
      simpa [p,q,and_assoc] using hnonpos
    intro k; fin_cases k <;> tauto
  have hlow : start P p 1 ≤ q := start_le _ _ _ _ (by dsimp [q]; omega)
    (fun k => by simpa [ints] using hz k)
  have hhigh : start P p (-1) ≤ -q := start_le _ _ _ _ (by dsimp [q]; omega)
    (fun k => by simpa [ints] using hz k)
  let d := (q-start P p 1).toNat
  have hd : d ∈ List.range (-start P p (-1)-start P p 1+1).toNat := by
    apply List.mem_range.mpr; dsimp [d]; omega
  have hcode := List.all_eq_true.mp h d hd
  have hq : start P p 1 + (d:ℤ) = q := by dsimp [d]; omega
  have hidx : (q+P.rad).toNat = j := by dsimp [q]; omega
  change (if squares p (start P p 1 + (d:ℤ)) > (P.limit:ℤ) || p.gcd (start P p 1+d) != 1
    then true else quickToken (ints P p (start P p 1+d))
      (code P i (start P p 1+d+(P.rad:ℤ)).toNat)) = true at hcode
  have hg : p.gcd q = 1 := by simpa [p,q] using hgcd
  rw [hq,hidx] at hcode
  simp [hlim,hg] at hcode
  simpa only [quickToken,tokenValid,quickLower_eq] using hcode

end SinSum.FourScreen
