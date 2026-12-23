import SinSum.DigitGraph

/-! Conversion of the finite block graph to the primitive p-power direction test. -/
namespace SinSum.LocalDigits

def modVector {s : ℕ} (q : ℕ) (v : IntVector s) : Fin s → ZMod q := fun i => v i

/-- At layer e the image is p^e times a p-primitive vector, tested modulo p^k. -/
def Layer {s : ℕ} (p k e : ℕ) (f : (Fin s → ZMod (p^k)) → Bool) (v : IntVector s) : Prop :=
  ∃ w : IntVector s, v = times ((p:ℤ)^e) w ∧ ¬ divisible p w ∧ f (modVector (p^k) w) = true

def layerCheck {s : ℕ} (p k e : ℕ) (f : (Fin s → ZMod (p^k)) → Bool) (v : IntVector s) : Bool :=
  decide (divisible (p^e) v ∧ ¬divisible p (high (p^e) v) ∧ f (modVector (p^k) (high (p^e) v)) = true)

theorem layerCheck_iff {s p : ℕ} (hp : 0 < p) (k e : ℕ)
    (f : (Fin s → ZMod (p^k)) → Bool) (v : IntVector s) : layerCheck p k e f v = true ↔ Layer p k e f v := by
  simp only [layerCheck,decide_eq_true_eq]
  have hpz : ((p:ℤ)^e) ≠ 0 := by positivity
  constructor
  · rintro ⟨hd,hn,hh⟩
    refine ⟨high (p^e) v,?_,hn,hh⟩
    funext i
    simpa [times,high] using (Int.mul_ediv_cancel' (hd i)).symm
  · rintro ⟨w,rfl,hn,hh⟩
    have he : high (p^e) (times ((p:ℤ)^e) w) = w := by
      funext i; simp [high,times,Int.mul_ediv_cancel_left _ hpz]
    exact ⟨fun i => ⟨w i,by simp [times]⟩,by simpa only [he] using hn,by simpa only [he] using hh⟩

/-- A primitive p^k test at layer e is insensitive to multiples of p^(e+k),
provided k≥1. This holds for signed integer representatives. -/
theorem layer_congr {s p k e : ℕ} (hk : 0 < k) (f : (Fin s → ZMod (p^k)) → Bool)
    {v v' : IntVector s} (he : ∀ i, (p:ℤ)^(e+k) ∣ v' i - v i) :
    Layer p k e f v → Layer p k e f v' := by
  rintro ⟨w,hw,hn,hh⟩
  choose c hc using he
  let w' := w + times ((p:ℤ)^k) c
  refine ⟨w',?_,?_,?_⟩
  · funext i
    have hi := congrFun hw i
    change v i = (p:ℤ)^e*w i at hi
    have hi' := hc i
    rw [pow_add,hi] at hi'
    change v' i = (p:ℤ)^e*(w i+(p:ℤ)^k*c i)
    linarith
  · intro hdiv
    apply hn
    intro i
    have hinc : (p:ℤ) ∣ (p:ℤ)^k * c i := dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
    exact (dvd_add_left hinc).mp (hdiv i)
  · have hw' : modVector (p^k) w' = modVector (p^k) w := by
      funext i
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      refine ⟨-(c i),?_⟩
      simp [w',times]
    simpa [hw'] using hh

/-- finite inspection of the first not-all-zero block and its successor. -/
def inspect {s : ℕ} (p K k : ℕ) (f : (Fin s → ZMod (p^k)) → Bool)
    (z : Residue (p^K) s) : Bool :=
  decide (∃ e : Fin K, layerCheck p k e.val f (fun i => ((z i).val : ℤ)) = true)

private theorem inspect_iff {s p K k : ℕ} (hp : 0 < p) (hk : 0 < k) (hkK : k ≤ K)
    (f : (Fin s → ZMod (p^k)) → Bool) (v : IntVector s) :
    inspect p K k f (residue (p^K) v) = true ↔ ∃ e : Fin K, Layer p k e.val f v := by
  simp only [inspect,decide_eq_true_eq,layerCheck_iff hp]
  let Q := p^K*p^K
  have hQ : 0 < Q := by dsimp [Q]; positivity
  letI : NeZero (p^K*p^K) := ⟨hQ.ne'⟩
  let v' (i : Fin s) := (((residue (p^K) v i).val : ℕ):ℤ)
  have hd (i : Fin s) : (Q:ℤ) ∣ v' i - v i := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mp
    change (v i : ZMod (p^K*p^K)) = (((((residue (p^K) v i).val : ℕ):ℤ)):ZMod (p^K*p^K))
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    rfl
  have hd' (e : Fin K) (i : Fin s) : (p:ℤ)^(e.val+k) ∣ v' i - v i := by
    refine dvd_trans ?_ (hd i)
    change (p:ℤ)^(e.val+k) ∣ ((p^K*p^K:ℕ):ℤ)
    simp only [Nat.cast_pow,← pow_add]
    exact pow_dvd_pow _ (by have := e.isLt; omega)
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,layer_congr hk f (fun i => ?_) he⟩
    simpa only [neg_sub] using (dvd_neg.mpr (hd' e i))
  · rintro ⟨e,he⟩
    exact ⟨e,layer_congr hk f (hd' e) he⟩

private theorem indivisible_block {s p K e : ℕ} (hp : 0 < p) (he : e < K)
    (w : IntVector s) (hw : ¬divisible p w) :
    ¬divisible (p^K) (times ((p:ℤ)^e) w) := by
  intro h
  apply hw
  intro i
  obtain ⟨c,hc⟩ := h i
  have hx : K=e+(K-e) := by omega
  change (p:ℤ)^e*w i = ((p^K:ℕ):ℤ)*c at hc
  rw [Nat.cast_pow,hx,pow_add,mul_assoc] at hc
  have hh := mul_left_cancel₀ (show (p:ℤ)^e ≠ 0 by positivity) hc
  rw [hh]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : K-e ≠ 0)) _

/-- The abstract block acceptance is exactly prime normalization followed by the
specified test modulo p^k. A common K handles arbitrarily many different k. -/
theorem prime_blocks_iff {s p K k : ℕ} (hp : 0 < p) (hk : 0 < k) (hkK : k ≤ K)
    (f : (Fin s → ZMod (p^k)) → Bool) (v : IntVector s) :
    Accepts (p^K) (inspect p K k f) v ↔ ∃ e, Layer p k e f v := by
  have hK : 0 < K := hk.trans_le hkK
  constructor
  · rintro ⟨t,z,hz,_,ht⟩
    obtain ⟨e,w,hw,hn,hf⟩ := (inspect_iff hp hk hkK f z).mp ht
    refine ⟨K*t+e.val,w,?_,hn,hf⟩
    rw [hz,hw]
    funext i
    simp [times,pow_add,pow_mul,mul_assoc]
  · rintro ⟨e,w,hw,hn,hf⟩
    let j : Fin K := ⟨e%K,Nat.mod_lt _ hK⟩
    let z := times ((p:ℤ)^j.val) w
    refine ⟨e/K,z,?_,indivisible_block hp j.isLt w hn,(inspect_iff hp hk hkK f z).mpr ⟨j,w,rfl,hn,hf⟩⟩
    rw [hw]
    funext i
    change (p:ℤ)^e*w i = (((p^K:ℕ):ℤ)^(e/K))*((p:ℤ)^(e%K)*w i)
    rw [Nat.cast_pow,← pow_mul,← mul_assoc,← pow_add]
    congr 2
    have hh := Nat.mod_add_div e K
    omega

/-- A finite Boolean graph simultaneously decides all primitive p-adic matrix-image
constraints. The modulus p^k and the number of output coordinates can differ by row block. -/
theorem prime_graph_correct {d m p K : ℕ} (hp : 0 < p) {rows : Fin m → ℕ}
    (A : (j : Fin m) → Fin (rows j) → IntVector d) (k : Fin m → ℕ)
    (hk : ∀ j, 0 < k j) (hkK : ∀ j, k j ≤ K)
    (tests : (j : Fin m) → (Fin (rows j) → ZMod (p^(k j))) → Bool) :
    graphCheck (show 0 < p^K by positivity) A (fun j => inspect p K (k j) (tests j)) = true ↔
      ∃ z : IntVector d, ∀ j, ∃ e, Layer p (k j) e (tests j) (mulRows (A j) z) := by
  rw [graphCheck_correct]
  simp_rw [prime_blocks_iff hp (hk _) (hkK _)]

end SinSum.LocalDigits
