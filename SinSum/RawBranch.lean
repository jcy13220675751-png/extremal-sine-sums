module

public import SinSum.RawSign
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

/-! A proposal is just one integer. The decoded local witnesses determine
the exceptional hyperplanes directly, including all usable pivot choices. -/
open scoped BigOperators Matrix
namespace SinSum.RawLower
open Elimination MomentCuts Descent
variable {m n d : ℕ}

abbrev Proposal (m d : ℕ) := ℕ ⊕ (Direction d × Rows m (d+1) × Rows m (d+1) × ℕ × ℕ)

def signCuts (a : Arithmetic m) (r : Rows m (d+1)) (k₁ k₂ : ℕ) :=
  projectRows (cutsOf a.g a.l a.u (hermitian r) k₁ ++ cutsOf a.g a.l a.u (neg (hermitian r)) k₂)

def checkSplit (a : Arithmetic m) (B : IMat n (d+1)) : Proposal m (d+1) → Option (List (Cut d))
  | .inl k => if powerTest a (objective a.g B) k then some (pivotRows (cutsOf a.g a.l a.u (objective a.g B) k)) else none
  | .inr (v,r,s,k₁,k₂) =>
    if (∀ j,0<∑ i,B j i*v i) ∧
        samePoly a (doubleObjective a.g (augmented B v)) (mul a.g (hermitian r) s)=true ∧
        powerTest a (hermitian r) k₁=true ∧ powerTest a (neg (hermitian r)) k₂=true then
      some (pivotRows (signCuts a r k₁ k₂))
    else none

def checkedCode (a : Arithmetic m) (B : IMat n (d+1)) (k : ℕ) : Option (List (Cut d)) :=
  (Encodable.decode (α:=Proposal m (d+1)) k).bind (checkSplit a B)

private theorem projected {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (B : IMat n d)
    (v : Direction d) (hv : ∀ j,0<∑ i,B j i*v i) (r s : Rows m (d+1)) (k₁ k₂ : ℕ)
    (hf : samePoly a (doubleObjective a.g (augmented B v)) (mul a.g (hermitian r) s)=true)
    (h₁ : powerTest a (hermitian r) k₁=true) (h₂ : powerTest a (neg (hermitian r)) k₂=true)
    (z : Direction d) (avoid : ∀ h∈signCuts a r k₁ k₂,(∑ i,h i*z i)≠0) :
    ∃ t, torusWave B (integerCircle z t)=x := by
  let S := cutsOf a.g a.l a.u (hermitian r) k₁ ++ cutsOf a.g a.l a.u (neg (hermitian r)) k₂
  have proper (h) (hm : h∈S) : h≠0 := (List.mem_append.mp hm).elim (fun hh => cut_proper _ _ _ _ _ hh)
    (fun hh => cut_proper _ _ _ _ _ hh)
  obtain ⟨b,hb⟩ := integer_lift v z S proper avoid
  let w := Fin.cons (α:=fun _ => ℤ) b (fun i => z i-b*v i)
  obtain ⟨t,ht⟩ := raw_factor_hits valid (augmented B v) r s k₁ k₂ hf h₁ h₂ w hb
  rw [augmented,wave_tilt B v _ (fun i => Int.toNat_of_nonneg (hv i).le)] at ht
  refine ⟨t,?_⟩
  convert ht using 2; funext i
  change z i • t=v i • (b • t)+(z i-b*v i) • t
  rw [←mul_smul,←add_zsmul]; congr 1; ring

theorem checkSplit_sound {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (B : IMat n (d+1))
    (p : Proposal m (d+1)) (cuts : List (Cut d)) (check : checkSplit a B p=some cuts) :
    CoversBelow B x cuts := by
  cases p with
  | inl k =>
    simp only [checkSplit] at check
    split at check
    next ht =>
      cases check
      intro z _ low
      by_contra! no
      let f := torusWave B - ContinuousMap.const _ x
      obtain ⟨t,hi⟩ := positive_sound a x valid _ f (eval_objective a.g x valid.root B) k ht z (fun h hh => by
        obtain ⟨c,hc,rfl⟩ := pivotRows_complete hh (cut_proper _ _ _ _ _ hh)
        exact no c hc)
      exact low.not_ge ((sub_pos.mp hi).le.trans (circle_bound B z t))
    next => contradiction
  | inr data =>
    obtain ⟨v,r,s,k₁,k₂⟩ := data
    simp only [checkSplit] at check
    split at check
    next hc =>
      obtain ⟨hv,hf,h₁,h₂⟩ := hc
      cases check
      intro z _ low
      by_contra! no
      obtain ⟨t,ht⟩ := projected valid B v hv r s k₁ k₂ hf h₁ h₂ z (fun h hh => by
        obtain ⟨c,hc,rfl⟩ := pivotRows_complete hh (projectRows_proper hh)
        exact no c hc)
      exact low.not_ge (ht ▸ circle_bound B z t)
    next => contradiction

theorem checkedCode_sound {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (B : IMat n (d+1))
    (code : ℕ) (cuts : List (Cut d)) (check : checkedCode a B code=some cuts) : CoversBelow B x cuts := by
  obtain ⟨p,_,hp⟩ := Option.bind_eq_some_iff.mp check
  exact checkSplit_sound valid B p cuts hp

theorem checkedCode_complete {a : Arithmetic m} {x : ℝ} (valid : Valid a x) (hx : x≠0)
    (B : IMat n (d+1)) (lower : ∀ z,Positive (intFreq B z) → x≤peak (intFreq B z))
    (v : Direction (d+1)) (hv : ∀ j,0<∑ i,B j i*v i)
    (avoid : Mann.NoTorsionLevel B x v) : ∃ code cuts, checkedCode a B code=some cuts := by
  classical
  have lift (p : Proposal m (d+1)) (cuts) (hh : checkSplit a B p=some cuts) :
      ∃ code cuts, checkedCode a B code=some cuts :=
    ⟨Encodable.encode p,cuts,by simpa [checkedCode] using hh⟩
  by_cases hmax : ∀ t,torusWave B t≤x
  · have href (t : UnitAddCircle) (ht : ∃ N : ℕ,0<N ∧ (N:ℤ) • t=0) :
        torusWave B (fun i => v i • t)≠x := fun he => avoid ⟨t,ht,he⟩
    have hc : levelElement x≠0 := fun h => hx (congrArg Subtype.val h)
    rcases reference_radical_cases (Nat.zero_lt_succ _) (realLevelField x).val.toRingHom B v hv hc hmax href with rad|better
    · obtain ⟨r,s,k₁,k₂,hf,h₁,h₂⟩ := raw_factor_exists valid (augmented B v) rad
      exact lift (.inr (v,r,s,k₁,k₂)) (pivotRows (signCuts a r k₁ k₂)) (by simp [checkSplit,hv,hf,h₁,h₂])
    · obtain ⟨w,hw,b,hb,hall⟩ := better
      have hp : Positive (intFreq B w) := fun i => (Int.cast_pos.mpr (hw i) : (0:ℝ)<((B *ᵥ w) i:ℝ))
      exact (hb.not_ge ((lower w hp).trans (circle_upper B w b hall))).elim
  · push_neg at hmax
    let f := torusWave B - ContinuousMap.const _ x
    obtain ⟨t,hi⟩ := hmax
    obtain ⟨k,hk⟩ := positive_complete a x valid _ f (eval_objective a.g x valid.root B) ⟨t,sub_pos.mpr hi⟩
    exact lift (.inl k) (pivotRows (cutsOf a.g a.l a.u (objective a.g B) k)) (by simp [checkSplit,hk])

end SinSum.RawLower
