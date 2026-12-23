import SinSum.StationaryElimination
import SinSum.ParameterLimit
import SinSum.WavePolynomial

/-! Finite rational polynomial certificates for the maximum of an integer
sine polynomial on any node torus. -/
noncomputable section
open scoped BigOperators Polynomial Polynomial.Bivariate Topology
open Filter
namespace SinSum.Stationary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Lifted (ι : Type*) := MvPolynomial ι (Polynomial ℚ)
def liftP (p : MvPolynomial ι ℚ) : Lifted ι := MvPolynomial.map Polynomial.C p
def lead (N : ℕ) : ℚ[X] := Polynomial.C ((2*N:ℕ):ℚ) * Polynomial.X^2
def lowerGradient (P Q : MvPolynomial ι ℚ) (i : ι) : Lifted ι :=
  MvPolynomial.C Polynomial.X * liftP (MvPolynomial.pderiv i P) - liftP (MvPolynomial.pderiv i Q)

structure MaximumData (ι : Type*) where
  N : ℕ
  exponent : ℕ
  q : ℚ[X]
  H : ℚ[X][Y]
  V : ℚ[X][Y]
  U : ι → Lifted ι

def MaximumData.Valid (D : MaximumData ι) (P Q : MvPolynomial ι ℚ) : Prop :=
  0 < D.N ∧ D.q ≠ 0 ∧ Polynomial.Bivariate.swap D.H =
    Polynomial.X^D.exponent * (Polynomial.C D.q + Polynomial.X*D.V) ∧
  Polynomial.aeval (liftP P) D.H = ∑ i, D.U i * (MvPolynomial.C (lead D.N) *
    MvPolynomial.X i ^ (2*D.N-1) - lowerGradient P Q i)

theorem maximumData_exists (P Q : MvPolynomial ι ℚ) :
    ∃ D : MaximumData ι, D.Valid P Q := by
  classical
  let G := lowerGradient P Q
  let M := ∑ i, ∑ h ∈ (G i).support, ∑ j, h j
  let N := M+1
  have hn : 0<N := Nat.zero_lt_succ _
  have hd (i h) (hm : h ∈ (G i).support) : (∑ j, h j) < 2*N-1 := by
    have hl : (∑ j, h j) ≤ M :=
      (Finset.single_le_sum (fun v _ => Nat.zero_le (∑ j, v j)) hm).trans
      (Finset.single_le_sum (fun i _ => Nat.zero_le (∑ v ∈ (G i).support, ∑ j, v j)) (Finset.mem_univ i))
    dsimp [N]; omega
  have ha : lead N ≠ 0 := by
    unfold lead
    apply mul_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero)
    apply Polynomial.C_ne_zero.mpr; exact_mod_cast Nat.mul_ne_zero (by decide) hn.ne'
  obtain ⟨H,U,hH,hu⟩ := polynomial_certificate (2*N-1) (lead N) ha G hd (liftP P)
  obtain ⟨e,q,V,hq,hs⟩ := split_parameter H hH
  exact ⟨⟨N,e,q,H,V,U⟩,hn,hq,hs,hu⟩

def liftedEval (t : ℝ) (z : ι→ℝ) : Lifted ι →+* ℝ :=
  MvPolynomial.eval₂Hom (Polynomial.aeval t).toRingHom z

private theorem eval_lift (t : ℝ) (z : ι → ℝ) (P : MvPolynomial ι ℚ) :
    liftedEval t z (liftP P) = MvPolynomial.aeval z P := by
  simp [liftedEval,liftP,MvPolynomial.eval₂_map,MvPolynomial.aeval_def]
  congr 1
  exact Subsingleton.elim _ _

private theorem eval_substituted (t : ℝ) (z : ι → ℝ) (P : MvPolynomial ι ℚ) (H : ℚ[X][Y]) :
    liftedEval t z (Polynomial.aeval (liftP P) H) = biv t (MvPolynomial.aeval z P) H := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial k q =>
    simp [biv,Polynomial.aeval_monomial,liftedEval,MvPolynomial.algebraMap_eq]
    exact Or.inl (congrArg (· ^ k) (eval_lift t z P))

/-- Evaluation of the full certificate at arbitrary real coordinates, before
specializing to the stationary points of the perturbed objective. -/
theorem MaximumData.identity {D : MaximumData ι} {P Q : MvPolynomial ι ℚ}
    (hd : D.Valid P Q) (t : ℝ) (z : ι→ℝ) :
    t^D.exponent * (Polynomial.aeval (MvPolynomial.aeval z P) D.q +
      t*biv (MvPolynomial.aeval z P) t D.V) =
      ∑ i, liftedEval t z (D.U i) * (((2*D.N:ℕ):ℝ)*t^2*z i^(2*D.N-1) -
        (t*MvPolynomial.aeval z (MvPolynomial.pderiv i P)-MvPolynomial.aeval z (MvPolynomial.pderiv i Q))) := by
  let ev := liftedEval t z
  have he (i) : ev (MvPolynomial.C (lead D.N)*MvPolynomial.X i^(2*D.N-1)-lowerGradient P Q i) =
      ((2*D.N:ℕ):ℝ)*t^2*z i^(2*D.N-1) -
        (t*MvPolynomial.aeval z (MvPolynomial.pderiv i P)-MvPolynomial.aeval z (MvPolynomial.pderiv i Q)) := by
    have hC (v : ℚ[X]) : ev (MvPolynomial.C v) = Polynomial.aeval t v := by simp [ev,liftedEval]
    have hX (j : ι) : ev (MvPolynomial.X j) = z j := by simp [ev,liftedEval]
    simp only [lowerGradient,map_sub,map_mul,map_pow,hC,hX,lead,Polynomial.aeval_C,Polynomial.aeval_X]
    simp [ev,eval_lift]
  have h := congrArg ev hd.2.2.2
  rw [map_sum] at h
  simp only [map_mul,he] at h
  change liftedEval t z (Polynomial.aeval (liftP P) D.H) = _ at h
  rw [eval_substituted,←biv_swap,hd.2.2.1,map_mul,map_pow,map_add,map_mul] at h
  simpa only [biv,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C,
    AlgHom.coe_toRingHom] using h

theorem MaximumData.stationary {D : MaximumData ι} {P Q : MvPolynomial ι ℚ}
    (hd : D.Valid P Q) (t : ℝ) (z : ι→ℝ)
    (hgrad : ∀ i, (2*D.N:ℕ)*t^2*z i^(2*D.N-1) =
      t*MvPolynomial.aeval z (MvPolynomial.pderiv i P)-MvPolynomial.aeval z (MvPolynomial.pderiv i Q)) :
    t^D.exponent * (Polynomial.aeval (MvPolynomial.aeval z P) D.q +
      t*biv (MvPolynomial.aeval z P) t D.V) = 0 := by
  rw [MaximumData.identity hd t z]
  simp only [hgrad,sub_self,mul_zero,Finset.sum_const_zero]

/-- The perturbation remainder may be any continuous function of the parameter
and the ambient coordinates. Only its product with the parameter survives before the limit. -/
theorem circle_maximum_annihilated (N e : ℕ) (q : ℚ[X]) (P : MvPolynomial (ι⊕ι) ℚ)
    (W : ℝ × ((ι⊕ι)→ℝ) → ℝ) (hW : Continuous W)
    (hstat : ∀ (t : ℝ) (z : (ι⊕ι)→ℝ),
      (∀ i,(2*N:ℕ)*t^2*z i^(2*N-1) =
        t*MvPolynomial.aeval z (MvPolynomial.pderiv i P) -
          MvPolynomial.aeval z (MvPolynomial.pderiv i Penalty.circleConstraint)) →
      t^e * (Polynomial.aeval (MvPolynomial.aeval z P) q+t*W (t,z))=0) :
    ∃ x, Penalty.onCircles x ∧
      (∀ z,Penalty.onCircles z → MvPolynomial.aeval z P≤MvPolynomial.aeval x P) ∧
      Polynomial.aeval (MvPolynomial.aeval x P) q=0 := by
  let t (k : ℕ) := (1:ℝ)/((k:ℝ)+1)
  have ht (k) : 0<t k := by dsimp [t]; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s,hs,z,x,hz,hx,hp,grad⟩ := Penalty.circle_penalty P N ht ht0
  refine ⟨x,hx,hp,?_⟩
  have hs0 := ht0.comp hs.tendsto_atTop
  have limP := (Penalty.eval_continuous P).continuousAt.tendsto.comp hz
  have limW := hW.continuousAt.tendsto.comp (hs0.prodMk_nhds hz)
  have limq := (show Continuous (fun v : ℝ => Polynomial.aeval v q) by fun_prop).continuousAt.tendsto.comp limP
  have equal : ∀ᶠ k in atTop, Polynomial.aeval (MvPolynomial.aeval (z k) P) q+
      t (s k)*W (t (s k),z k)=0 := by
    filter_upwards [grad] with k h
    exact (mul_eq_zero.mp (hstat _ _ h)).resolve_left (pow_ne_zero _ (ht _).ne')
  have zero : Tendsto (fun k => Polynomial.aeval (MvPolynomial.aeval (z k) P) q+
      t (s k)*W (t (s k),z k)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (equal.mono (fun _ hk => hk.symm))
  simpa using tendsto_nhds_unique (limq.add (hs0.mul limW)) zero

theorem MaximumData.at_circle_max {D : MaximumData (ι⊕ι)} {P : MvPolynomial (ι⊕ι) ℚ}
    (hd : D.Valid P Penalty.circleConstraint) :
    ∃ x, Penalty.onCircles x ∧ (∀ z, Penalty.onCircles z → MvPolynomial.aeval z P ≤ MvPolynomial.aeval x P) ∧
      Polynomial.aeval (MvPolynomial.aeval x P) D.q = 0 := by
  let t (k : ℕ) := (1:ℝ)/((k:ℝ)+1)
  have ht (k) : 0 < t k := by dsimp [t]; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨e,he,z,x,hz,hx,hm,hstat⟩ := Penalty.circle_penalty P D.N ht ht0
  refine ⟨x,hx,hm,normalized_limit D.q D.V D.exponent (t:=t ∘ e)
    (y:=fun k => MvPolynomial.aeval (z k) P) (fun k => (ht _).ne') (ht0.comp he.tendsto_atTop) ?_ ?_⟩
  · exact (Penalty.eval_continuous P).continuousAt.tendsto.comp hz
  · exact hstat.mono (fun k hk => MaximumData.stationary hd (t (e k)) (z k) hk)

theorem MaximumData.at_torus_max {n d : ℕ} (B : IMat n d) {D : MaximumData ((Fin d) ⊕ (Fin d))}
    (hd : D.Valid (Symbolic.wavePolynomial B) Penalty.circleConstraint) :
    Polynomial.aeval (sSup (Set.range (torusWave B))) D.q = 0 := by
  obtain ⟨x,hx,hm,hr⟩ := MaximumData.at_circle_max hd
  have hg : IsGreatest (Set.range (torusWave B)) (MvPolynomial.aeval x (Symbolic.wavePolynomial B)) := by
    rw [← Symbolic.wavePolynomial_range]
    exact ⟨⟨x,hx,rfl⟩,fun _ ⟨z,hz,hev⟩ => hev ▸ hm z hz⟩
  rwa [hg.csSup_eq]

end SinSum.Stationary
