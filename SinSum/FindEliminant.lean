module

public import SinSum.EliminantSyntax
public import SinSum.TorusIsolation

@[expose] public section

/-! A terminating exact search for a rational annihilator of the maximum
of the wave associated to any integer matrix. -/
namespace SinSum.Eliminant
open IdentityGrid IdentityGrid.Term Stationary

def objective {n d : ℕ} (B : IMat n d) := fromWave (Symbolic.waveExpression B)

theorem objective_polyQ {n d : ℕ} (B : IMat n d) :
    (objective B).polyQ=Symbolic.wavePolynomial B := fromWave_polyQ _

def check {n d : ℕ} (B : IMat n d) (D : Data d) : Bool :=
  !Coeffs.equal D.q [] && (equation D (objective B) (constraint d)).zeroCheck

theorem check_iff {n d : ℕ} (B : IMat n d) (D : Data d) :
    check B D=true ↔ Mann.coefficientPolynomial D.q ≠ 0 ∧
      ∀ t z, (equation D (objective B) (constraint d)).eval (assign t z)=0 := by
  have hz : Coeffs.equal D.q []=true ↔ Mann.coefficientPolynomial D.q=0 :=
    Coeffs.equal_spec D.q []
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,zeroCheck_iff]
  constructor
  · exact fun ⟨hn,h⟩ => ⟨fun hq => hn (hz.mpr hq),fun t z => h _⟩
  · rintro ⟨hn,h⟩
    refine ⟨fun hq => hn (hz.mp hq),fun v => ?_⟩
    have he : v = assign (v none) (fun i => v (some i)) := by funext i; cases i <;> rfl
    calc
      _ = _ := congrArg (fun w => (equation D (objective B) (constraint d)).eval w) he
      _ = 0 := h (v none) (fun i => v (some i))

theorem certificate_exists {n d : ℕ} (B : IMat n d) : ∃ D, check B D=true := by
  let p := objective B
  let q := constraint d
  obtain ⟨F,hF⟩ := maximumData_exists p.polyQ q.polyQ
  obtain ⟨cs,hcs⟩ := Mann.exists_coefficients F.q
  obtain ⟨w,hw⟩ := represent_remainder F.V p
  choose u hu using fun i => represent_lifted (F.U i)
  let D : Data d := ⟨F.N,F.exponent,cs,w,List.ofFn (fun i => u (.inl i)),List.ofFn (fun i => u (.inr i))⟩
  have hU (i : Coord d) : D.u i=u i := by cases i <;> simp [Data.u,D]
  refine ⟨D,(check_iff B D).mpr ⟨hcs ▸ hF.2.1,fun t z => (equation_at D p q t z).mpr ?_⟩⟩
  have he := MaximumData.identity hF t z
  simp only [aeval_polyQ] at he
  simpa only [hU,D,hw,hu,hcs,actualResidual] using he

theorem certificate_sound {n d : ℕ} (B : IMat n d) (D : Data d) (hd : check B D=true) :
    TorusGrid.Annihilates B D.q := by
  obtain ⟨hn,he⟩ := (check_iff B D).mp hd
  let p := objective B
  let W := fun v : ℝ × (Coord d → ℝ) => D.w.eval (assign v.1 v.2)
  have hc : Continuous W := by
    apply (continuous_eval D.w).comp
    apply continuous_pi
    intro i
    cases i with
    | none => exact continuous_fst
    | some j => exact (continuous_apply j).comp continuous_snd
  obtain ⟨x,hx,hm,hr⟩ := circle_maximum_annihilated D.N D.exponent
    (Mann.coefficientPolynomial D.q) p.polyQ W hc (by
      intro t z hgrad
      have ha := (equation_at D p (constraint d) t z).mp (he t z)
      have hh (i) : actualResidual D.N p (constraint d) t z i=0 := by
        unfold actualResidual
        rw [constraint_polyQ,sub_eq_zero]
        exact hgrad i
      simpa only [hh,mul_zero,Finset.sum_const_zero,aeval_polyQ,W] using ha)
  have hP : p.polyQ=Symbolic.wavePolynomial B := objective_polyQ B
  rw [hP] at hm hr
  have hg : IsGreatest (Set.range (torusWave B)) (MvPolynomial.aeval x (Symbolic.wavePolynomial B)) := by
    rw [←Symbolic.wavePolynomial_range]
    exact ⟨⟨x,hx,rfl⟩,fun _ ⟨z,hz,hev⟩ => hev ▸ hm z hz⟩
  exact ⟨hn,by rwa [TorusGrid.maximum,hg.csSup_eq]⟩

def proposal (d k : ℕ) : Data d :=
  (Encodable.decode (α:=Data d) k).getD ⟨0,0,[],.c 0,[],[]⟩

theorem proposal_exists {n d : ℕ} (B : IMat n d) :
    ∃ k : ℕ, check B (proposal d k)=true := by
  obtain ⟨D,hD⟩ := certificate_exists B
  exact ⟨Encodable.encode D,by simpa [proposal] using hD⟩

def annihilator {n d : ℕ} (B : IMat n d) : List ℚ :=
  (proposal d (Nat.find (proposal_exists B))).q

theorem annihilator_spec {n d : ℕ} (B : IMat n d) :
    TorusGrid.Annihilates B (annihilator B) :=
  certificate_sound B _ (Nat.find_spec (proposal_exists B))

end SinSum.Eliminant
