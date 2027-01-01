module

public import Kahler.MongeAmpere.W3Global
public import Kahler.MongeAmpere.MongeAmpereRigidity

/-! # Transferring the Chen–He estimate from a selected solution

For a solvable smooth log density F the constant approximation Fⱼ = F
in Chen–He (4.2) only has to give a bound for one normalized solution.
The comparison argument identifies it with the given solution.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {q : ℝ} {F φ ψ : X → ℝ}

/-- The normalization uses the same background volume as the mass constraint. -/
structure NormalizedDensitySolution (b : a.Potential) (F φ : X → ℝ) : Prop where
  smooth : a.SmoothScalar φ
  positive : b.admissible φ
  mean : (∫ x, φ x ∂b.riemannianVolume) = 0
  density : b.relativeDensity φ = F

theorem NormalizedDensitySolution.unique [CompactSpace X] [ConnectedSpace X]
    (p : b.NormalizedDensitySolution F φ) (r : b.NormalizedDensitySolution F ψ) : φ = ψ :=
  eq_of_relativeDensity_le_of_mean p.positive r.positive (p.density.trans r.density.symm).le
    (p.mean.trans r.mean.symm)

/-- Chen–He, arXiv:1004.0543v2, p. 14, (4.2) for the constant sequence.
Only densities already attained by smooth normalized potentials are tested.
The coefficient is chosen before F, in particular before the trajectory. -/
def ChenHeDensity (b : a.Potential) (q : ℝ) : Prop :=
  CompactSpace X → ConnectedSpace X → b.Smooth → 0 < n → 2 * (n : ℝ) < q →
    ∀ K : ℝ, 0 < K → ∃ L : ℝ, 0 ≤ L ∧ ∀ F, a.SmoothScalar F →
      (∫ x, Real.exp (F x) ∂b.riemannianVolume) = b.riemannianVolume.real univ →
      b.covariantSobolev 1 q F ≤ K → (∃ φ, b.NormalizedDensitySolution F φ) →
        ∃ ψ, b.NormalizedDensitySolution F ψ ∧ b.covariantSobolev 3 q ψ ≤ L

/-- Transfer the bound without changing any exponent, threshold or constant. -/
theorem ChenHeDensity.global (ref : b.ChenHeDensity q) : b.ChenHeGlobal q := by
  intro compact conn hb hn hq K hk
  obtain ⟨L,nn,choose⟩ := ref compact conn hb hn hq K hk
  refine ⟨L,nn,fun φ data => ?_⟩
  obtain ⟨sm,pos,mean,reg,mass,size⟩ := (chenHeData_iff_covariant hb).mp data
  have p : b.NormalizedDensitySolution (b.relativeDensity φ) φ := ⟨sm,pos,mean,rfl⟩
  obtain ⟨ψ,r,bound⟩ := choose _ reg mass size ⟨φ,p⟩
  rwa [p.unique r]

theorem ChenHeGlobal.density (ref : b.ChenHeGlobal q) : b.ChenHeDensity q := by
  intro compact conn hb hn hq K hk
  obtain ⟨L,nn,cap⟩ := ref compact conn hb hn hq K hk
  refine ⟨L,nn,?_⟩
  rintro F reg mass size ⟨φ,p⟩
  refine ⟨φ,p,cap φ ((chenHeData_iff_covariant hb).mpr ?_)⟩
  rw [p.density]
  exact ⟨p.smooth,p.positive,p.mean,reg,mass,size⟩

theorem chenHeDensity_iff_global : b.ChenHeDensity q ↔ b.ChenHeGlobal q :=
  ⟨ChenHeDensity.global,ChenHeGlobal.density⟩

end Kahler.ComplexCover.Potential
