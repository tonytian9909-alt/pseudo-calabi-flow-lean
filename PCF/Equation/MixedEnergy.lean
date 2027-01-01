module

public import Kahler.Energy.AubinMixed
public import PCF.Flow.ManifoldTheorems

/-! # The energy normalization in mixed powers

Tian–Zheng §6.1, the energy slice in mixed powers.

The properness domain, the evolving potentials and the limiting potential
all use the normalized mixed integral of the same reference metric.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped Manifold ContDiff

section Cover

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- Identify the domain of properness without choosing a representative. -/
theorem NormalizedChart.mem_potentials_iff_mixed {φ : X → ℝ} :
    φ ∈ potentials b ν ↔
      a.SmoothScalar φ ∧ ∃ u, ∃ p : b.Represents u φ, p.mixedEnergy ν = 0 := by
  constructor
  · rintro ⟨s,u,p,z⟩
    exact ⟨s,u,p,(p.aubinMabuchi_eq_mixedEnergy ν a.cutoffs).symm.trans z⟩
  · rintro ⟨s,u,p,z⟩
    exact ⟨s,u,p,(p.aubinMabuchi_eq_mixedEnergy ν a.cutoffs).trans z⟩

theorem energyLevel_iff_mixed {U : ℝ → X → ℝ} {I : Set ℝ} {E : ℝ} :
    EnergyLevel b ν U I E ↔
      ∀ t ∈ I, ∀ u, ∀ p : b.Represents u (U t), p.mixedEnergy ν = E := by
  constructor <;> intro h t ht u p
  · exact (p.aubinMabuchi_eq_mixedEnergy ν a.cutoffs).symm.trans (h t ht u p)
  · exact (p.aubinMabuchi_eq_mixedEnergy ν a.cutoffs).trans (h t ht u p)

end Cover

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X} {h : g.IsKahler}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ}
  {m : ℝ → HermitianField (Fin n) X}

local notation "H" => h.toForm.locallyKahler

theorem TangentFlow.mixed_normalized (flow : TangentFlow h ν g₀ m U)
    {t : ℝ} (ht : t ∈ Ici 0) :
    letI := (H).potential.chartMetric
    ∃ u, ∃ p : (H).potential.Represents u (U t), p.mixedEnergy ν = 0 := by
  let := (H).potential.chartMetric
  obtain ⟨_,⟨u,p,_⟩,_⟩ := flow.pressure t ht
  exact ⟨u,p,energyLevel_iff_mixed.mp flow.normalized t ht u p⟩

theorem TangentLimit.mixed_normalized {gLim : HermitianField (Fin n) X} {ψ : X → ℝ}
    (lim : TangentLimit h ν m U gLim ψ) :
    letI := (H).potential.chartMetric
    ∃ v, ∃ p : (H).potential.Represents v ψ, p.mixedEnergy ν = 0 := by
  let := (H).potential.chartMetric
  obtain ⟨v,p,z⟩ := lim.normalized
  exact ⟨v,p,(p.aubinMabuchi_eq_mixedEnergy ν (H).atlas.cutoffs).symm.trans z⟩

end PCF.Flow
