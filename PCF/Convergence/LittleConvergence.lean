module

public import PCF.Continuation.LittleInitial
public import PCF.Convergence.PositiveRestart

/-! # One limit and one decay exponent for normalized little Hölder data -/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory
open scoped ContDiff

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]

namespace Analysis
variable (r : c.Analysis) (e : c.Estimates)

variable [PseudoMetricSpace H] {G W Z : Type*} [Group G] [MulAction G H]
    {base : H} (d : HigherData r)
    (act : c.Action G base)
    (geo : letI := TopologicalSpace.induced c.coord inferInstance
      ∀ l, IsCscK c.model d.obs l →
        Nonempty (LocalGeometry G W Z c.model d.obs c.coord l))
include act geo

include r e

/-- Pick a single geometric solution at the unit restart. The estimates
for shorter waiting times are taken from the same original trajectory. -/
theorem convergence_little (initial : E) (adm : initial ∈ P.U)
    (z : c.energy initial = 0) :
    ∃ u : ℝ → E, u 0 = initial ∧ c.NormalizedPath u ∧
      (∀ v, v 0 = initial → (P.evolution ι log).Solution v (Ici 0) → EqOn u v (Ici 0)) ∧
      (ProperModulo G base c.model.mabuchi →
        ∃ y, IsCscK c.model d.obs y ∧ PositiveExponential d.errors (c.state ∘ u) y) := by
  obtain ⟨u,init,path,unique⟩ := r.long_time_little e initial adm z
  refine ⟨u,init,path,unique,fun proper => ?_⟩
  obtain ⟨φ,_,_,uniq,conv⟩ := r.convergence e d act geo (c.state (u 1))
  obtain ⟨y,hy,rate⟩ := conv proper
  have eq := uniq _ (by rw [zero_add]) (path.restart 1 one_pos)
  have late := rate.congr (eq.mono Ioi_subset_Ici_self)
  let inputs := r.assembled e
  let moments := inputs.envelopes.toMomentInputs (inputs.geometry.of_volume _ inputs.mean) inputs.energy
  refine ⟨y,hy,?_⟩
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  exact PositiveExponential.of_restart (d.limits) d.comparison
    (inputs.energy.toEstimates moments inputs.waiting) inputs.continuation
    (LCMA.scaleResolvent_of_tested _ inputs.lcma).uniform.traceEstimate
    r.criterion d.higher path.restart hy late

end Analysis
end PCF.Flow.CoverModel

