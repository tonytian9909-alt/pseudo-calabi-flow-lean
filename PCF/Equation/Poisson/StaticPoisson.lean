module

public import PCF.Equation.Poisson.AnchoredLaplacian
public import PCF.ShortTime.FrozenUniqueness
public import Kahler.Parabolic.FrozenBounds
public import Kahler.Heat.HeatResolvent
public import Kahler.Heat.HeatExtension
public import Kahler.SurjectionPath

/-! # Linear solvability before defining pressure or a flow

Local solvability with zero initial value supplies a resolvent.
The rank-one correction and the inclusion are compact. Thus the kernel
calculation suffices. A second, purely elliptic version records exactly
what a continuity argument would need, independently of heat theory.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Function

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

/-- Only the range condition is assumed. Neither a uniform lifespan
across potentials nor a bound on the solution operator is required. -/
def FrozenHeat : Prop :=
  ∀ u ∈ c.domain, Parabolic.LocalRange ι (c.lap u)

variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

include ν in
theorem FrozenHeat.unit {c : CoverChart H a ι} (heat : c.FrozenHeat)
    {u : E} (hu : u ∈ c.domain) : ∃ C, Parabolic.Heat ι (c.lap u) 1 C := by
  let := c.completeStrong
  let := c.completeWeak
  exact (heat u hu).heat (c.frozen_rigid ν hu)

include ν in
theorem FrozenHeat.interval {c : CoverChart H a ι} (heat : c.FrozenHeat)
    {u : E} (hu : u ∈ c.domain) (T : ℝ) (ht : 0 < T) :
    ∃ C, Parabolic.Heat ι (c.lap u) T C := by
  obtain ⟨C,h⟩ := heat.unit ν hu
  exact h.extend T ht

include ν in
theorem anchored_bijective (x₀ : X) {u : E} (hu : u ∈ c.domain) {C : ℝ}
    (heat : Parabolic.Heat ι (c.lap u) 1 C) : Bijective (c.anchored x₀ u) := by
  let := c.completeStrong
  let := c.completeWeak
  have rank : IsCompactOperator (((c.ev x₀).comp ι).smulRight (ι c.unit)) :=
    (isCompactOperator_of_locallyCompactSpace_dom ((c.ev x₀).comp ι)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (ι c.unit))
  exact heat.bijective_of_compact c.compact_inclusion rank (c.injective_anchored ν x₀ hu)

theorem solvable_of_heat (heat : c.FrozenHeat) : c.Solvable ν := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro u hu
  obtain ⟨C,h⟩ := heat.unit ν hu
  exact c.solvableAt_of_anchored ν x₀ hu (c.anchored_bijective ν x₀ hu h).2

/-- The elliptic route allows a different estimate constant at every
potential. It only asks for a dense range at the background. -/
theorem solvable_of_estimate (x₀ : X) (base : DenseRange (c.anchored x₀ 0))
    (estimate : ∀ u ∈ c.domain, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v, ‖v‖ ≤ C * (‖c.anchored x₀ u v‖ + ‖ι v‖)) : c.Solvable ν := by
  let := c.completeStrong
  let := c.completeWeak
  have bij := bijective_on_of_compact_estimate c.convex_domain.isPreconnected
    (c.continuous_anchored x₀) c.compact_inclusion
    (fun _ hu => c.injective_anchored ν x₀ hu) estimate c.zero_domain base
  exact fun u hu => c.solvableAt_of_anchored ν x₀ hu (bij u hu).2

end PCF.Flow.CoverChart

