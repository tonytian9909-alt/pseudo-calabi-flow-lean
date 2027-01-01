module

public import PCF.Flow.ConvergenceObservables
public import PCF.Stability.Projection.OrbitDensityBound

/-! # Uniform estimates after recentering interior windows

A displacement bound at the base controls the background log density.
For each interior state, translate its entire witnessing window by the
same element. The element may be chosen independently for each state.
Both the window length and the waiting time are unchanged.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory

variable {H X : Type*}

theorem UniformGeometry.mono {q : Observables H X} {U V : Set H}
    (h : UniformGeometry q V) (sub : U ⊆ V) : UniformGeometry q U := by
  refine ⟨fun k => ?_,?_⟩
  · obtain ⟨C,bound⟩ := h.1 k
    exact ⟨C,fun x hx => bound x (sub hx)⟩
  · obtain ⟨C,bound⟩ := h.2
    exact ⟨C,fun x hx => bound x (sub hx)⟩

namespace CoverModel

variable {κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {G : Type*} [Group G] [MulAction G H] {base : H}

/-- A fixed change on each window preserves all endpoint conditions. -/
theorem Pullback.recentered_interiorStates {A : PCF.ParabolicTheory.Operator E F}
    {c : CoverModel H a ν A} (act : c.Pullback G base)
    (normal : c.charts.Normalized ν (haar := haar)) (allowed : G → Prop) (U : Set H) (τ : ℝ) :
    {y | ∃ g : G, allowed g ∧ ∃ x ∈ interiorStates c.model U τ, g • x = y} ⊆
      interiorStates c.model {y | ∃ g : G, allowed g ∧ ∃ x ∈ U, g • x = y} τ := by
  rintro _ ⟨g,hg,_,⟨φ,I,s,t,sol,hw,sub,into,rfl⟩,rfl⟩
  exact ⟨_,I,s,t,act.solution normal g sol,hw,sub,
    fun j hj => ⟨g,hg,φ j,into hj,rfl⟩,rfl⟩

variable [PseudoMetricSpace H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis}

/-- Add the log-density bound on the old region to the one on the
bounded part of the base orbit, before selecting a group element. -/
theorem Action.recentered_fBound (act : c.Action G base) (e : c.Estimates) (r : c.Analysis)
    {U : Set H} (hf : c.model.FBound U) (D : ℝ) :
    c.model.FBound {y | ∃ g : G, dist base (g • base) ≤ D ∧ ∃ x ∈ U, g • x = y} := by
  obtain ⟨A,hA,cap⟩ := act.orbit_fBound e r D
  obtain ⟨B,hB,bound⟩ := hf
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  rintro _ ⟨g,hg,x,hx,rfl⟩ z
  rw [act.toPullback.density g x]
  exact (abs_add_le _ _).trans
    (add_le_add (cap _ ⟨⟨g,rfl⟩,hg⟩ z) (bound x hx (act.pre g z)))

/-- All orders and the ellipticity bound are uniform in the choice
of solution, time origin and recentering with displacement at most D. -/
theorem HigherData.uniform_recentered (d : HigherData r) (e : c.Estimates)
    (act : c.Action G base) {U : Set H} (hf : c.model.FBound U) {τ : ℝ} (ht : 0 < τ) (D : ℝ) :
    UniformGeometry d.obs {y | ∃ g : G, dist base (g • base) ≤ D ∧
      ∃ x ∈ interiorStates c.model U τ, g • x = y} := by
  have tr := HigherData.traceEstimate r (e.resolventEstimates r)
  exact (from_density r.criterion tr d.higher _ (act.recentered_fBound e r hf D) τ ht).mono
    (act.toPullback.recentered_interiorStates r.normalized (fun g => dist base (g • base) ≤ D) U τ)

end CoverModel
end PCF.Flow
