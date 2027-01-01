module

public import PCF.Flow.ConvergenceObservables

/-! # Spatial smoothness on closures in the restart coordinates

Take pointwise limits in the strong coordinates. Derivative estimates
are required only on the original states. For the velocity, these
estimates come from a positive waiting time. There is no assertion
about high derivatives on a whole ball of initial data.
-/
@[expose] public section
namespace PCF.Flow.CoverModel.HigherData
open Kahler Spatial MeasureTheory Set PCF.Flow.ParabolicTheory

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis} (d : HigherData r)
  {U : Set H}

private theorem dense_states [TopologicalSpace H] (U : Set H) :
    Dense {h : ↥(closure U) | h.val ∈ U} := by
  change Dense ((Subtype.val : ↥(closure U) → H) ⁻¹' U)
  simp [Subtype.dense_iff,inter_eq_right.mpr subset_closure]

theorem potential_family (bound : UniformGeometry d.obs U) (i : κ) :
    letI := TopologicalSpace.induced c.coord inferInstance
    BallFamily {h : ↥(closure U) | h.val ∈ U}
      (fun h => a.localScalar (c.family.φ h.val) i) := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  have coord : Continuous c.coord := continuous_induced_dom
  refine d.unitAtlas.ballfamily_of (f := fun h : ↥(closure U) => c.family.φ h.val)
    (dense_states U) ?_ (fun h _ => c.smoothGeometry.smooth h.val) ?_ i
  · intro x
    exact ((c.ev x).continuous.comp (ι.continuous.comp
      (coord.comp continuous_subtypeVal))).congr fun h => c.potential h.val x
  · intro k
    obtain ⟨C,hC⟩ := bound.1 k
    exact ⟨C,fun h hh => hC h.val hh⟩

/-- Restore the background potential before differentiating the metric. -/
theorem total_family (bound : UniformGeometry d.obs U) (i : κ) :
    letI := TopologicalSpace.induced c.coord inferInstance
    BallFamily {h : ↥(closure U) | h.val ∈ U}
      (fun h => (c.family.u h.val).v i) := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  exact d.unitAtlas.total_family (u := fun h : ↥(closure U) => c.family.u h.val)
    (f := fun h => c.family.φ h.val) c.smoothGeometry.background
    (fun h => c.family.represents h.val) (d.potential_family bound) i

variable [CompleteSpace Y]
include d

theorem speed_family (speedReg : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ U,
    OnBalls (a.localScalar (c.model.flowSpeed h)) ∧
    ballNorm (a.localScalar (c.model.flowSpeed h)) k ≤ C) (i : κ) :
    letI := TopologicalSpace.induced c.coord inferInstance
    BallFamily {h : ↥(closure U) | h.val ∈ U}
      (fun h => a.localScalar (c.model.flowSpeed h.val) i) := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  have coord : Continuous c.coord := continuous_induced_dom
  have vel := r.continuous_flowSpeed (g := (Subtype.val : ↥(closure U) → H))
    (coord.comp continuous_subtypeVal)
  have point (x : X) : Continuous (fun h : ↥(closure U) => c.model.flowSpeed h.val x) := by
    have fixed : Continuous (fun h : ↥(closure U) => (h,x)) :=
      continuous_id.prodMk continuous_const
    simpa only [Function.comp_def] using vel.comp fixed
  refine d.unitAtlas.ballfamily_of (f := fun h : ↥(closure U) => c.model.flowSpeed h.val)
    (dense_states U) point ?_ ?_ i
  · obtain ⟨_,_,reg⟩ := speedReg 0
    exact fun h hh => d.unitAtlas.smooth_of_ball fun j _ hy => (reg h.val hh).1.at_ball j hy
  · intro k
    obtain ⟨C,_,cap⟩ := speedReg k
    exact ⟨C,fun h hh => (cap h.val hh).2⟩

/-- The same waiting time works for every order. The bound at a fixed
order is uniform over all solutions and starting times in the window. -/
theorem window_speed_family (tr : LCMA.TraceEstimate c.model.toFamily)
    (U : Set H) (hf : c.model.FBound U) (τ : ℝ) (ht : 0 < τ) (i : κ) :
    letI := TopologicalSpace.induced c.coord inferInstance
    let W := interiorStates c.model U τ
    BallFamily {h : ↥(closure W) | h.val ∈ W}
      (fun h => a.localScalar (c.model.flowSpeed h.val) i) :=
  d.speed_family (r.speed_regular d.unitAtlas tr U hf τ ht) i

end PCF.Flow.CoverModel.HigherData
