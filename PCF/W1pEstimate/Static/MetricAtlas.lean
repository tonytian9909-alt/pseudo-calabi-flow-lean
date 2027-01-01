module

public import PCF.W1pEstimate.Static.MetricSlice
public import PCF.W1pEstimate.Static.TraceRegular
public import Kahler.ScalarPairing

/-! # The two gradient lengths in the metric comparison

Use the same scalar F in both norms. The ordinary contractions give
continuity in the moving metric. The background cofactor gives continuity
of the background gradient without any change of integration measure.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static
open Kahler Trace MeasureTheory Measure

variable {X E V κ : Type*} [MeasurableSpace X] [MetricSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] {n : ℕ} {s : X → NormalPair (Fin n) E}
  {ν μ : Measure X} {ω : Measure V} {a : PotentialAtlas κ μ ω s} {q : X → E → X}
  {p l A K : ℝ}

theorem Trace.ChartTests.fixed_gradient (h : ChartTests a p l) (cut : a.Cutoffs q) :
    Continuous fun x => fixedGradientAt (s x) := by
  have df (x : X) := (s x).smooth_F.differentiableAt (by norm_num)
  have rf (x : X) := (s x).real_F
  have hf := h.F.self df rf
  have c : a.Scalar (fun x => densityAt (s x)) (fun x => (s x).F) := ⟨hf.smooth, hf.change⟩
  have hc := ((c.realTest c df rf).continuousBackground cut).2
  refine hc.sqrt.congr fun x => ?_
  rw [(s x).normalPairing_self, (s x).normSq_re]
  rfl

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν] [BorelSpace V]
  [FiniteDimensional ℝ V] [IsAddHaarMeasure ω]

theorem MetricSlice.of_atlas
    (ha : ∀ x, |((s x).phi (s x).x).re| ≤ A) (hr : ∀ x i j, -K ≤ (s x).R i j)
    (change : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (densityAt (s x)))))
    (cut : a.Cutoffs q) (h : ChartTests a p (traceLambda n K)) :
    MetricSlice ν μ p A K s := by
  have cf : Continuous fun x => densityAt (s x) :=
    a.continuous_of_sections cut.sections fun i => (h.F.smooth i).continuousOn
  have := finite_exp_density cf change
  exact ⟨ha, hr, cf, h.continuous_gradient cut.sections, h.fixed_gradient cut, change,
    .of_charts (h.regular cut.sections) h⟩

end PCF.ContinuationEstimates.Static
