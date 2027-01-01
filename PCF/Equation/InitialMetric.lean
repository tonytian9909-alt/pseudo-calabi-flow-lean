module

public import PCF.Flow.FormProblem
public import PCF.ShortTime.MetricUniqueness
public import PCF.Convergence.CovariantLimit
public import Kahler.ExactPotential

/-! # Starting the scalar flow from a cohomologous initial metric

The input is a pair of smooth closed positive forms and de Rham
exactness of their difference. The background linear theory constructs
a smooth representative of energy zero. The two conclusions compare
all smooth solutions of the curvature equation from the same initial
metric, without prescribing additive constants on competing paths.
-/
@[expose] public section
namespace PCF.Flow
open scoped ComplexOrder ContDiff
open Kahler MeasureTheory NormalizedChart

variable {X κ : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {G : a.Form} (K : G.IsKahler)
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  {H : a.Form} (L : H.IsKahler) (same : Nonempty (H.diff G).DeRhamPrimitive)
  (hn : 0 < n) {β : ℝ} (pos : 0 < β) (lt : β < 1)

include ν L same hn pos lt in
/-- No information about the flow, its pressures or properness enters
the construction of the initial scalar representative. -/
theorem initial_of_metric :
    let h := K.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    b.HeatExistence → Schauder.WholeSpace (Fin n → ℂ) β →
      ∃ φ, a.SmoothScalar φ ∧ HasMetric G H φ ∧
        ∃ u, b.Represents u φ ∧ b.aubinMabuchi ν u φ = 0 := by
  intro h
  let := h.potential.chartMetric
  intro b heat est
  let c := chart b ν b.chartMetric_background h.smooth hn pos lt
  have solve : b.ClassicalPoisson ν :=
    c.background_poisson ν (c.frozen_of_schauder heat est)
  obtain ⟨φ,sm,metric⟩ := h.potential_of_same_class L.locallyKahler solve same
  have eq : HasMetric G H φ := metric
  obtain ⟨u,p⟩ := h.represented (φ := φ) (fun i => (sm i).of_le (by simp))
    (fun i y hy => (eq i y hy).symm ▸ L.positive i y hy)
  let state := normalize ν h.atlas.cutoffs (h.compatible.smoothScalar_iff.mpr sm) p
  exact ⟨state.val,h.compatible.smoothScalar_iff.mp state.property.1,
    eq.shift (b.aubinMabuchi ν u φ),state.property.2⟩

variable {q : ℝ} (hq : 2 * (n : ℝ) < q) (gap : β < 1 - 2 * (n : ℝ) / q)

include L same in
/-- The flow starts at the prescribed metric. The only class hypothesis
is exactness of the difference of the two real forms. -/
theorem global_of_metric :
    let h := K.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let hd := b.chartMetric_background
    ∀ (spatial : n ≠ 1 → LCMA.SpatialInputs h.atlas)
      (curve : n = 1 → b.RiemannianHeat)
      (lunardi : Schauder.Lunardi (2*n) β)
      (ref : b.SobolevReference)
      (ch : b.ChenHeGlobal q),
      let curveHeat := fun h₁ => (curve h₁).existence hd.connected (by simpa using hn) h.smooth.metricRegular
      let est := lunardi.complex hn pos lt
      let gain := (ch.estimate.localize h.atlas.cutoffs ν).potentialEstimate ν
        hd h.smooth hn hq (pos.trans gap) le_rfl h.atlas.cutoffs
      let moving := ref.estimates h.atlas.cutoffs ν h.smooth (Fintype.card_fin n) hn
      let p := b.extend_poincare h.atlas.cutoffs ν hd h.smooth moving.1
      let s := b.extend_sobolev h.atlas.cutoffs ν hd h.smooth moving.2
      let d := continuation b ν hd h.smooth hn pos lt spatial curveHeat est p s hq gap gain
      d.cover.StaticEstimates →
        ∃ U, UniqueMetricFlow h ν H U ∧ FormSolution h ν (U 0) U := by
  intro h
  let := h.potential.chartMetric
  intro b hd spatial curve lunardi ref ch curveHeat est gain moving p s d e
  have heat := background_heat b hd h.smooth hn spatial curveHeat
  obtain ⟨φ,sm,eq,z,rep₀,zero⟩ := initial_of_metric K ν L same hn pos lt heat est
  have reg : φ ∈ a.Test4 := fun i => (sm i).of_le (by simp)
  have positive (i) (y) (hy : y ∈ (a.e i).source) :
      (G.coeff i y + a.hessian φ i y).PosDef := by
    rw [eq i y hy]
    exact L.positive i y hy
  obtain ⟨_,_,_,_,sol,uniq⟩ := global_of_form K ν hn pos lt hq gap
    spatial curve lunardi ref ch e φ reg positive
  refine ⟨_,UniqueMetricFlow.of_classical hd hn pos lt eq rep₀ zero heat est (uniq sm).1,?_⟩
  rw [(uniq sm).1.initial]
  exact sol

include L same in
/-- The same initial metric and trajectory are retained under properness.
The estimates hold from time zero. -/
theorem convergence_of_metric :
    let h := K.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let hd := b.chartMetric_background
    ∀ (spatial : n ≠ 1 → LCMA.SpatialInputs h.atlas.ballRefinement)
      (curve : n = 1 → b.RiemannianHeat)
      (lunardi : Schauder.Lunardi (2*n) β)
      (ref : b.SobolevReference)
      (ch : b.ChenHeGlobal q)
      (_ : (ComplexCover.Form.metric b).DarvasComparison)
      (_ : (ComplexCover.Form.metric b).BermanMinimum)
      (_ : (ComplexCover.Form.metric b).BermanUniqueness),
      let curveHeat := fun h₁ => (curve h₁).existence hd.connected (by simpa using hn) h.smooth.metricRegular
      let est := lunardi.complex hn pos lt
      let gain := ((ch.rechart h.atlas.ballRechart h.smooth).estimate.localize
        h.atlas.ballRefinement.cutoffs ν).potentialEstimate ν hd.onBalls h.smooth.onBalls
        hn hq (pos.trans gap) le_rfl h.atlas.ballRefinement.cutoffs
      let moving := ref.estimates h.atlas.cutoffs ν h.smooth (Fintype.card_fin n) hn
      let p := b.extend_poincare h.atlas.cutoffs ν hd h.smooth moving.1
      let s := b.extend_sobolev h.atlas.cutoffs ν hd h.smooth moving.2
      let preserves := preserves_on_original ν hd h.smooth hn pos lt curveHeat est spatial
      let r := h.atlas.ballRechart
      let d := continuation b.onBalls ν hd.onBalls h.smooth.onBalls hn pos lt spatial
        (fun e => (curveHeat e).onBalls) est
        ((r.poincare_iff ν h.atlas.cutoffs r.atlas.cutoffs b).mpr p)
        ((r.sobolev_iff ν h.atlas.cutoffs r.atlas.cutoffs b n).mpr s) hq gap gain
      d.cover.StaticEstimates →
        ∃ U, UniqueMetricFlow h ν H U ∧ FormSolution h ν (U 0) U ∧
          (IsProper ν b preserves hd.connected → CovariantLimit b ν U 0) := by
  intro h
  let := h.potential.chartMetric
  intro b hd spatial curve lunardi ref ch lo minimum rigid
    curveHeat est gain moving p s preserves r d e
  have heat : b.HeatExistence := (r.heatExistence_iff b).mp
    (background_heat b.onBalls hd.onBalls h.smooth.onBalls hn spatial
      (fun h₁ => (curveHeat h₁).onBalls))
  obtain ⟨φ,sm,eq,z,rep₀,zero⟩ := initial_of_metric K ν L same hn pos lt heat est
  have reg : φ ∈ a.Test4 := fun i => (sm i).of_le (by simp)
  have positive (i) (y) (hy : y ∈ (a.e i).source) :
      (G.coeff i y + a.hessian φ i y).PosDef := by
    rw [eq i y hy]
    exact L.positive i y hy
  obtain ⟨u₀,rep,_,_,sol,uniq,limit⟩ := convergence_of_form K ν hn pos lt hq gap
    spatial curve lunardi ref ch lo minimum rigid e φ reg positive
  have flow := UniqueMetricFlow.of_classical hd hn pos lt eq rep₀ zero heat est (uniq sm).1
  refine ⟨_,flow,?_,fun proper => ?_⟩
  · rw [(uniq sm).1.initial]
    exact sol
  · have level := ((rep.zero_of_same rep₀).aubinMabuchi_eq_of_zero b ν φ).trans zero
    have e := limit proper
    rw [startTimes_smooth sm,level] at e
    exact e.covariant h.smooth flow.path

end PCF.Flow
