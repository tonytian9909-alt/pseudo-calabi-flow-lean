module

public import PCF.Equation.CurvatureGauge
public import PCF.Equation.Charts.NormalizedChart
public import PCF.ShortTime.ScalarOverlap
public import PCF.ShortTime.ChartHeat
public import PCF.Equation.MetricEquation

/-! # Uniqueness for a prescribed initial metric

A smooth competitor solves (6.4) with unrestricted additive constants.
We normalize it by its own energy and compare at time zero using equality
of the initial metrics. Uniqueness of the scalar pressure system then
identifies the normalized functions on any common time interval starting at zero.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {G H : a.Form} {h : G.LocallyKahler} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {U V : ℝ → X → ℝ}

/-- Comparison of arbitrary gauges on any common forward interval. -/
def ComparesPotentials (h : G.LocallyKahler) (ν : Measure (Fin n → ℂ))
    [ν.IsAddHaarMeasure] (H : a.Form) (U : ℝ → X → ℝ) : Prop :=
  ∀ I : Set ℝ, Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I → I ⊆ Ici 0 →
    ∀ V, CurvaturePath h.potential ν V I → HasMetric G H (V 0) →
    ∃ d : ℝ → ℝ, ContDiffOn ℝ ∞ d I ∧
      ∀ t ∈ I, U t = (fun x => V t x - d t) ∧
        ∀ v, h.potential.Represents v (V t) → h.potential.aubinMabuchi ν v (V t) = d t

/-- Equation (6.4) with an initial metric. The distinguished solution
lies in H₀. Competitors need satisfy neither a pressure equation nor an
energy condition. -/
structure UniqueMetricFlow (h : G.LocallyKahler) (ν : Measure (Fin n → ℂ))
    [ν.IsAddHaarMeasure] (H : a.Form) (U : ℝ → X → ℝ) : Prop where
  initial : HasMetric G H (U 0)
  path : CurvaturePath h.potential ν U (Ici 0)
  normalized : EnergyLevel h.potential ν U (Ici 0) 0
  compare : ComparesPotentials h ν H U
  coefficients : ∃ g, UniqueMetricEvolution h ν H g ∧
    ∀ t ∈ Ici 0, HasMetric G (g t) (U t)

namespace UniqueMetricFlow
variable {I : Set ℝ} (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I)
  (start : 0 ∈ I) (sub : I ⊆ Ici 0)

include cv unique start sub in
omit [ConnectedSpace X] in
theorem metric_eq (sol : UniqueMetricFlow h ν H U) (path : CurvaturePath h.potential ν V I)
    (init : HasMetric G H (V 0)) (t : ℝ) (ht : t ∈ I) (i : κ) (y : Fin n → ℂ) :
    G.coeff i y + a.hessian (U t) i y = G.coeff i y + a.hessian (V t) i y := by
  obtain ⟨d,_,e⟩ := sol.compare I cv unique start sub V path init
  rw [(e t ht).1, a.hessian_sub_const]

include cv unique start sub in
omit [ConnectedSpace X] in
theorem eqOn (sol : UniqueMetricFlow h ν H U) (path : CurvaturePath h.potential ν V I)
    (init : HasMetric G H (V 0)) (zero : EnergyLevel h.potential ν V I 0) :
    EqOn U V I := by
  obtain ⟨d,_,e⟩ := sol.compare I cv unique start sub V path init
  intro t ht
  obtain ⟨v,_,p⟩ := path.equation t ht
  have z := ((e t ht).2 v p.represented).symm.trans (zero t ht v p.represented)
  rw [(e t ht).1,z]
  exact funext fun _ => sub_zero _

theorem compares_metric (hd : h.potential.BackgroundDistance) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1)
    (heat : h.potential.HeatExistence) (est : Schauder.WholeSpace (Fin n → ℂ) β)
    (init : HasMetric G H (U 0)) (path : CurvaturePath h.potential ν U (Ici 0))
    (comp : ComparesPotentials h ν H U) :
    ∃ g, UniqueMetricEvolution h ν H g ∧ ∀ t ∈ Ici 0, HasMetric G (g t) (U t) := by
  obtain ⟨g,flow,eq⟩ := path.metricEvolution (convex_Ici _) (uniqueDiffOn_Ici _)
  refine ⟨g,⟨(eq 0 self_mem_Ici).coeff_eq init,flow,?_⟩,eq⟩
  intro I cv unique start sub k e first
  obtain ⟨V,pv,ev⟩ := e.curvaturePath cv unique hd hn pos lt heat est
  have initV : HasMetric G H (V 0) :=
    fun i y hy => (ev 0 start i y hy).trans (first i y hy)
  obtain ⟨d,_,same⟩ := comp I cv unique start sub V pv initV
  intro t ht i y hy
  rw [← eq t (sub ht) i y hy,(same t ht).1,a.hessian_sub_const]
  exact ev t ht i y hy

/-- Only the background data used to form the chart enter this
comparison. In particular there is no analytic estimate on the competitor. -/
theorem of_classical (hd : h.potential.BackgroundDistance) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1) {φ : X → ℝ}
    (p : HasMetric G H φ) {u : h.atlas.Potential} (rep : h.potential.Represents u φ)
    (zero : h.potential.aubinMabuchi ν u φ = 0)
    (heat : h.potential.HeatExistence) (est : Schauder.WholeSpace (Fin n → ℂ) β)
    (sol : ClassicalSolution h.potential ν φ U) : UniqueMetricFlow h ν H U := by
  have start := sol.initial
  have level : EnergyLevel h.potential ν U (Ici 0) 0 := by
    have q : h.potential.Represents u (U 0) := start.symm ▸ rep
    have e := sol.energyLevel q
    rwa [start,zero] at e
  have initU : HasMetric G H (U 0) := start.symm ▸ p
  have comp : ComparesPotentials h ν H U := by
    intro I cv unique iz sub V path init
    let c := NormalizedChart.chart h.potential ν hd h.smooth hn pos lt
    obtain ⟨d,sm,shifted,energy⟩ := CurvaturePath.normalize c path cv unique
    let W := fun t x => V t x - d t
    obtain ⟨v,_,eq⟩ := shifted.equation 0 iz
    have z := energy 0 iz v eq.represented
    have first : W 0 = φ :=
      (init.shift (d 0)).eq_of_level (h := h) p eq.represented rep (z.trans zero.symm)
    have same := c.unique_scalar_on ν h.smooth (c.frozen_of_schauder heat est) I cv iz
      (start.trans first.symm) (fun i => (sol.smooth i).mono (prod_mono sub Subset.rfl))
      (fun t ht => (sol.equation t (sub ht)).mono sub) shifted.smooth (shifted.scalar cv unique energy)
    refine ⟨d,sm,fun t ht => ⟨same ⟨ht,sub ht⟩,?_⟩⟩
    intro v r
    have e := energy t ht _ (r.shift (d t))
    exact sub_eq_zero.mp ((r.aubinMabuchi_shift h.atlas.cutoffs ν (d t)).symm.trans e)
  exact ⟨initU,sol.curvature,level,comp,
    compares_metric hd hn pos lt heat est initU sol.curvature comp⟩

end UniqueMetricFlow
end PCF.Flow
