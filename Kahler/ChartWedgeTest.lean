module

public import Kahler.ChartWedgeUnits
import Kahler.PotentialPatch
import Mathlib.Tactic.Positivity

/-! # Testing a top exterior power in an arbitrary complex chart

A compactly supported test in the chart source gives a continuous global
test by extension by zero. Only the density on the chart source matters.
The full power is measured against real coordinate volume, before any
division by the mass of the manifold or by the factorial.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set

section Chart
variable {V M : Type*} [TopologicalSpace V] [TopologicalSpace M] [T2Space M]
  (e : OpenPartialHomeomorph V M) {g : V → ℝ}
  (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ e.source)

/-- Transfer a local test to the chart target and extend it by zero. -/
def chartTest : C(M, ℝ) where
  toFun := e.target.indicator (g ∘ e.symm)
  continuous_toFun := by
    have sub : tsupport (e.target.indicator (g ∘ e.symm)) ⊆ e.target :=
      (Cutoff.in_coordinates e.symm hc hs).2
    apply continuous_of_tsupport
    intro x hx
    exact (hg.continuousAt.comp (e.symm.continuousAt (sub hx))).congr_of_eventuallyEq
      (eqOn_indicator.eventuallyEq_of_mem (e.open_target.mem_nhds (sub hx)))

theorem chartTest_apply {y : V} (hy : y ∈ e.source) :
    chartTest e hg hc hs (e y) = g y := by
  change e.target.indicator (g ∘ e.symm) (e y) = g y
  rw [indicator_of_mem (e.map_source hy), Function.comp_apply, e.left_inv hy]

theorem chartTest_outside {x : M} (hx : x ∉ e.target) :
    chartTest e hg hc hs x = 0 :=
  indicator_of_notMem hx _

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace M] [BorelSpace M]

/-- A chart identity of measures determines the integral of every interior
test. Neither the global measure nor the chart volume need be finite. -/
theorem integral_chartTest {μ : Measure M} {ν : Measure V} {ρ : V → ℝ}
    (chart : μ.restrict e.target = chartMeasure ν e ρ)
    (cont : ContinuousOn ρ e.source) (pos : ∀ y ∈ e.source, 0 ≤ ρ y) :
    (∫ x, chartTest e hg hc hs x ∂μ) = ∫ y, g y * ρ y ∂ν := by
  have hm := e.continuousOn.aemeasurable (μ := ν) e.open_source.measurableSet
  have hd := cont.aemeasurable (μ := ν) e.open_source.measurableSet
  have off (y : V) (hy : y ∉ e.source) : g y * ρ y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs _) hy), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => chartTest_outside e hg hc hs (x := x) hx), chart,
    chartMeasure, integral_map (hm.mono_ac (withDensity_absolutelyContinuous _ _))
      (chartTest e hg hc hs).continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  refine setIntegral_congr_fun e.open_source.measurableSet fun y hy => ?_
  rw [chartTest_apply e hg hc hs hy, smul_eq_mul, ENNReal.toReal_ofReal (pos y hy), mul_comm]

end Chart

namespace ComplexCover.Potential
open scoped ComplexOrder
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}

local notation "n" => Fintype.card ι

/-- Compute the full power on an arbitrary chart, including charts which
are not selected by the disjoint partition used to define the measure. -/
theorem wedgeMeasure_test (v : a.Potential) (i : κ) {g : (ι → ℂ) → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ (a.e i).source) :
    (∫ x, chartTest (a.e i) hg hc hs x ∂a.wedgeMeasure v.metric univ) =
      ((Nat.factorial n : ℝ) * 2 ^ n) * ∫ y, g y * (v.metric i y).det.re ∂MeasureTheory.volume := by
  have chart := v.wedgeMeasure_chart v.metric MeasurableSet.univ
    (fun j y hy _ => (v.positive j y hy).posSemidef) (fun _ _ _ hi hj => v.congruence hi hj) i
  rw [Measure.restrict_univ] at chart
  let ρ (y : ι → ℂ) := topWedgeDensity (v.metric i y)
  have eq (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
      ρ y = ((Nat.factorial n : ℝ) * 2 ^ n) * v.density i y := by
    dsimp only [ρ, density]
    rw [topWedgeDensity_eq (A := v.metric i y) (v.positive i y hy).posSemidef]
  have cont : ContinuousOn ρ (a.e i).source :=
    (continuousOn_const.mul (v.continuous_density i)).congr fun y hy => eq y hy
  have pos (y : ι → ℂ) (hy : y ∈ (a.e i).source) : 0 ≤ ρ y := by
    rw [eq y hy]
    exact mul_nonneg (by positivity) (v.density_pos i y hy).le
  rw [integral_chartTest _ hg hc hs chart cont pos, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ (a.e i).source
  · exact (congrArg (g y * ·) (eq y hy)).trans (mul_left_comm _ _ _)
  · simp only [image_eq_zero_of_notMem_tsupport (mt (@hs _) hy), zero_mul, mul_zero]

end ComplexCover.Potential
end Kahler
