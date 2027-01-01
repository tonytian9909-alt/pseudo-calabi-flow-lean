module

public import Kahler.Energy.LocalCscKMinimum
public import Kahler.Energy.LocalCscKUniqueness
public import Kahler.PathDistance.LocalUnitD1
public import PCF.Flow.BackgroundProblem
import PCF.Equation.Charts.ChartClass
import Mathlib.Tactic.NormNum

/-! # Static convergence references on the given form

Both cscK comparisons use the original background. Only the Darvas
inequality takes the unit-volume homothety. The descent of cohomologous
endpoints uses the same heat and Schauder inputs as the initial metric.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The three literature statements are independent of the primitive
atlas, the initial perturbation and the evolution. -/
structure FormLimitReferences [TopologicalSpace X] [MeasurableSpace X]
    {a : ComplexCover ι κ X} (G : a.Form) : Prop where
  distance : G.unitWedge.DarvasPathBound
  minimum : G.BermanMinimum
  rigidity : G.BermanUniqueness

variable [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {G : a.Form}

/-- Each comparison is transported before a flow or a limit is chosen. -/
theorem FormLimitReferences.toLocal (extra : FormLimitReferences G) (h : G.LocallyKahler)
    {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] (solve : h.potential.ClassicalPoisson ν) :
    LimitReferences h.potential :=
  ⟨h.darvasPathBound extra.distance,h.bermanMinimum extra.minimum,
    h.bermanUniqueness solve extra.rigidity⟩

theorem GlobalReferences.poisson {b : a.Potential} {hb : b.Smooth}
    (ref : GlobalReferences b hb) (hn : 0 < n) (hd : b.BackgroundDistance)
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] : b.ClassicalPoisson ν := by
  have pos : (0:ℝ) < 1/4 := by norm_num
  have lt : (1:ℝ)/4 < 1 := by norm_num
  exact NormalizedChart.poisson_of_heat b ν hd hb hn pos lt (ref.heat hn hd)
    (ref.lunardi.complex hn pos lt)

end PCF.Flow
