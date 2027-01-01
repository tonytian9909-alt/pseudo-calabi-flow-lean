module

public import LCMA.RescaledBalls
public import LCMA.MetricBalls
import Kahler.ConnectedChartBall

/-! # Connectedness of the rescaled implicit metric balls

The implicit equation identifies the distance. Connectedness then
uses chart chains alone, with no density or Ricci bound.
-/
@[expose] public section
namespace LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {p : H → b.SameClass}
  {h : H} {r I : ℝ} {k : a.Potential}

theorem rescaled_connected_of_linked [CompactSpace X] (link : Chain.Linked k.step) (hr : 0 < r)
    (step : k.Represents (p h).val (fun z => -r * b.ratio k z)) (x : X) (hI : 0 < I) :
    IsConnected {y | rescaled p h r x y < I} := by
  rw [rescaled_eq (p := p) (h := h) hr step]
  exact k.isConnected_chartBall_div link x (Real.sqrt_pos.mpr hr) hI

theorem rescaled_connected [CompactSpace X] [PreconnectedSpace X] (hr : 0 < r)
    (step : k.Represents (p h).val (fun z => -r * b.ratio k z)) (x : X) (hI : 0 < I) :
    IsConnected {y | rescaled p h r x y < I} :=
  rescaled_connected_of_linked k.linked hr step x hI

/-- The same conclusion holds for any auxiliary distance with a
realization, even without a preconnectedness instance. -/
theorem AuxiliaryBalls.connected [Fintype κ] [MeasurableSpace X] [BorelSpace X]
    {d : Family H X} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    {F : ℝ} {δ : H → ℝ → X → X → ℝ} (balls : AuxiliaryBalls d p ν F δ) (hr : 0 < r)
    (step : k.Represents (p h).val (fun z => -r * b.ratio k z)) (x : X) (hI : 0 < I) :
    IsConnected {y | δ h r x y < I} := by
  obtain ⟨link,eq⟩ := balls.realized h r hr k step
  rw [eq]
  exact k.isConnected_chartBall_div link x (Real.sqrt_pos.mpr hr) hI

end LCMA
