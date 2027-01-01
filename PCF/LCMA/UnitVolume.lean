module

public import PCF.LCMA.HeatAverage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod

/-! # Measurable volumes of heat balls with varying centers -/
@[expose] public section
namespace PCF.LCMA
open MeasureTheory

/-- At each fixed scale the open ball relation is open in both variables.
The triangle inequality gives a continuous upper bound touching the
distance at the given pair, using only continuity in the second variable. -/
theorem HeatDistance.isOpen_ball {X : Type*} [TopologicalSpace X]
    {δ : ℝ → X → X → ℝ} {T r : ℝ} (h : HeatDistance δ T)
    (hr : 0 < r) (hi : r ≤ T) (hc : ∀ z, Continuous (δ r z)) (R : ℝ) :
    IsOpen {p : X × X | δ r p.1 p.2 < R} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro ⟨z, x⟩ hx
  refine ⟨{p : X × X | δ r z p.1 + δ r z p.2 < R}, ?_,
    isOpen_lt (((hc z).comp continuous_fst).add ((hc z).comp continuous_snd)) continuous_const, ?_⟩
  · intro p hp
    have tri := h.triangle r hr hi p.1 z p.2
    rw [h.symm r hr hi p.1 z] at tri
    exact tri.trans_lt hp
  · change δ r z z + δ r z x < R
    rw [h.diag r hr hi z, zero_add]
    exact hx

/-- The unit-ball volume is a measurable function of the center. -/
theorem HeatDistance.measurable {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {δ : ℝ → X → X → ℝ} {r : ℝ} (h : HeatDistance δ 1)
    (hr : 0 < r) (hi : r ≤ 1) (hc : ∀ z, Continuous (δ r z)) :
    Measurable (fun z => μ.real {x | δ r z x < 1}) :=
  (measurable_measure_prodMk_left (ν := μ)
    (h.isOpen_ball hr hi hc 1).measurableSet).ennreal_toReal

end PCF.LCMA
