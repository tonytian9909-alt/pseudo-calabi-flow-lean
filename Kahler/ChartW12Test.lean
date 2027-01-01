module

public import Kahler.WeakDifferential

/-! # Classical first derivatives as local Sobolev data

The weak differential on a relatively compact chart domain is the
classical differential of the same representative. No extension of
the scalar function across the chart boundary is required.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure] {U V : Set E}

/-- A C¹ function on V belongs to W¹,² on every open U compactly contained in V. -/
theorem inW12On_of_contDiffOn (op : IsOpen U) (hd : IsCompact (closure U))
    (sub : closure U ⊆ V) (hv : IsOpen V) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f V) :
    InW12On ν U f :=
  ⟨memLp_of_continuousOn_closure ν hd (hf.continuousOn.mono sub), fderiv ℝ f,
    memLp_of_continuousOn_closure ν hd
      ((hf.continuousOn_fderiv_of_isOpen hv le_rfl).mono sub),
    hasWeakDirectionalOn_of_c1 ν op (hf.mono (subset_closure.trans sub))⟩

namespace ComplexCover

theorem chartW12_of_contDiffOn {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]
    {a : ComplexCover ι κ X} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {f : X → ℝ} (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) :
    a.ChartW12 ν f :=
  fun i _ op hd sub => inW12On_of_contDiffOn ν op hd sub (a.e i).open_source (hf i)

end ComplexCover
end Kahler
