module

public import Kahler.CenteredL2
public import Kahler.TestLpDensity
import Mathlib.Topology.DenseEmbedding

/-! # Fourth-order tests for the mean-zero Hilbert space

Centering preserves the regularity of the test functions. Their images
are dense in the entire mean-zero subspace for any Borel probability
measure on a compact metric cover.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

theorem norm_sq_centeredL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {F : ↥(centeredL2 μ)} {h : X → ℝ} (eq : F.val =ᵐ[μ] h) :
    ‖F‖ ^ 2 = ∫ x, h x ^ 2 ∂μ := by
  change ‖F.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  rw [Real.inner_apply, hx, sq]

namespace ComplexCover

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (a : ComplexCover ι κ X) (μ : Measure X)
  [IsProbabilityMeasure μ]

def centeredTestL2 : a.Test4 →ₗ[ℝ] ↥(centeredL2 μ) :=
  (centerL2 μ).toLinearMap.comp (a.test4ToLp μ 2)

theorem centeredTestL2_ae (f : a.Test4) :
    (a.centeredTestL2 μ f).val =ᵐ[μ] fun x => f.val x - ∫ y, f.val y ∂μ := by
  have test := a.coeFn_test4ToLp μ 2 f
  filter_upwards [centerL2_ae μ (a.test4ToLp μ 2 f),test] with x hx he
  rw [he,integral_congr_ae test] at hx
  exact hx

theorem denseRange_centeredTestL2 : DenseRange (a.centeredTestL2 μ) :=
  (centerL2_surjective μ).denseRange.comp (a.denseRange_test4ToLp μ (p := 2) (by simp))
    (centerL2 μ).continuous

theorem centeredTestL2_rep (f : a.Test4) :
    ∃ h : a.Test4, (∫ x, h.val x ∂μ) = 0 ∧ (a.centeredTestL2 μ f).val =ᵐ[μ] h.val := by
  let c := ∫ x, f.val x ∂μ
  let h : a.Test4 := ⟨fun x => f.val x - c, fun i => (f.property i).sub contDiffOn_const⟩
  have rep : (a.centeredTestL2 μ f).val =ᵐ[μ] h.val := a.centeredTestL2_ae μ f
  exact ⟨h,(integral_congr_ae rep.symm).trans
    ((mem_centeredL2 μ).mp (a.centeredTestL2 μ f).property),rep⟩

end ComplexCover
end Kahler
