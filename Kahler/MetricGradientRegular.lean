module

public import Kahler.MetricGradient
public import Kahler.ProductGeometry.ProductMetricForm
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Differentiability of metric gradients and product metrics -/
@[expose] public section
namespace Kahler
open Filter Topology

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {x : T}

private theorem differentiableAt_flip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : T → E →L[ℝ] F →L[ℝ] ℝ} (h : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => (A y).flip) x :=
  (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    |>.differentiableAt.comp x h

variable {B : T → E →L[ℝ] E →L[ℝ] ℝ}

/-- In a neighborhood of positive metrics the gradient is the inverse
metric applied to the covector. Both may depend on the parameter. -/
theorem differentiableAt_metricGradient [FiniteDimensional ℝ E] {L : T → E →L[ℝ] ℝ}
    (pos : ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → 0 < B y v v)
    (hb : DifferentiableAt ℝ B x) (hd : DifferentiableAt ℝ L x) :
    DifferentiableAt ℝ (fun y => metricGradient (B y) (L y)) x := by
  have inv := (metricFlip_invertible pos.self_of_nhds).contDiffAt_map_inverse (n := 1)
  have di := (inv.differentiableAt one_ne_zero).comp x (differentiableAt_flip hb)
  apply (di.clm_apply hd).congr_of_eventuallyEq
  exact pos.mono fun y hy => metricGradient_eq_inverse hy (L y)

/-- The Euclidean line factor is fixed, so no positivity or
finite-dimensionality is required to differentiate the product form. -/
theorem differentiableAt_productMetricForm (l : ℝ) (hb : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => productMetricForm l (B y)) x := by
  have π₁ := differentiableAt_const (𝕜 := ℝ) (x := x) (ContinuousLinearMap.fst ℝ E ℝ)
  have h := differentiableAt_flip ((differentiableAt_flip (hb.clm_comp π₁)).clm_comp π₁)
  exact (h.const_smul (l^2)).add
    (differentiableAt_const ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ E ℝ) (ContinuousLinearMap.snd ℝ E ℝ)))

end Kahler
