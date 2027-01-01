module

public import Kahler.ChartForm
public import Kahler.ProductGeometry.ProductPullback

/-! # Extended chart forms on the product of a complex cover with a line

The horizontal chart is the preferred chart of the base point. On the
line both the chart and the model map are the identity.
-/

@[expose] public section
namespace Kahler.ComplexCover.Potential
open Bundle Filter
open scoped Topology Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {l : ℝ}
local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

/-- Identify the self model and its atlas on the source with their
product counterparts before taking the manifold derivative. -/
theorem product_chartForm_eq_pullback (hl : 0 < l) (p : X × ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    chartForm P p = k.productPullbackMetric hl (a.index p.1) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  funext z
  unfold chartForm
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rfl

theorem product_chartForm_eq (hl : 0 < l) (p : X × ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    chartForm P p =ᶠ[𝓝 (a.point p.1,p.2)] k.productPullbackMetric hl (a.index p.1) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  exact Filter.EventuallyEq.of_eq (k.product_chartForm_eq_pullback hl p)

theorem product_chart_test (_k : a.Potential) (p : X × ℝ) (V : X × ℝ → ℝ) :
    letI := a.realAtlas
    V ∘ (extChartAt P p).symm = fun z => V (a.e (a.index p.1) z.1,z.2) := rfl

theorem product_chart_point (_k : a.Potential) (p : X × ℝ) :
    letI := a.realAtlas
    extChartAt P p p = (a.point p.1,p.2) := rfl

end Kahler.ComplexCover.Potential
