module

public import Kahler.RicciBalls
public import Kahler.ProductGeometry.ProductIntrinsicRicci

/-! # Scaling a chart Ricci bound on a product with a line

The chart tensor on the product is the horizontal real form associated
to the complex Ricci matrix, extended by zero on the line. The product
connection identity transfers its bound to all tangent vectors.
-/
@[expose] public section
namespace Kahler
open MatrixCalculus
open scoped ComplexOrder

/-- Extending a lower bound to the scaled product needs nonnegativity
of the target constant on the extra Euclidean direction. -/
theorem productMetricForm_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B R : E →L[ℝ] E →L[ℝ] ℝ} {K A l : ℝ} (hb : ∀ w, 0 ≤ B w w)
    (lower : ∀ w, -K * B w w ≤ R w w) (ha : 0 ≤ A) (h : K ≤ A * l^2) (v : E × ℝ) :
    -A * productMetricForm l B v v ≤ R v.1 v.1 := by
  refine le_trans ?_ (lower v.1)
  rw [productMetricForm_apply, neg_mul, neg_mul, neg_le_neg_iff, mul_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (hb v.1)).trans
    (le_add_of_nonneg_right (mul_nonneg ha (mul_self_nonneg _)))

namespace ComplexCover.Potential
open Bundle
open scoped Manifold ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {l K A : ℝ}

/-- A lower bound for the horizontal chart tensor, using the full
product metric pulled back by the differential of the chart. -/
def ProductChartRicciLower (hl : 0 < l) (A : ℝ) : Prop :=
  ∀ i (p : (ι → ℂ) × ℝ), p.1 ∈ (a.e i).source → ∀ v : (ι → ℂ) × ℝ,
    -A * k.productPullbackMetric hl i p v v ≤ realMetricForm (k.chartRicci i p.1) v.1 v.1

theorem productChartRicciLower (hl : 0 < l) (lower : k.RicciLower K)
    (ha : 0 ≤ A) (h : K ≤ A * l^2) : k.ProductChartRicciLower hl A := by
  intro i p hi v
  rw [k.productPullbackMetric_eq hl hi, k.pullbackMetric_eq hi]
  exact productMetricForm_lower (realMetricForm_nonneg (k.positive _ _ hi).posSemidef)
    (lower.real hi) ha h v

local notation "E" => (ι → ℂ)
local notation "P" => (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ))

def ProductRealRicciLower (hl : 0 < l) (A : ℝ) : Prop :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  letI := k.productTangentMetric hl
  letI : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun q : X × ℝ => TangentSpace P q) :=
    k.metricRegular_two.product hl
  ManifoldRicciLower (M := X × ℝ) P A

theorem ProductChartRicciLower.intrinsic {k : a.Potential} {hl : 0 < l}
    (lower : k.ProductChartRicciLower hl A) : k.ProductRealRicciLower hl A := by
  let := a.realAtlas
  let := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  let := k.productTangentMetric hl
  let _ : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun q : X × ℝ => TangentSpace P q) :=
    k.metricRegular_two.product hl
  refine manifoldRicciLower_of_chart (M := X × ℝ) P (K := A) ?_
  intro p v
  rw [k.product_chartForm_eq_pullback hl p, k.product_chart_point]
  change -A * k.productPullbackMetric hl (a.index p.1) (a.point p.1,p.2) v v ≤
    k.productRealRicci hl p v v
  rw [k.productRealRicci_eq, k.realRicci_chart]
  exact lower _ (a.point p.1,p.2) (a.point_mem p.1) v

end ComplexCover.Potential
end Kahler
