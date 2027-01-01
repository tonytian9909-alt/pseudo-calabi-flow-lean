module

public import Kahler.ProductGeometry.ProductMetricForm
public import Kahler.TangentMetric

/-! # The tangent metric of a scaled Kähler space times the real line

Use the product atlas and product model on the full cylinder. The
horizontal velocity is measured in the same chart as the base metric.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle MatrixCalculus
open scoped Manifold ComplexOrder RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {l : ℝ}
local notation "P" => (ModelWithCorners.prod 𝓘(ℝ, ι → ℂ) 𝓘(ℝ))

/-- The metric ℓ²g + ds² on the tangent bundle of the product. -/
@[instance_reducible]
def productTangentMetric (hl : 0 < l) :
    letI := a.realAtlas
    RiemannianBundle (fun p : X × ℝ => TangentSpace P p) := by
  letI := a.realAtlas
  let G (p : X × ℝ) := k.metric (a.index p.1) (a.point p.1)
  have pos (p) : (G p).PosDef := k.positive _ _ (a.point_mem p.1)
  let B (p) := productMetricForm l (realMetricForm (G p))
  have hB (p) : ∀ v, v ≠ 0 → 0 < B p v v :=
    productMetricForm_pos hl (realMetricForm_pos (pos p))
  refine ⟨⟨B,?_,hB,?_,?_⟩⟩
  · exact fun p => productMetricForm_symm l (realMetricForm_symm (pos p).isHermitian)
  · exact fun p => ((B p).continuous.clm_apply continuous_id).continuousAt
  · exact fun p => isVonNBounded_of_positive_form _ (hB p)

theorem productTangent_inner (hl : 0 < l) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    ∀ (p : X × ℝ) (v w : TangentSpace P p),
      ⟪v, w⟫ = productMetricForm l (realMetricForm (k.metric (a.index p.1) (a.point p.1)))
        (tangentSpaceCastModel P p v) (tangentSpaceCastModel P p w) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  exact fun _ _ _ => rfl

theorem productTangent_norm (hl : 0 < l) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    ∀ (p : X × ℝ) (v : TangentSpace P p),
      ‖v‖ = Real.sqrt ((l * k.speed (a.index p.1) (a.point p.1) (tangentSpaceCastModel P p v).1)^2 +
        (tangentSpaceCastModel P p v).2^2) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  intro p v
  rw [norm_eq_sqrt_real_inner, k.productTangent_inner hl, productMetricForm_apply,
    realMetricForm_apply, mul_pow, k.speed_sq (a.point_mem p.1), sq (tangentSpaceCastModel P p v).2]

end Kahler.ComplexCover.Potential
