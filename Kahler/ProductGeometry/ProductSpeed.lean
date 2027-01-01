module

public import Kahler.ProductGeometry.ProductVelocity
public import Kahler.ProductGeometry.ProductTangent

/-! # The speed and length of a curve in the scaled product -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Manifold Set MeasureTheory
open scoped Bundle Manifold ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

variable {γ : ℝ → M} {σ : ℝ → ℝ}

theorem product_eNorm_velocity (hl : 0 < l) {u : ℝ} (ht : u ∈ Icc (0:ℝ) 1) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    ContMDiffOn 𝓘(ℝ) J 1 γ (Icc 0 1) → ContDiffOn ℝ 1 σ (Icc 0 1) →
    ‖mfderivWithin 𝓘(ℝ) P (fun r => (γ r,σ r)) (Icc 0 1) u 1‖ₑ =
      ENNReal.ofReal (Real.sqrt ((l * k.curveSpeed γ (Icc 0 1) u)^2 +
        (derivWithin σ (Icc 0 1) u)^2)) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  intro reg ds
  rw [← ofReal_norm, k.productTangent_norm hl,
    a.product_velocity (uniqueDiffOn_Icc zero_lt_one _ ht) (reg u ht) (ds u ht)]
  rfl

theorem productELength (hl : 0 < l) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    ContMDiffOn 𝓘(ℝ) J 1 γ (Icc 0 1) → ContDiffOn ℝ 1 σ (Icc 0 1) →
    pathELength P (fun t => (γ t,σ t)) 0 1 = ENNReal.ofReal
      (∫ t in Icc (0:ℝ) 1, Real.sqrt ((l * k.curveSpeed γ (Icc 0 1) t)^2 +
        (derivWithin σ (Icc 0 1) t)^2)) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  intro reg ds
  have base := k.continuousOn_curveSpeed (uniqueDiffOn_Icc zero_lt_one) reg
  have vert := ds.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have cont : ContinuousOn (fun t => Real.sqrt ((l * k.curveSpeed γ (Icc 0 1) t)^2 +
      (derivWithin σ (Icc 0 1) t)^2)) (Icc 0 1) :=
    (((continuousOn_const (c := l) |>.mul base).pow 2).add (vert.pow 2)).sqrt
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,
    ofReal_integral_eq_lintegral_ofReal (cont.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun _ => Real.sqrt_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Icc fun _ ht => k.product_eNorm_velocity hl ht reg ds

end Kahler.ComplexCover.Potential
