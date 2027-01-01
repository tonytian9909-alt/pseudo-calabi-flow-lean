module

public import Kahler.ProductGeometry.ProductSpeed
public import Kahler.CurveLength
import Kahler.ProductGeometry.ProductLengthBound

/-! # Lower bound for length in a scaled product

Project the curve to the base and integrate the two speeds as a real
plane vector, retaining the sign of the vertical component.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Manifold Set MeasureTheory
open scoped Bundle Manifold ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

theorem product_le_pathELength (link : Chain.Linked k.step) (hl : 0 < l) (γ : ℝ → M × ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    ContMDiffOn 𝓘(ℝ) P 1 γ (Icc 0 1) →
    ENNReal.ofReal (Real.sqrt ((l * k.chartDistance (γ 0).1 (γ 1).1)^2 +
      ((γ 1).2 - (γ 0).2)^2)) ≤ pathELength P γ 0 1 := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  intro reg
  have h1 : ContMDiffOn 𝓘(ℝ) J 1 (fun t => (γ t).1) (Icc 0 1) :=
    fun t ht => (reg t ht).fst
  have h2 : ContDiffOn ℝ 1 (fun t => (γ t).2) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (fun t ht => (reg t ht).snd)
  refine le_trans ?_ (k.productELength hl h1 h2).symm.le
  apply ENNReal.ofReal_le_ofReal
  refine product_length_bound (v := fun t => l * k.curveSpeed (fun u => (γ u).1) (Icc 0 1) t)
    (continuousOn_const.mul (k.continuousOn_curveSpeed (uniqueDiffOn_Icc zero_lt_one) h1))
    (fun t _ => mul_nonneg hl.le (k.curveSpeed_nonneg _ _ t)) h2
    (mul_nonneg hl.le (Chain.distance_nonneg _ _ _)) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (k.chartDistance_le_integral_speed link zero_lt_one h1) hl.le

theorem product_le_riemannianEDist (link : Chain.Linked k.step) (hl : 0 < l) (p q : M × ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    ENNReal.ofReal (Real.sqrt ((l * k.chartDistance p.1 q.1)^2 + (q.2 - p.2)^2)) ≤
      riemannianEDist P p q := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  simp only [riemannianEDist_def,le_iInf_iff]
  intro γ d
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  have le := k.product_le_pathELength link hl γ.extend (d.comp_contMDiffOn contMDiffOn_projIcc)
  rwa [γ.extend_zero, γ.extend_one] at le

end Kahler.ComplexCover.Potential
