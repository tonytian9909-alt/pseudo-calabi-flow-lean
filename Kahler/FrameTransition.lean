module

public import Kahler.RealMetricTransition
public import Kahler.RealMetricFrame
public import Kahler.MetricTensor
import Mathlib.Tactic.NormNum

/-! # Transport of real frames and metric tensors on a complex cover

The differential of the inverse chart change is a left inverse of the
real differential. The transition acts on both metrics in a difference
and on every vector of the frame used to evaluate the tensor.
-/

@[expose] public section
namespace Kahler.ComplexCover
open MatrixCalculus Kahler.Covariant Module
open scoped Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)
  {i j : κ} {y : ι → ℂ}

theorem tr_fderiv_leftInverse (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    Function.LeftInverse (fderiv ℝ (a.tr j i) (a.tr i j y)) (fderiv ℝ (a.tr i j) y) := by
  have back : a.e j (a.tr i j y) ∈ (a.e i).target := by
    rw [show a.e j (a.tr i j y) = a.e i y from (a.tr_local hi hj).eq_of_nhds]
    exact (a.e i).map_source hi
  have d : DifferentiableAt ℝ (a.tr i j) y :=
    ((a.transition i j y hi hj).differentiableAt (by norm_num)).restrictScalars ℝ
  have d' : DifferentiableAt ℝ (a.tr j i) (a.tr i j y) :=
    ((a.transition j i _ (a.tr_mem hj) back).differentiableAt (by norm_num)).restrictScalars ℝ
  intro v
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ d' d, (a.tr_left hi hj).fderiv_eq,
    fderiv_id]
  rfl

theorem tr_fderiv_surjective (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    Function.Surjective (fderiv ℝ (a.tr i j) y) :=
  LinearMap.surjective_of_injective (f := (fderiv ℝ (a.tr i j) y).toLinearMap)
    (a.tr_fderiv_leftInverse hi hj).injective

namespace Potential
variable [DecidableEq ι] {a} (b c : a.Potential)

theorem frame_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    {e : Fin (finrank ℝ (ι → ℂ)) → (ι → ℂ)} (he : IsFrame (realMetricForm (b.metric i y)) e) :
    IsFrame (realMetricForm (b.metric j (a.tr i j y))) (fderiv ℝ (a.tr i j) y ∘ e) :=
  fun k l => (b.realMetric_transition hi hj (e k) (e l)).symm.trans (he k l)

theorem metricTensor_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (w : Fin 2 → (ι → ℂ)) :
    metricTensor ι (b.metric i y) w =
      metricTensor ι (b.metric j (a.tr i j y)) (fderiv ℝ (a.tr i j) y ∘ w) :=
  b.realMetric_transition hi hj (w 0) (w 1)

theorem metricTensor_sub_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (w : Fin 2 → (ι → ℂ)) :
    metricTensor ι (b.metric i y - c.metric i y) w =
      metricTensor ι (b.metric j (a.tr i j y) - c.metric j (a.tr i j y))
        (fderiv ℝ (a.tr i j) y ∘ w) := by
  rw [map_sub, map_sub, _root_.sub_apply, _root_.sub_apply,
    b.metricTensor_transition hi hj, c.metricTensor_transition hi hj]

end Potential
end Kahler.ComplexCover
