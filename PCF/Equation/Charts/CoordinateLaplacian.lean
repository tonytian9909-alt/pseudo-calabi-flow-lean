module

public import PCF.Equation.Charts.CoverHessianContinuity
import Kahler.CoverSegment

/-! # The differential of the metric in potential coordinates

The Hessian at a fixed chart point is a bounded real-linear function of
the potential. The metric is affine even outside the positive cone.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler ComplexHessian
open PotentialChart (complexify)
open scoped Matrix.Norms.Operator

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι) (s : Site a)

/-- The complex Hessian of a potential direction at one chart point. -/
def metricDirection : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun u := gram ComplexCoordinates.X ComplexCoordinates.Y
    (complexify ((fun x => c.ev x (ι u)) ∘ a.e s.1)) s.2.val
  map_add' u v := by
    simpa only [map_add, Function.comp_def, one_mul, one_smul] using!
      gram_real_linear ComplexCoordinates.X ComplexCoordinates.Y 1 1 (c.twice_at s u) (c.twice_at s v)
  map_smul' r u := by
    simpa only [map_smul, Function.comp_def, smul_eq_mul, zero_mul, zero_smul, add_zero,
      RingHom.id_apply] using! gram_real_linear ComplexCoordinates.X ComplexCoordinates.Y
        r 0 (c.twice_at s u) (c.twice_at s u)
  cont := ((c.continuous_metric s).sub
    (continuous_const (y := c.family.b.metric s.1 s.2.val))).congr fun u =>
      sub_eq_iff_eq_add'.mpr (c.metric_split s u)

theorem metricDirection_apply (v : E) :
    c.metricDirection s v = gram ComplexCoordinates.X ComplexCoordinates.Y
      (complexify ((fun x => c.ev x (ι v)) ∘ a.e s.1)) s.2.val := rfl

theorem metric_affine (u : E) :
    c.metric s u = c.family.b.metric s.1 s.2.val + c.metricDirection s u :=
  c.metric_split s u

theorem hasFDerivAt_metric (u : E) :
    HasFDerivAt (c.metric s) (c.metricDirection s) u := by
  rw [funext (c.metric_affine s)]
  exact (c.metricDirection s).hasFDerivAt.const_add _

end PCF.Flow.CoverChart
