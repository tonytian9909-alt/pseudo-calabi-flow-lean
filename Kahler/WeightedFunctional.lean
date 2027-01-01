module

public import Kahler.WeightedAverage
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # Weighted averages as continuous linear functionals

The density is a continuous function on the compact base. Its logarithm
may vary in the uniform norm. A continuous family of evaluators provides
the map to that same function space from a stronger normed space.
-/
@[expose] public section
noncomputable section
namespace Kahler.WeightedAverage
open MeasureTheory Superposition
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

section Evaluation
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Evaluate the same vector at every point. -/
def evaluate (ev : X → F →L[ℝ] G) (he : Continuous ev) : F →L[ℝ] C(X,G) :=
  (applyFamily (⟨ev, he⟩ : C(X, F →L[ℝ] G))).comp (ContinuousLinearMap.const ℝ X)

@[simp] theorem evaluate_apply (ev : X → F →L[ℝ] G) (he : Continuous ev) (y : F) (x : X) :
    evaluate ev he y x = ev x y := rfl

end Evaluation

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Integration against exp(f)μ. No normalization or positivity of the
total mass is required for this bounded linear map. -/
def functional (f : C(X,ℝ)) : C(X,ℝ) →L[ℝ] ℝ :=
  (integral μ).comp (ContinuousLinearMap.mul ℝ C(X,ℝ) (subst Real.exp f))

theorem functional_apply (f g : C(X,ℝ)) :
    functional μ f g = ∫ x, Real.exp (f x) * g x ∂μ := by
  simp only [functional, ContinuousLinearMap.comp_apply, integral_apply,
    ContinuousLinearMap.mul_apply', mul_apply, exp_apply]

theorem functional_one (f : C(X,ℝ)) : functional μ f 1 = mass μ f := by
  simp [functional_apply, mass]

theorem functional_smooth : ContDiff ℝ ∞ (functional μ) := by
  let T : C(X,ℝ) →L[ℝ] C(X,ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ C(X,ℝ) C(X,ℝ) ℝ (integral μ)).comp
      (ContinuousLinearMap.mul ℝ C(X,ℝ))
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(X,ℝ)) (F := C(X,ℝ) →L[ℝ] ℝ) T).comp
    (exp_smooth (X := X))

end Kahler.WeightedAverage
