module

public import Kahler.SmoothObstacle
import Kahler.CoverApproximation
import Kahler.WeakVolumeBound
import Kahler.WeightedAverage

/-! # Detecting the order of finite measures by smooth scalar tests -/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Smooth nonnegative tests detect the order of finite measures.
Approximate the square root so that the tests retain their sign. -/
theorem measure_le_of_integral_smooth (a : ComplexCover ι κ X)
    {m m' : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (test : ∀ ξ : X → ℝ, a.SmoothScalar ξ → (∀ x, 0 ≤ ξ x) →
      (∫ x, ξ x ∂m) ≤ ∫ x, ξ x ∂m') : m ≤ m' := by
  have dense : DenseRange (fun v : {f : C(X,ℝ) // a.SmoothScalar f} => v.val) := by
    refine Metric.denseRange_iff.mpr fun f ε he => ?_
    obtain ⟨g,hg,near⟩ := a.approximate_smooth_scalar f.continuous (half_pos he)
    have cont : Continuous g := a.continuous_val ⟨g, fun i => (hg i).of_le (by simp)⟩
    refine ⟨⟨⟨g,cont⟩,hg⟩,lt_of_le_of_lt ?_ (half_lt_self he)⟩
    rw [dist_comm]
    exact (ContinuousMap.dist_le (half_pos he).le).mpr fun x => by
      rw [Real.dist_eq]
      exact (near x).le
  apply measure_le_of_integral_continuous
  intro f hf
  let y : C(X,ℝ) := ⟨fun x => Real.sqrt (f x), f.continuous.sqrt⟩
  have sq : f = y ^ 2 := by
    ext x
    exact (Real.sq_sqrt (hf x)).symm
  rw [sq, ← WeightedAverage.integral_apply, ← WeightedAverage.integral_apply]
  refine dense.induction_on
    (p := fun v => WeightedAverage.integral m (v^2) ≤ WeightedAverage.integral m' (v^2))
    y (isClosed_le ((WeightedAverage.integral m).continuous.comp (continuous_id.pow 2))
      ((WeightedAverage.integral m').continuous.comp (continuous_id.pow 2))) ?_
  rintro ⟨v,hv⟩
  rw [WeightedAverage.integral_apply, WeightedAverage.integral_apply]
  exact test (fun x => v x ^ 2) (fun i => (hv i).pow 2) (fun x => sq_nonneg _)

end Kahler
