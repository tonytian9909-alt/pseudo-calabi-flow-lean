module

public import Kahler.Heat.HeatTrace
public import Kahler.ProductGeometry.ProductVolume
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Strong L² initial data and the normalized mean square trace

The heat semigroup acts in the L² space of the original Riemannian
volume. The comparison argument uses an integral against its probability
normalization. Changing units divides the squared norm by the total volume.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Set
open scoped Topology

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Exact normalization for the difference of two continuous representatives. -/
theorem meanSquare_eq_l2 (u f : C(X, ℝ)) :
    (∫ x, (u x - f x)^2 ∂ProbabilityTheory.cond μ univ) =
      ‖ContinuousMap.toLp 2 μ ℝ u - ContinuousMap.toLp 2 μ ℝ f‖ ^ 2 / μ.real univ := by
  rw [ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def, div_eq_inv_mul, ← map_sub,
    ← real_inner_self_eq_norm_sq, MeasureTheory.ContinuousMap.inner_toLp]
  simp only [sub_apply, starRingEnd_apply, star_trivial, sq]

/-- The limit is independent of any choice of the representative at time zero. -/
theorem tendsto_meanSquare_of_l2 {T : Type*} {l : Filter T}
    {u : T → C(X, ℝ)} {f : C(X, ℝ)}
    (h : Tendsto (fun t => ContinuousMap.toLp 2 μ ℝ (u t)) l (𝓝 (ContinuousMap.toLp 2 μ ℝ f))) :
    Tendsto (fun t => ∫ x, (u t x - f x)^2 ∂ProbabilityTheory.cond μ univ) l (𝓝 0) := by
  simp_rw [meanSquare_eq_l2]
  simpa using ((h.sub_const (ContinuousMap.toLp 2 μ ℝ f)).norm.pow 2).div_const (μ.real univ)

end

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X}

/-- Strong convergence from positive times in the unnormalized real L² space. -/
def L2Trace (k : a.Potential) (u : ℝ → C(X, ℝ)) (f : C(X, ℝ)) : Prop :=
  letI := k.riemannianVolume_finite
  Tendsto (fun t => ContinuousMap.toLp 2 k.riemannianVolume ℝ (u t)) (𝓝[>] 0)
    (𝓝 (ContinuousMap.toLp 2 k.riemannianVolume ℝ f))

theorem L2Trace.meanSquare {k : a.Potential} {u : ℝ → C(X, ℝ)} {f : C(X, ℝ)}
    (h : k.L2Trace u f) : k.MeanSquareTrace u f := by
  let := k.riemannianVolume_finite
  exact tendsto_meanSquare_of_l2 k.riemannianVolume h

end ComplexCover.Potential
end Kahler
