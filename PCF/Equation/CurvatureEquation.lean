module

public import PCF.Equation.PointwiseFlow
public import Kahler.CurvaturePoisson

/-! # The curvature equation of Tian–Zheng (6.4)

The equation at one time imposes no normalization. The zero-mean
condition in the slice equivalence below will follow from the energy
along the whole path.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}
  {b u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {U : ℝ → X → ℝ} {t : ℝ} {I : Set ℝ} {v : X → ℝ}

/-- A represented positive slice, the classical Poisson equation for its
velocity, and the actual pointwise time derivative on the time domain. -/
structure CurvatureAt (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (U : ℝ → X → ℝ) (t : ℝ) (I : Set ℝ) (u : a.Potential) (v : X → ℝ) : Prop where
  represented : b.Represents u (U t)
  regular : a.Twice v
  poisson : ∀ x, u.laplacian v x = b.meanScalar ν - u.scalarCurvature x
  velocity : ∀ x, HasDerivWithinAt (fun s => U s x) (v x) I t

theorem CurvatureAt.scalar (h : CurvatureAt b ν U t I u v)
    (zero : (∫ x, v x ∂u.probability ν) = 0) : ScalarFlowAt b ν U t I := by
  refine ⟨u,h.represented,b.ratio u - v,fun i => ((b.smooth_ratio u) i).sub (h.regular i),
    b.trace_of_curvature u h.regular h.poisson,?_,fun x => ?_⟩
  · simp only [Pi.sub_apply, sub_right_comm (b.ratio u _) (v _), sub_self, zero_sub,
      integral_neg, zero, neg_zero]
  · rw [Pi.sub_apply, sub_sub_cancel]
    exact h.velocity x

theorem ScalarFlowAt.iff_curvature :
    ScalarFlowAt b ν U t I ↔ ∃ u v, CurvatureAt b ν U t I u v ∧
      (∫ x, v x ∂u.probability ν) = 0 := by
  constructor
  · rintro ⟨u,rep,Q,reg,eq,mean,vel⟩
    refine ⟨u,b.ratio u - Q,⟨rep,fun i => ((b.smooth_ratio u) i).sub (reg i),
      b.curvature_of_trace u reg eq,vel⟩,?_⟩
    simp only [Pi.sub_apply, ← neg_sub (Q _) (b.ratio u _), integral_neg, mean, neg_zero]
  · rintro ⟨_,_,h,zero⟩
    exact h.scalar zero

end PCF.Flow
