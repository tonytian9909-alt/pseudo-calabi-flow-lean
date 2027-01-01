module

public import Kahler.GradientVelocity
public import Kahler.GradientDivergence
public import Kahler.Energy.FutakiOrthogonal
public import Kahler.PoissonGauge

/-! # Futaki transport for a fixed holomorphic gradient

For each positive metric on the affine segment, the local deformation
calculus gives the scalar variation and divergence of the original field.
The only vector field hypothesis is holomorphicity in the anchor metric.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory
open scoped ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Nonempty M] (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {k g : a.Potential} {φ : M → ℝ}

include w

theorem Represents.gradient_liePotential (h : k.Represents g φ) (hk : k.Smooth)
    (hg : g.Smooth) (z : a.Test4)
    (hol : ∀ i, DifferentiableOn ℂ (k.chartMetricGradient z.val i) (a.e i).source)
    (δ : a.Test4) (dδ : δ.val = k.gradientAction z.val φ) :
    g.LiePotential ν (k.gradientAction z.val) (z + δ) := by
  have hZ (x : M) : ContDiffAt ℂ 5 (k.halfGradient z (a.index x)) (a.point x) :=
    (halfGradient_smooth hol (a.point_mem x)).of_le (by simp)
  have vel := Represents.gradient_velocity hol h dδ
  refine h.liePotential w ν (Test4.twice z) _ ?_ ?_
  · intro x
    rw [(vel (a.index x)).scalar hg (hZ x),
      k.halfGradient_action z hg.twice_scalarCurvature (a.point_mem x), point_eq]
  · intro x
    have d := (vel (a.index x)).volume_ratio (halfGradient_velocity hol _) hg hk
      (a.point_mem x) (hZ x)
    rw [k.halfGradient_action z (k.smooth_ratio g) (a.point_mem x), point_eq] at d
    exact d

theorem Represents.gradientTransport (h : k.Represents g φ) (hk : k.Smooth)
    (hg : g.Smooth) (z : a.Test4)
    (hol : ∀ i, DifferentiableOn ℂ (k.chartMetricGradient z.val i) (a.e i).source) :
    k.GradientTransport ν z g φ := by
  have smooth := smooth_gradientAction hol (h.smoothScalar hk hg)
  let δ : a.Test4 := ⟨k.gradientAction z.val φ, fun i => (smooth i).of_le (by simp)⟩
  refine ⟨δ, rfl, fun t ht => ?_⟩
  apply (h.segment ht).gradient_liePotential w ν hk (hk.segment hg t) z hol (t • δ)
  funext x
  rw [k.gradientAction_smul]
  rfl

end Kahler.ComplexCover.Potential
