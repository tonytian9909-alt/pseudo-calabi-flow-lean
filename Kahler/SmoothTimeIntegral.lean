module

public import Kahler.JointBoundary
public import Kahler.CompactIntegral
import Kahler.ClosedAubinVariation
import Kahler.SpatialOfJoint
import Kahler.WeightedAverage
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smooth time integrals on a compact complex manifold

At every order the chartwise time derivative lifts to a derivative in the
uniform norm. This works on convex time domains including their endpoints.
Integration against a fixed finite measure is a continuous linear functional.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set TimeIntegral
open scoped ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] [CompactSpace M]
  (a : ComplexCover ι κ M) {f : ℝ → M → ℝ}

/-- Jointly smooth potentials give a smooth curve in the space of
continuous functions, with the uniform norm. The choice of representatives
outside the time domain has no effect. -/
theorem smooth_continuousMap_of_joint {D : Set ℝ} (cv : Convex ℝ D) (uq : UniqueDiffOn ℝ D)
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => f z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) {p : ℝ → C(M,ℝ)}
    (eq : ∀ t ∈ D, ∀ x, p t x = f t x) : ContDiffOn ℝ ∞ p D := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing f p with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    have hc := a.time_continuousOn (φ := f) (fun i => (reg i).continuousOn)
    exact ContinuousMap.continuousOn_of_continuousOn_uncurry p (hc.congr fun z hz => eq _ hz.1 _)
  | succ n ih =>
    let g (t : ℝ) (x : M) := derivWithin (fun r => f r x) D t
    obtain ⟨cg,dg⟩ := a.time_regular_within (φ := f) uq (fun i => (reg i).of_le (by simp))
    have d (t) (ht : t ∈ D) := derivWithin_continuousMap (p := p) (g := g) cv ht cg
      (fun r hr x => (dg r hr x).congr_of_mem (fun u hu => eq u hu x) hr)
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin uq]
    refine ⟨fun t ht => (d t ht).differentiableWithinAt,by simp,?_⟩
    refine ih (f := g) (joint_time_derivative_on (a := a) (U := f) uq reg) ?_
    intro t ht x
    rw [(d t ht).derivWithin (uq t ht)]
    rfl

variable [MeasurableSpace M] [BorelSpace M]

/-- Smooth dependence of an integral on time up to both endpoints. No
regularity of the fixed finite measure is needed. -/
theorem smooth_integral_Icc (μ : Measure M) [IsFiniteMeasure μ] {s T : ℝ} (lt : s < T)
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => f z.1 (a.e i z.2))
      (Icc s T ×ˢ (a.e i).source)) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, f t x ∂μ) (Icc s T) := by
  let p (t : ℝ) := ContinuousMap.mkD (f t) 0
  have hc := a.time_continuousOn (φ := f) (fun i => (reg i).continuousOn)
  have eq (t) (ht : t ∈ Icc s T) (x) : p t x = f t x :=
    ContinuousMap.mkD_apply_of_continuous (slice hc ht)
  have hp := a.smooth_continuousMap_of_joint (convex_Icc _ _) (uniqueDiffOn_Icc lt) reg eq
  refine ((WeightedAverage.integral μ).contDiff.comp_contDiffOn hp).congr fun t ht => ?_
  rw [Function.comp_apply, WeightedAverage.integral_apply]
  exact integral_congr_ae (ae_of_all _ fun x => (eq t ht x).symm)

end Kahler.ComplexCover
