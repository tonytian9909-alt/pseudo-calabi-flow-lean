module

public import Kahler.SmoothPotential
public import Kahler.CoverResolvent
public import Kahler.TopWedgeScale
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Kahler.CoverPartition
import Kahler.LinearizedGreen

/-! # Bounded distributional Laplacians on a fixed Kähler background

The definition uses the exterior power and transposes the complex
Laplacian onto smooth tests. In particular no derivative of an unknown
density is taken. A constant change in the volume unit cancels.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X} (b : a.Potential) {f g : X → ℝ}

/-- A density for the transposed Laplacian in the given volume units. -/
structure WeakLaplacian (μ : Measure X) (f g : X → ℝ) : Prop where
  source : Integrable f μ
  density : Integrable g μ
  test : ∀ ξ : X → ℝ, a.SmoothScalar ξ →
    (∫ x, f x * b.laplacian ξ x ∂μ) = ∫ x, ξ x * g x ∂μ

/-- Continuous data and an essentially bounded density on the original
background. The equation uses the full top power, before normalization. -/
def BoundedWeakLaplacian (f : X → ℝ) : Prop :=
  let μ := a.wedgeMeasure b.metric univ
  Continuous f ∧ ∃ g, MemLp g ∞ μ ∧ b.WeakLaplacian μ f g

variable {b}

theorem WeakLaplacian.smul {μ : Measure X} (h : b.WeakLaplacian μ f g) (c : ℝ≥0∞)
    (fin : c ≠ ∞) : b.WeakLaplacian (c • μ) f g := by
  refine ⟨h.source.smul_measure fin, h.density.smul_measure fin, fun ξ hξ => ?_⟩
  rw [integral_smul_measure, integral_smul_measure, h.test ξ hξ]

variable [Fintype κ] [BorelSpace X] [CompactSpace X] [Nonempty X] (b)

/-- The volume conversion is common to both terms of the transposed equation. -/
theorem weakLaplacian_of_twice (hf : a.Twice f) :
    b.WeakLaplacian (a.wedgeMeasure b.metric univ) f (b.laplacian f) := by
  obtain ⟨c,_,fin,scale⟩ := a.exists_wedgeScale MeasureTheory.volume
  rw [scale.metric]
  refine WeakLaplacian.smul ?_ c fin
  let := b.volume_finite MeasureTheory.volume
  refine ⟨(a.continuous_test hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (b.continuous_laplacian hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun ξ hξ => ?_⟩
  exact b.integral_laplacian_symm (fun i => (hξ i).of_le (by simp)) hf a.cutoffs _

theorem boundedWeakLaplacian_of_bound (hf : a.Twice f)
    (bound : ∃ C : ℝ, ∀ x, |b.laplacian f x| ≤ C) :
    b.BoundedWeakLaplacian f := by
  obtain ⟨C,cap⟩ := bound
  refine ⟨a.continuous_test hf,b.laplacian f,?_,b.weakLaplacian_of_twice hf⟩
  apply memLp_top_of_bound (b.continuous_laplacian hf).aestronglyMeasurable C
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using cap x

end Kahler.ComplexCover.Potential
