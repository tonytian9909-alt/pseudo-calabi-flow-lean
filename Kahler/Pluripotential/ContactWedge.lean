module

public import Kahler.TopWedgeScale
public import Kahler.Pluripotential.NonPluripolar
public import Kahler.TestForm
import Kahler.RelativeDensity

/-! # Top powers on the coincidence set

A C² obstacle can fail to be plurisubharmonic away from contact.
The real density is nonnegative on every piece used in the restriction
formula. No positivity hypothesis on the full obstacle is imposed.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set MeasureTheory Filter
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {f u : M → ℝ}

theorem UpperTest.contact_pos {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (p : a.UpperTest θ u) (hf : a.Twice f) (le : u ≤ f)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) (eq : a.e i y ∈ {x | u x = f x}) :
    (a.testForm θ f i y).PosSemidef :=
  p i y hy (f ∘ a.e i) ((hf i).contDiffAt ((a.e i).open_source.mem_nhds hy))
    (Eq.symm eq) (Eventually.of_forall fun z => le (a.e i z))

theorem Potential.bounded_laplacian_of_twice [CompactSpace M]
    (b : a.Potential) (hf : a.Twice f) :
    ∃ C : ℝ, ∀ x, |b.laplacian f x| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (b.continuous_laplacian hf).continuousOn
  exact ⟨C,fun x => by simpa only [Real.norm_eq_abs] using hC x (mem_univ x)⟩

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]

/-- Use the actual chart, even if the measurable disjoint partition
selects a different chart on part of the coincidence set. -/
theorem Potential.ContinuousPSH.contact_wedge_chart (hu : b.ContinuousPSH u)
    (hf : a.Twice f) (le : u ≤ f) (i : κ) :
    (a.wedgeMeasure (a.testForm b.metric f) {x | u x = f x}).restrict (a.e i).target =
      (chartMeasure MeasureTheory.volume (a.e i)
        (fun y => topWedgeDensity (a.testForm b.metric f i y))).restrict {x | u x = f x} :=
  b.wedgeMeasure_chart _ (isClosed_eq hu.continuous (a.continuous_test hf)).measurableSet
    (hu.upperTest.contact_pos hf le) (fun _ _ _ hi hj =>
      b.metric_add_hessian_transition hf hi hj) i

end Kahler.ComplexCover
