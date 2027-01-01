module

public import Kahler.CoverBiholomorphicEquiv
public import Kahler.Energy.CoverMabuchiPull
public import Kahler.CoverPotentialPull
import Kahler.CoverPartition
import Kahler.CoverSubstitution

/-! # Recentering the relative energies by an inverse automorphism

Chen–Zheng, Lemma 7.6. The same inverse pullback carries both endpoints
of the segment to the original background and the recentered metric.
The energy identities hold before imposing any normalization or scalar
curvature condition.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- If e pulls the reference metric to the representative of ρ, then
the relative perturbation φ − ρ becomes a perturbation of the original
reference after composition with e⁻¹. Both relative energies are preserved. -/
theorem Represents.recenter (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {b u v : a.Potential} {ρ φ : X → ℝ} (p : b.Represents u ρ) (q : b.Represents v φ)
    (e : X ≃ X) (de : a.ComplexDifferentiable e) (di : a.ComplexDifferentiable e.symm)
    (pull : b.MetricPull u e) :
    ∃ w : a.Potential, b.Represents w ((φ - ρ) ∘ e.symm) ∧
      u.aubinMabuchi ν v (φ - ρ) = b.aubinMabuchi ν w ((φ - ρ) ∘ e.symm) ∧
      u.mabuchi ν v (φ - ρ) = b.mabuchi ν w ((φ - ρ) ∘ e.symm) := by
  have back := pull.symm de di
  have hol := di.mapsHolomorphically (e := e.symm) de
  have diff := p.diff q
  obtain ⟨w,rep,moving⟩ := back.exists_representative hol diff
  have seg := back.segmentPull hol moving
  have change := back.substitution ν hol e.symm.bijective
  exact ⟨w,rep,
    (diff.aubinMabuchi_pull a.cutoffs ν rep e.symm rfl change seg.ratio).symm,
    (diff.mabuchi_pull a.cutoffs ν rep e.symm rfl change seg.ratio seg.ricci).symm⟩

end Kahler.ComplexCover.Potential
