module

public import Kahler.CoverLaplacian
public import Kahler.CoverProbability
public import Kahler.HolderSpaces.JetRestart

/-! # A fixed-background estimate in the mean-zero gauge

The test function is already regular. The bound only concerns its
own Laplacian and does not assert solvability for arbitrary data.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {X ι κ : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [Fintype ι] [DecidableEq ι]
  {a : ComplexCover ι κ X}

/-- The same linear constant controls all mean-zero tests on the fixed partition. -/
def PoissonSchauder (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (α : ℝ) (lip : ∀ i, ChartBiLip (a.e i)) (w : a.Partition) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ (φ : X → ℝ)
    (reg : ∀ i, ContDiffOn ℝ 3 (φ ∘ a.e i) (a.e i).source),
    (∫ x, φ x ∂b.probability ν) = 0 → ∀ C : ℝ, 0 ≤ C →
    (∀ x, |b.laplacian φ x| ≤ C) →
    (∀ x y, |b.laplacian φ x - b.laplacian φ y| ≤ C * dist x y ^ α) →
    Partition.holderNorm lip reg w α ≤ L * C

end Kahler.ComplexCover.Potential
