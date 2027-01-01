module

public import LCMA.PeakMass

/-! # Local tests for finitely many scales at one pole -/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover MeasureTheory Set
open scoped Topology

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [MeasurableSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- Only the finitely many upper endpoints are used in the support
condition. For zero blocks the neighborhood is the whole space. -/
def blockNeighborhood (D : ℝ → X → X → ℝ) (r : ℕ → ℝ) (J : ℕ) (z : X) : Set X :=
  {x | ∀ i < J, D (r i) z x < 1}

def blockVolumes (μ : Measure X) (D : ℝ → X → X → ℝ) (r : ℕ → ℝ) (z : X) (i : ℕ) : ℝ :=
  unitMass μ D (r i) z

theorem SpatialControl.blockNeighborhood_mem {μ : Measure X} (c : SpatialControl d p μ B δ)
    {h : H} (hf : ∀ x, |d.F h x| ≤ B) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (small : ∀ i, r i ≤ 1) (J : ℕ) (z : X) :
    blockNeighborhood (δ h) r J z ∈ 𝓝 z := by
  change ∀ᶠ x in 𝓝 z, ∀ i ∈ Iio J, δ h (r i) z x < 1
  refine (Set.finite_Iio J).eventually_all.mpr fun i _ => ?_
  exact (isOpen_lt (c.continuous h hf _ (hr i) (small i) z) continuous_const).mem_nhds
    (((c.comparison.metric h hf).diag _ (hr i) (small i) z).trans_lt zero_lt_one)

end LCMA
