module

public import Kahler.SmoothingScale
public import Kahler.PartitionSmoothing

/-! # One common smooth approximation on a compact manifold

The seminorm can be the sum of the first and second derivative supremum
seminorms. Its kernel must contain the constants. Uniform control of the
oscillation of the sampled functions follows from their modulus.
-/
@[expose] public section
noncomputable section
namespace Kahler.SmoothingScale
open scoped Manifold ContDiff

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [MetricSpace X] [CompactSpace X]
  [ChartedSpace H X] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

/-- δ and the differential seminorm are fixed before choosing a modulus.
Neither the net of sample points nor the auxiliary scale depends on v. -/
theorem of_partition
    (d : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (hd : d 1 = 0)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {w : ℝ → ℝ} (hw : Modulus w) :
    ∃ s : SmoothingScale w δ, s.r < ρ ∧ s.W s.r = δ ∧
      s.Smooths (fun a : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑a) d :=
  of_approximation (fun a : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑a) d
    (fun a => a.contMDiff.continuous) hδ hρ hw
    (fun hσ hB => partition_smoothing I d hd hσ hδ.le hB)

end Kahler.SmoothingScale
