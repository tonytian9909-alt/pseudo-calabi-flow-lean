module

public import Kahler.CoverCurvature
public import PCF.W1pEstimate.Evolution.CoverCentered

/-! # Uniform estimates on a fixed compact complex cover

The two functional inequalities are the only external estimates.
The curvature constants are fixed before the solution or any bound
on its log density.
-/
@[expose] public section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler MeasureTheory Set

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (b.energyFamily w ν))
  (hs : UniformMovingSobolev n (b.energyFamily w ν))

include hp hs

/-- A single smallness threshold works in the moving and background
metrics. The density hypothesis is imposed on the entire open interval.
No assumption on a time-zero gradient or gauge is needed. -/
theorem uniform_small_on_cover {q : ℝ} (hq : 0 < q) (m : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T ε : ℝ, 0 < ε → ∃ L : ℝ,
      ∀ f : CoverPath b, f.Joint (Ioo 0 T) →
      (∀ r ∈ Ioo 0 T, Nonempty (f.At r m)) →
      (∀ r ∈ Ioo 0 T, ∀ x, |f.F r x| ≤ δ) → ∀ t ∈ Ico ε T,
        sobolev ((f.u t).volume ν) q (f.F t) ((f.u t).length (f.F t)) ≤ L ∧
        sobolev (b.volume ν) q (f.F t) (b.length (f.F t)) ≤ L := by
  obtain ⟨B, hb, lower⟩ := b.uniform_bisectional
  obtain ⟨C, hc, ricci⟩ := b.uniform_ricci
  obtain ⟨δ, hd, hd₁, est⟩ := uniform_small_of_energy w ν hp hs hq hb hc m
  refine ⟨δ, hd, hd₁, ?_⟩
  intro T ε he
  obtain ⟨L, hL⟩ := est T ε he
  exact ⟨L, fun f d flow => hL f d flow fun t _ => ⟨lower (f.u t), ricci (f.u t)⟩⟩

end PCF.ContinuationEstimates.CoverPath
