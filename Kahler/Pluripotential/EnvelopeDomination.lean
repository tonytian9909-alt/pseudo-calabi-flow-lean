module

public import Kahler.MongeAmpere.MongeAmpereEnvelope
public import Kahler.Pluripotential.PenaltyRatio
import Kahler.WeakVolumeBound
import Kahler.WeightedPenalty
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # Domination of the volume of an envelope

A determinant upper bound on the semipositive locus of the obstacle
passes to the full volume of its envelope. The prescribed comparison
volume can be in another Kähler class. This only uses the solvability
of the positive-slope equation on the envelope background.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.AffineMA
open Filter MeasureTheory Set
open scoped ComplexOrder Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b v : a.Potential} {f : M → ℝ} {C : ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- No mass normalization or positivity of the obstacle away from
the semipositive locus is required. The constant is preserved. -/
theorem envelope_volume_le (solve : b.AffineMA) (hf : a.Twice f) (hC : 0 < C)
    (cap : ∀ x, (a.testForm b.metric f (a.index x) (a.point x)).PosSemidef →
      v.detRatio (a.testForm b.metric f) x ≤ C) :
    a.mongeAmpere ν b.metric (b.envelope f) ≤ ENNReal.ofReal C • v.volume ν := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose β u ψ hβ _ rep near err using fun n : ℕ =>
    solve.approximate_weighted v (a.continuous_test hf) (show 0 < ε n by unfold ε; positivity) n
  have uniform : TendstoUniformly ψ (b.envelope f) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun δ hd => ?_
    filter_upwards [lim.eventually (gt_mem_nhds hd)] with n hn x
    rw [Real.dist_eq,abs_sub_comm]
    exact (near n x).trans hn
  have bound (n : ℕ) := penalty_ratio_bound hf (rep n) hC (hβ n) cap (err n)
  have h := solve.ma_limit ν (θ := b.metric) (fun _ _ _ => rfl)
    (solve.envelope_greatest (a.continuous_test hf)).1.1
  let := h.finite
  exact volume_le_of_ratio_limit ν hC (by simpa using lim.const_mul 2) bound
    (h.tendsto rep uniform)

/-- The support and domination arguments are independent. Applying
support last restricts the comparison measure to the coincidence set. -/
theorem envelope_volume_le_restrict (solve : b.AffineMA) (hf : a.Twice f) (hC : 0 < C)
    (cap : ∀ x, (a.testForm b.metric f (a.index x) (a.point x)).PosSemidef →
      v.detRatio (a.testForm b.metric f) x ≤ C) :
    a.mongeAmpere ν b.metric (b.envelope f) ≤
      ENNReal.ofReal C • (v.volume ν).restrict {x | b.envelope f x = f x} := by
  have sub := Measure.restrict_mono (s := {x | b.envelope f x = f x}) (Subset.refl _)
    (solve.envelope_volume_le ν hf hC cap)
  rw [Measure.restrict_smul] at sub
  exact (solve.envelope_supported ν (fun _ _ _ => rfl) (a.continuous_test hf)).le.trans sub

end Kahler.ComplexCover.Potential.AffineMA
