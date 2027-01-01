module

public import Kahler.LinearPeak
public import Kahler.PathDistance.D1Comparison

/-! # Linear control of a potential by its smooth Darvas distance

The comparison uses just the first endpoint of the L¹ sum in Darvas's
lower bound. The relative derivative estimate is the only additional
condition on the potential. No energy normalization is required.
-/
@[expose] public section
namespace Kahler.External.DarvasLower
open MeasureTheory Spatial

variable {κ X : Type*} [Fintype κ] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- Keep the absolute value in the mean at the reference endpoint. -/
theorem abs_mean_bound {I : Type*} [Fintype I] [DecidableEq I]
    {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
    (lower : DarvasLower b ν) :
    ∃ C : ℝ, 1 < C ∧ ∀ ρ, b.DarvasPoint ρ →
      (∫ x, |ρ x| ∂b.probability ν) ≤ C * b.smoothDistance ν 0 ρ := by
  obtain ⟨C,hC,cmp⟩ := lower
  refine ⟨C,hC,?_⟩
  rintro ρ ⟨smooth,u,rep⟩
  have bound := cmp _ _ _ _ b.represents_self rep (fun _ => contDiffOn_const) smooth
  simp only [Pi.zero_apply,zero_sub,abs_neg] at bound
  exact (le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)).trans bound

variable [CompactSpace X] [Nonempty X] {I : Type} [Fintype I] [DecidableEq I] {a : ComplexCover I κ X}
  {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  (lower : DarvasLower b ν) (atlas : a.UnitAtlas)
include lower atlas

/-- A single constant works for all admissible potentials satisfying the
same first-derivative comparison. -/
theorem ballNorm_le_smoothDistance {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, b.DarvasPoint ρ →
      ballNorm (a.localScalar ρ) 1 ≤ M * ballNorm (a.localScalar ρ) 0 →
      ballNorm (a.localScalar ρ) 0 ≤ C * b.smoothDistance ν 0 ρ := by
  obtain ⟨L,hL,peak⟩ := b.chart_peak_l1 ν atlas.inside
  obtain ⟨D,hD,mean⟩ := lower.abs_mean_bound
  let K := 4 * L * (4 * M) ^ (2 * Fintype.card I)
  have pos : 0 < K := by unfold K; positivity
  refine ⟨K * D,mul_pos pos (zero_lt_one.trans hD),fun ρ hρ bound => ?_⟩
  obtain ⟨u,rep⟩ := hρ.2
  rw [mul_assoc K D]
  exact (peak M hM ρ (a.continuous_test rep.twice) (atlas.scalar hρ.1) bound).trans
    (mul_le_mul_of_nonneg_left (mean ρ hρ) pos.le)

/-- Chain version for the distance used on normalized states. -/
theorem ballNorm_le_darvasDistance {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, b.DarvasPoint ρ →
      ballNorm (a.localScalar ρ) 1 ≤ M * ballNorm (a.localScalar ρ) 0 →
      ballNorm (a.localScalar ρ) 0 ≤ C * b.darvasDistance ν 0 ρ := by
  obtain ⟨C,hC,cmp⟩ := lower.ballNorm_le_smoothDistance atlas hM
  have zero : b.DarvasPoint 0 := ⟨fun _ => contDiffOn_const,b,b.represents_self⟩
  refine ⟨C,hC,fun ρ hρ => ?_⟩
  rw [← b.smoothDistance_eq ν zero hρ]
  exact cmp ρ hρ

end Kahler.External.DarvasLower
