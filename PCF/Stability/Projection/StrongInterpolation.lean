module

public import Kahler.HolderSpaces.UnitBallAbsorption
public import Kahler.UnitStrong
public import Kahler.PathDistance.D1Peak
public import PCF.Equation.Poisson.CanonicalLaplacian
public import PCF.CkAlphaEstimate.HigherNorm

/-! # From linear smoothing in the strong coordinates to a linear d₁ estimate

For a family bounded at order 2m a comparison near the origin suffices.
The coordinate norm costs three derivatives. Interpolating at order m
absorbs that cost, including the case when the potential vanishes.
A peak estimate then bounds the zeroth norm by the path distance.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Spatial PCF.ParabolicTheory.Higher

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  (w : a.UnitAtlas) (sm : ∀ h, a.SmoothScalar (c.family.φ h))
  {U : Set H} {m : ℕ} (order : 3 ≤ m)
  (cap : ∃ C : ℝ, ∀ h ∈ U, chartSize c.family (2*m) h ≤ C)
  (near : ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ h ∈ U, ‖c.coord h‖ < ε →
    chartSize c.family (2*m) h ≤ B * ‖c.coord h‖)

include w sm order cap near

/-- Neither the radius nor the interpolation constant depends on h. -/
theorem relative_chartSize :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ h ∈ U, chartSize c.family (2*m) h ≤ A * chartSize c.family 0 h := by
  let := c.completeStrong
  obtain ⟨L,hl,strong⟩ := c.coordinates.norm_le_ballNorm w c.distance.chartBiLip
    c.scalar c.scalar_apply
  obtain ⟨C,far⟩ := cap
  obtain ⟨ε,B,he,hb,small⟩ := near
  let S := max B (C/ε)
  have hs : 0 ≤ S := hb.le.trans (le_max_left _ _)
  refine ⟨_,one_le_ballAbsorptionCost m (S*L),fun h hh => ?_⟩
  have reg := w.scalar (sm h)
  apply reg.absorb
  have step : chartSize c.family (2*m) h ≤ S * ‖c.coord h‖ := by
    rcases lt_or_ge ‖c.coord h‖ ε with close | away
    · exact (small h hh close).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (norm_nonneg _))
    · exact (far h hh).trans (((div_le_iff₀ he).mp (le_max_right B (C/ε))).trans
        (mul_le_mul_of_nonneg_left away hs))
  rw [mul_assoc]
  exact step.trans (mul_le_mul_of_nonneg_left ((strong _ (sm h) (c.potential h)).trans
    (mul_le_mul_of_nonneg_left (reg.mono order) hl)) hs)

variable [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- Only a static estimate at the two endpoints enters this final step. -/
theorem chartSize_le_darvasDistance (lo : Kahler.External.DarvasLower c.family.b ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ h ∈ U, chartSize c.family (2*m) h ≤
      A * c.family.b.darvasDistance ν 0 (c.family.φ h) := by
  obtain ⟨M,hm,relative⟩ := c.relative_chartSize w sm order cap near
  obtain ⟨B,hb,peak⟩ := lo.ballNorm_le_darvasDistance w hm
  have pos := zero_lt_one.trans_le hm
  refine ⟨M * B,mul_pos pos hb,fun h hh => ?_⟩
  rw [mul_assoc]
  have est := relative h hh
  have first := ((w.scalar (sm h)).mono (show 1 ≤ 2*m by omega)).trans est
  exact est.trans (mul_le_mul_of_nonneg_left (peak _ ⟨sm h,_,c.family.represents h⟩ first) pos.le)

end PCF.Flow.CoverChart
