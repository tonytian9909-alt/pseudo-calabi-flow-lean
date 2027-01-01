module

public import Kahler.BallPeak
public import Kahler.ChartMass
public import Kahler.MetricBallNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A linear L¹ bound for peaks with a relative derivative estimate

If the first norm is at most M times the zeroth norm, an interior ball of
radius 1/(4M) detects a quarter of the peak. The cost of the background
measure is chosen before M and the function. The unit balls need not cover
the manifold to estimate the norm restricted to these balls.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set Spatial

/-- The peak ball can be chosen with a radius independent of the height.
The open unit balls need not contain a point attaining the supremum. -/
theorem Spatial.OnBalls.fixed_peak_ball {ι : Type*} [Finite ι] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ι → E → ℝ} (hf : OnBalls f) (hm : 0 < ballNorm f 0)
    {M : ℝ} (hM : 1 ≤ M) (bound : ballNorm f 1 ≤ M * ballNorm f 0) :
    ∃ j y, ball y (1 / (4 * M)) ⊆ ball 0 1 ∧
      ∀ z ∈ ball y (1 / (4 * M)), ballNorm f 0 / 4 ≤ |f j z| := by
  obtain ⟨j,y,r,hr,_,eq,inside,low⟩ := hf.peak_ball hm
  have rad : 1 / (4 * M) ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * M)).mpr
    apply le_of_mul_le_mul_left _ hm
    calc
      ballNorm f 0 * 1 = 4 * ballNorm f 1 * r := (mul_one _).trans eq.symm
      _ ≤ 4 * (M * ballNorm f 0) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num)) hr.le
      _ = _ := by ring
  exact ⟨j,y,(ball_subset_ball rad).trans inside,fun z hz => low z (ball_subset_ball rad hz)⟩

namespace ComplexCover.Potential
variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]

/-- A positive threshold on a single coordinate ball forces L¹ mass with
respect to the background probability measure, in real dimension 2n. -/
theorem chart_mass_l1 {a : ComplexCover I κ X} (b : a.Potential)
    (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
    (inside : ∀ i, closedBall 0 1 ⊆ (a.e i).source) :
    ∃ L : ℝ, 0 < L ∧ ∀ v : X → ℝ, Continuous v → ∀ i (y : I → ℂ) (r p : ℝ),
      0 < r → 0 ≤ p → ball y r ⊆ ball 0 1 →
      (∀ z ∈ ball y r, p ≤ |v (a.e i z)|) →
      p * r ^ (2 * Fintype.card I) ≤ L * ∫ x, |v x| ∂b.probability ν := by
  obtain ⟨L,hL,mass⟩ := b.chart_ball_measure ν inside
  refine ⟨L,hL,fun v cv i y r p hr hp sub low => ?_⟩
  have cmp := mass i y r hr sub {x | p ≤ |v x|}
    (isClosed_le continuous_const cv.abs).measurableSet low
  apply (mul_le_mul_of_nonneg_left cmp hp).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => abs_nonneg (v x))
    (cv.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) p) hL.le

/-- The chart mass constant is uniform even when the relative bound M
varies. The factor (4M)^(2n) is the reciprocal Euclidean volume ratio. -/
theorem chart_peak_l1 {J : Type} [Fintype J] [DecidableEq J]
    {a : ComplexCover J κ X} (b : a.Potential)
    (ν : Measure (J → ℂ)) [ν.IsAddHaarMeasure]
    (inside : ∀ i, closedBall 0 1 ⊆ (a.e i).source) :
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M → ∀ v : X → ℝ, Continuous v →
      OnBalls (a.localScalar v) →
      ballNorm (a.localScalar v) 1 ≤ M * ballNorm (a.localScalar v) 0 →
      ballNorm (a.localScalar v) 0 ≤
        4 * L * (4 * M) ^ (2 * Fintype.card J) * ∫ x, |v x| ∂b.probability ν := by
  obtain ⟨L,hL,mass⟩ := b.chart_mass_l1 ν inside
  refine ⟨L,hL,fun M hM v cv smooth bound => ?_⟩
  rcases (smooth.nonneg 0).eq_or_lt with zero | pos
  · rw [← zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  obtain ⟨i,y,sub,low⟩ := smooth.fixed_peak_ball pos hM bound
  have estimate := mass v cv i y _ _ (by positivity) (by positivity) sub low
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    div_le_iff₀ (by norm_num)] at estimate
  exact estimate.trans_eq (by ring)

end ComplexCover.Potential
end Kahler
