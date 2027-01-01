module

public import Kahler.MetricBallNorm
public import Kahler.CoverVolume
import Kahler.ChartAreaUpper

/-! # From interior coordinate integrals to a moving volume integral

A finite subcover by smaller chart images suffices. The densities need
only be bounded above chart by chart. Neither uniform convergence of the
integrands nor control of their mass near chart boundaries is required.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Metric Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
local notation "W" => (ι → ℂ)

/-- A compact set in the source can be used to estimate the integral
on any measurable subset of its image. -/
theorem Potential.volume_integral_le_chart (b : a.Potential) {i : κ}
    {K : Set W} (hk : IsCompact K) (sub : K ⊆ (a.e i).source)
    {S : Set M} (hs : MeasurableSet S) (inside : S ⊆ a.e i '' K)
    {C : ℝ} (hC : 0 ≤ C) (upper : ∀ z ∈ K, b.density i z ≤ C)
    {g : M → ℝ} (cg : Continuous g) (ng : ∀ x, 0 ≤ g x) :
    (∫ x in S, g x ∂b.volume ν) ≤ C * ∫ z in K, g (a.e i z) ∂ν := by
  have dom : (b.volume ν).restrict S ≤ ENNReal.ofReal C • (ν.restrict K).map (a.e i) := by
    refine Measure.le_iff.mpr fun T ht => ?_
    have inc := inter_subset_right (s := T) |>.trans inside
    have target := inc.trans (image_subset_iff.mpr fun _ hz => (a.e i).map_source (sub hz))
    have cmp := chartMeasure_le_area ν _ hk.measurableSet sub upper (ht.inter hs) inc
    rw [← b.volume_chart, Measure.restrict_apply (ht.inter hs),
      inter_eq_self_of_subset_left target] at cmp
    rw [Measure.restrict_apply ht, smul_apply, smul_eq_mul]
    exact cmp.trans (mul_le_mul_right (measure_mono inter_subset_left) _)
  have cont := (a.e i).continuousOn.mono sub
  have meas := cont.aemeasurable (μ := ν) hk.measurableSet
  have ig : Integrable g ((ν.restrict K).map (a.e i)) :=
    (integrable_map_measure cg.aestronglyMeasurable meas).mpr
      ((cg.comp_continuousOn cont).integrableOn_compact hk)
  have cmp := integral_mono_measure dom (Eventually.of_forall ng)
    (ig.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
    integral_map meas ig.aestronglyMeasurable] at cmp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M] [BorelSpace M] in
private theorem integral_le_cover {μ : Measure M} {g : M → ℝ}
    (hg : Integrable g μ) (ng : ∀ x, 0 ≤ g x) {U : M → Set M}
    (meas : ∀ x, MeasurableSet (U x)) {s : Finset M}
    (cover : univ ⊆ ⋃ x ∈ s, U x) :
    (∫ y, g y ∂μ) ≤ ∑ x ∈ s, ∫ y in U x, g y ∂μ := by
  have int (x) (_ : x ∈ s) := hg.indicator (meas x)
  simp_rw [← integral_indicator (meas _)]
  rw [← integral_finsetSum _ int]
  apply integral_mono hg (integrable_finsetSum _ int)
  intro y
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (cover (mem_univ y))
  exact (indicator_of_mem hy g).symm.trans_le (Finset.single_le_sum
    (f := fun z => (U z).indicator g y) (fun _ _ => indicator_nonneg (fun _ _ => ng _) _) hx)

namespace UnitAtlas
variable [CompactSpace M] (w : a.UnitAtlas)
include w

theorem tendsto_volume_integral_zero {b : ℕ → a.Potential} {g : ℕ → M → ℝ}
    (cg : ∀ n, Continuous (g n)) (ng : ∀ n x, 0 ≤ g n x)
    (bound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ z ∈ ball (0 : W) 1, (b n).density i z ≤ C)
    (small : ∀ i, ∀ K ⊆ ball (0 : W) 1, IsCompact K →
      Tendsto (fun n => ∫ z in K, g n (a.e i z) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g n x ∂(b n).volume ν) atTop (𝓝 0) := by
  choose i z hz eq using w.cover
  choose r hr sub using fun x => nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds (hz x))
  let U (x : M) := a.e (i x) '' ball (z x) (r x)
  have src (x) := (sub x).trans (ball_subset_closedBall.trans (w.inside (i x)))
  have op (x) : IsOpen (U x) := (a.e _).isOpen_image_of_subset_source
    isOpen_ball (ball_subset_closedBall.trans (src x))
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,z x,mem_ball_self (hr x),eq x⟩)
  have loc (x : M) : Tendsto (fun n => ∫ y in U x, g n y ∂(b n).volume ν) atTop (𝓝 0) := by
    obtain ⟨C,hC,cap⟩ := bound (i x)
    have lim := (small (i x) _ (sub x) (isCompact_closedBall _ _)).const_mul C
    rw [mul_zero] at lim
    exact squeeze_zero (fun n => integral_nonneg (ng n)) (fun n =>
      (b n).volume_integral_le_chart ν (isCompact_closedBall _ _) (src x) (op x).measurableSet
        (image_mono ball_subset_closedBall) hC (fun y hy => cap n y (sub x hy)) (cg n) (ng n)) lim
  have lim := tendsto_finsetSum s (fun x _ => loc x)
  simp only [Finset.sum_const_zero] at lim
  refine squeeze_zero (fun n => integral_nonneg (ng n)) (fun n => ?_) lim
  let := (b n).volume_finite ν
  exact integral_le_cover ((cg n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (ng n) (fun x => (op x).measurableSet) cover

end UnitAtlas
end Kahler.ComplexCover
