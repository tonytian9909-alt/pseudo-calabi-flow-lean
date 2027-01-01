module

public import Kahler.PoissonSegment
import Kahler.DualApproximation
import Kahler.WeightedAverage
import Kahler.TestDensity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # Comparing inverse energies for continuous sources

Only the first endpoint requires Poincaré. Its constant is multiplied
by the uniform approximation error and disappears in the limit.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {ψ φ : X → ℝ} {B L : ℝ}

omit [Nonempty X] in
private theorem continuous_mean (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun g : C(X, ℝ) => ∫ x, g x ∂μ) :=
  by simpa only [WeightedAverage.integral_apply] using
    (show Continuous (fun g => WeightedAverage.integral μ g) from
      (WeightedAverage.integral μ).continuous)

theorem SegmentPoisson.compare (solve : b.SegmentPoisson k u ν) (w : a.Partition)
    (hk : b.Represents k ψ) (hu : k.Represents u φ)
    (lowK : ∀ x, -B ≤ b.ratio k x) (lowU : ∀ x, -B ≤ b.ratio u x)
    (cap : ∀ x, |φ x| ≤ L) (hl : 0 ≤ L)
    {P : ℝ} (poin : ∀ v, a.Twice v → (∫ x, v x ∂b.probability ν) = 0 →
      (∫ x, v x ^ 2 ∂b.probability ν) ≤ P * k.dirichlet ν v) :
    k.GreenComparison u ν (b.probability ν) (2 * Real.exp B * L) := by
  intro f hf zero A bound v hv
  let μ := b.probability ν
  let D := 2 * Real.exp B * L
  let F : C(X, ℝ) := ⟨f,hf⟩
  let V : C(X, ℝ) := ⟨v,a.continuous_test hv⟩
  let J (g : C(X, ℝ)) :=
    2 * (∫ x, (g * V) x ∂μ) - u.dirichlet ν v - D * ∫ x, (g ^ 2) x ∂μ
  have cj : Continuous J :=
    ((continuous_const.mul ((continuous_mean μ).comp
      (continuous_id.mul continuous_const))).sub continuous_const).sub
        (continuous_const.mul ((continuous_mean μ).comp (continuous_id.pow 2)))
  choose! g centered close using fun ε (he : 0 < ε) => a.approximate_centered μ F.continuous zero he
  let G (ε : ℝ) : C(X, ℝ) := ⟨(g ε).val,a.continuous_test4 (g ε)⟩
  have right : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have conv : Tendsto G (𝓝[>] 0) (𝓝 F) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ right
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    exact (ContinuousMap.dist_le he.le).mpr fun x => by rw [Real.dist_eq]; exact close ε he x
  have coeff : Tendsto (fun ε : ℝ => 1 - ε * P) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul,sub_zero] using (right.mul_const P).const_sub 1
  have limit : 1 * J F ≤ A + 0 := by
    apply le_of_tendsto_of_tendsto (coeff.mul (cj.continuousAt.tendsto.comp conv))
      (right.const_add A)
    filter_upwards [self_mem_nhdsWithin,coeff.eventually (lt_mem_nhds zero_lt_one)]
      with ε (he : 0 < ε) (pos : 0 < 1 - ε * P)
    obtain ⟨y,hy,mean,eq,dual⟩ := solve.smooth_bound w hk hu lowK lowU cap hl (g ε)
      (centered ε he)
    have approx := bound.approximate F.continuous (G ε).continuous hy eq
      (poin y hy mean) he (close ε he)
    have le : J (G ε) ≤ k.dirichlet ν y := by
      change 2 * (∫ x, (g ε).val x * v x ∂μ) - _ -
        D * (∫ x, (g ε).val x ^ 2 ∂μ) ≤ _
      exact sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mpr (dual v hv))
    exact (mul_le_mul_of_nonneg_left le pos.le).trans approx
  rw [one_mul,add_zero] at limit
  exact sub_le_iff_le_add'.mp (sub_le_iff_le_add.mp limit)

end Kahler.ComplexCover.Potential
