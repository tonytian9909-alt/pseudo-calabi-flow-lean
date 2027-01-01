module

public import Kahler.MongeAmpere.MongeAmpereEnvelope
import Kahler.WeakIntegralCLM

/-! # Exponential energy inequalities for continuous potentials

The exponential is integrated against a fixed finite measure, while
the energy uses the moving, unnormalized Monge–Ampère measure. Uniform
approximation preserves the constants when the limit lies strictly
below the upper bound on the smooth tests.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- Both the potential and its volume vary. The mass bound follows from
the common background class and does not require a density estimate. -/
theorem IsMALimit.tendsto_energy {u : M → ℝ} {η : Measure M} (h : b.IsMALimit ν u η)
    {v : ℕ → a.Potential} {ψ : ℕ → M → ℝ} (rep : ∀ n, b.Represents (v n) (ψ n))
    (lim : TendstoUniformly ψ u atTop) :
    Tendsto (fun n => ∫ x, -ψ n x ∂(v n).volume ν) atTop (𝓝 (∫ x, -u x ∂η)) := by
  have cont (n : ℕ) := (rep n).continuousPSH.continuous
  let f : C(M,ℝ) := ⟨u,lim.continuous (Eventually.of_forall cont).frequently⟩
  let g (n : ℕ) : C(M,ℝ) := ⟨ψ n,cont n⟩
  have conv : Tendsto g atTop (𝓝 f) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr lim
  exact tendsto_integral_varying_of_mass_le (μ := fun n => (v n).volume ν)
    (fun n => (v n).volume_finite ν) (fun n => ((rep n).mass_real a.cutoffs ν).symm.le)
    conv.neg (h.tendsto rep lim (-f))

/-- A strict upper bound on the limit suffices. The approximating
potentials need neither normalization nor monotonicity. -/
theorem AffineMA.exponential_limit (solve : b.AffineMA) {μ : Measure M} [IsFiniteMeasure μ]
    {k C D : ℝ}
    (smooth : ∀ (v : a.Potential) (u : M → ℝ), b.Represents v u → (∀ x, u x ≤ 0) →
      (∫ x, Real.exp (-k * u x) ∂μ) ≤ Real.exp (C * (∫ x, -u x ∂v.volume ν) + D))
    {u : M → ℝ} (hu : b.ContinuousPSH u) {δ : ℝ} (hδ : 0 < δ) (top : ∀ x, u x ≤ -δ) :
    (∫ x, Real.exp (-k * u x) ∂μ) ≤
      Real.exp (C * (∫ x, -u x ∂a.mongeAmpere ν b.metric u) + D) := by
  obtain ⟨v,ψ,_,rep,lim⟩ := solve.approximate_psh hu
  have ma := solve.ma_limit ν (θ := b.metric) (fun _ _ _ => rfl) hu
  have energy := ma.tendsto_energy rep lim
  let f : C(M,ℝ) := ⟨u,hu.continuous⟩
  let g (n : ℕ) : C(M,ℝ) := ⟨ψ n,(rep n).continuousPSH.continuous⟩
  have conv : Tendsto g atTop (𝓝 f) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr lim
  have mass := ((WeightedAverage.mass_smooth μ).continuous.tendsto _).comp
    (conv.const_smul (-k))
  refine le_of_tendsto_of_tendsto mass ((energy.const_mul C).add_const D).rexp ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp lim δ hδ] with n hn
  refine smooth (v n) (ψ n) (rep n) fun x => ?_
  have near := hn x
  rw [Real.dist_eq] at near
  linarith only [(abs_lt.mp near).1,top x]

end Kahler.ComplexCover.Potential
