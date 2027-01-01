module

public import Kahler.Pluripotential.EnvelopePenalty
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # A single sequence for the obstacle and its envelope

The same penalized equations give uniform convergence of the potentials
and divergence of the penalty parameters. This permits taking weak limits
of the volume measures and localizing them on the contact set.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.AffineMA
open Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}

theorem envelope_sequence (solve : b.AffineMA)
    {f : M → ℝ} (cf : Continuous f) :
    ∃ (g : ℕ → M → ℝ) (β : ℕ → ℝ) (v : ℕ → a.Potential) (ψ : ℕ → M → ℝ),
      (∀ n, a.SmoothScalar (g n)) ∧ (∀ n, a.SmoothScalar (ψ n)) ∧
      (∀ n, b.Represents (v n) (ψ n)) ∧ TendstoUniformly ψ (b.envelope f) atTop ∧
      TendstoUniformly g f atTop ∧ Tendsto β atTop atTop ∧
      (∀ n x, b.ratio (v n) x = β n * (ψ n x - g n x)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have uniform {u : ℕ → M → ℝ} {z : M → ℝ}
      (h : ∀ n x, |u n x - z x| < ε n) : TendstoUniformly u z atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun δ hd => ?_
    filter_upwards [lim.eventually (gt_mem_nhds hd)] with n hn x
    rw [Real.dist_eq,abs_sub_comm]
    exact (h n x).trans hn
  choose g β v ψ large sg sψ rep eq hg hψ using fun n : ℕ =>
    solve.approximate_envelope cf (show 0 < ε n by unfold ε; positivity) n
  exact ⟨g,β,v,ψ,sg,sψ,rep,uniform hψ,uniform hg,
    tendsto_atTop_mono (fun n => (large n).le) tendsto_natCast_atTop_atTop,eq⟩

theorem envelope_continuous (solve : b.AffineMA)
    {f : M → ℝ} (cf : Continuous f) : Continuous (b.envelope f) := by
  obtain ⟨_,_,_,_,_,_,rep,lim,_⟩ := solve.envelope_sequence cf
  exact lim.continuous (Eventually.of_forall fun n => (rep n).continuousPSH.continuous).frequently

theorem envelope_greatest (solve : b.AffineMA)
    {f : M → ℝ} (cf : Continuous f) :
    IsGreatest {v | b.ContinuousPSH v ∧ v ≤ f} (b.envelope f) :=
  b.envelope_greatest cf (solve.envelope_continuous cf)

end Kahler.ComplexCover.Potential.AffineMA
