module

public import Kahler.ChartConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform convergence and uniqueness of the scalar limit

The scalar estimate alone controls the limit, independently of the
choice of local representatives, the waiting time and the decay rate.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {U : ℝ → X → ℝ}
  {ψ χ : X → ℝ} {δ s : ℝ}

theorem ExponentialFrom.tendstoUniformly (rate : b.ExponentialFrom U ψ δ s) (hd : 0 < δ) :
    TendstoUniformly U ψ atTop := by
  obtain ⟨C,_,bound⟩ := rate.1
  have decay := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))).const_mul C
  rw [mul_zero] at decay
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop s, decay.eventually (gt_mem_nhds hε)] with t ht small
  intro x
  rw [dist_comm, Real.dist_eq]
  exact (bound t ht x).trans_lt small

theorem ExponentialFrom.tendsto (rate : b.ExponentialFrom U ψ δ s) (hd : 0 < δ) (x : X) :
    Tendsto (fun t => U t x) atTop (𝓝 (ψ x)) :=
  (rate.tendstoUniformly hd).tendsto_at x

theorem ExponentialTo.tendsto (h : b.ExponentialTo U ψ) (x : X) :
    Tendsto (fun t => U t x) atTop (𝓝 (ψ x)) := by
  obtain ⟨_,hd,rate⟩ := h
  exact (rate 1 one_pos).tendsto hd x

theorem ExponentialTo.unique (h : b.ExponentialTo U ψ) (k : b.ExponentialTo U χ) : ψ = χ :=
  funext fun x => tendsto_nhds_unique (h.tendsto x) (k.tendsto x)

/-- A pointwise limit along any sequence of times tending to infinity
already determines the exponentially approached potential. -/
theorem ExponentialTo.eq_of_subsequence (h : b.ExponentialTo U ψ)
    {τ : ℕ → ℝ} (div : Tendsto τ atTop atTop)
    (conv : ∀ x, Tendsto (fun n => U (τ n) x) atTop (𝓝 (χ x))) : ψ = χ :=
  funext fun x => tendsto_nhds_unique ((h.tendsto x).comp div) (conv x)

end Kahler.ComplexCover.Potential
