module

public import Kahler.Pluripotential.EnvelopeSequence
public import Mathlib.Topology.UniformSpace.Dini
import Kahler.CoverShift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Decreasing approximation by smooth strictly positive potentials

Use the penalized envelope of a continuous plurisubharmonic obstacle.
After extracting a subsequence, adding constants orders the functions
without changing their metrics. Dini's theorem works in the reverse
direction for any decreasing family of representatives.
-/
@[expose] public section
namespace Kahler
open Filter MeasureTheory
open scoped Topology

/-- From errors below εₙ = 2⁻ⁿ, a shift by 3εₙ puts all values between
f + 2εₙ and f + 4εₙ. These intervals have disjoint interiors for
successive n. No topology on the domain is required. -/
theorem antitone_subseq_add_const {X : Type*} {u : ℕ → X → ℝ} {f : X → ℝ}
    (lim : TendstoUniformly u f atTop) :
    ∃ (m : ℕ → ℕ) (c : ℕ → ℝ), StrictMono m ∧ Tendsto c atTop (𝓝 0) ∧
      Antitone (fun n x => u (m n) x + c n) := by
  have bound (n : ℕ) : ∀ᶠ k in atTop, ∀ x, |f x - u k x| < (1/2:ℝ)^n := by
    simpa only [Real.dist_eq] using Metric.tendstoUniformly_iff.mp lim _ (pow_pos
      (by norm_num : (0:ℝ) < 1/2) n)
  obtain ⟨m,mono,near⟩ := extraction_forall_of_eventually bound
  refine ⟨m,fun n => 3*(1/2:ℝ)^n,mono,?_,antitone_nat_of_succ_le fun n x => ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 3
  · have high := (abs_lt.mp (near (n+1) x)).1
    dsimp
    rw [pow_succ] at high ⊢
    linarith only [high,(abs_lt.mp (near n x)).2]

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {f : M → ℝ}

/-- Every decreasing sequence of representatives with continuous PSH
limit converges in the uniform topology used for weak volume limits. -/
theorem ContinuousPSH.tendstoUniformly_of_antitone (hf : b.ContinuousPSH f)
    {v : ℕ → a.Potential} {ψ : ℕ → M → ℝ} (rep : ∀ n, b.Represents (v n) (ψ n))
    (anti : Antitone ψ) (lim : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (f x))) :
    TendstoUniformly ψ f atTop :=
  Antitone.tendstoUniformly_of_forall_tendsto
    (fun n => (rep n).continuousPSH.continuous) anti hf.continuous lim

variable [T2Space M]

/-- Approximation from above within the original class. The penalty
solutions need not themselves be ordered. -/
theorem AffineMA.decreasing_approximation
    (solve : b.AffineMA) (hb : b.Smooth) (hf : b.ContinuousPSH f) :
    ∃ (v : ℕ → a.Potential) (ψ : ℕ → M → ℝ),
      (∀ n, b.Represents (v n) (ψ n)) ∧ (∀ n, (v n).Smooth) ∧ Antitone ψ ∧
      ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (f x)) := by
  obtain ⟨_,_,v,u,_,sm,rep,lim,_⟩ := solve.envelope_sequence hf.continuous
  rw [hf.envelope_eq] at lim
  obtain ⟨m,c,mono,zero,anti⟩ := antitone_subseq_add_const lim
  refine ⟨fun n => (v (m n)).shift (-c n), fun n x => u (m n) x + c n, ?_, ?_, anti, ?_⟩
  · intro n
    simpa only [sub_neg_eq_add] using (rep (m n)).shift (-c n)
  · exact fun n i => (hb.of_represents (rep (m n)) (sm (m n)) i).sub contDiffOn_const
  · intro x
    simpa only [add_zero,Function.comp_apply] using
      ((lim.tendsto_at x).comp mono.tendsto_atTop).add zero

end ComplexCover.Potential
end Kahler
