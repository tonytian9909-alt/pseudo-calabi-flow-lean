module

public import Kahler.DirichletCompletion
public import Kahler.CoverLengthTrace
import Kahler.Energy.CoverAubinCocycleSegment
import Mathlib.Tactic.NormNum

/-! # Comparing energies in a fixed Kähler class

Only the gradient term changes. The comparison coefficient uses
the density and the relative trace, controlled for a fixed pair.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

section Metrics
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (u v : a.Potential)

/-- Multiplier for the squared norm when passing from u to v.
It does not depend on a partition of unity or a volume unit. -/
def dirichletFactor : ℝ :=
  max 1 (⨆ x, Real.exp (u.ratio v x) * Wedge.trace (u.frame v x).w)

theorem one_le_dirichletFactor : 1 ≤ u.dirichletFactor v := le_max_left _ _

theorem dirichletFactor_le {C : ℝ} (hc : 1 ≤ C)
    (cap : ∀ x, Real.exp (u.ratio v x) * Wedge.trace (u.frame v x).w ≤ C) :
    u.dirichletFactor v ≤ C :=
  max_le hc (Real.iSup_le cap (zero_le_one.trans hc))

variable [CompactSpace M]

theorem gradEnergy_mul_density_le (f : M → ℝ) (x : M) :
    Real.exp (u.ratio v x) * v.gradEnergy f x ≤ u.dirichletFactor v * u.gradEnergy f x := by
  have le := v.length_sq_le_trace u f x
  rw [v.length_energy,u.length_energy] at le
  have cont := (u.continuous_ratio v).rexp.mul (u.continuous_trace_frame v)
  refine (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_ciSup (isCompact_range cont).bddAbove x).trans (le_max_right _ _))
    (u.gradEnergy_nonneg _ _)

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
theorem dirichlet_le_factor {φ f : M → ℝ} (rep : u.Represents v φ) (hf : a.Twice f) :
    v.dirichlet ν f ≤ u.dirichletFactor v * u.dirichlet ν f := by
  rw [dirichlet,dirichlet, rep.probability_ratio w ν,
    integral_exp_density (u.continuous_ratio v),← integral_const_mul]
  apply integral_mono _ _ (u.gradEnergy_mul_density_le v f)
  · exact ((u.continuous_ratio v).rexp.mul (v.continuous_gradEnergy hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((u.continuous_gradEnergy hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

end Metrics

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
local notation "core" => b.dirichletCore w ν g
variable (k : b.SameClass)

theorem dirichletCore_test_le (ξ : a.Test) :
    ‖(b.dirichletCore w ν k).ofTest ξ‖ ≤ Real.sqrt (g.val.dirichletFactor k.val) *
      ‖(core).ofTest ξ‖ := by
  obtain ⟨_,hg⟩ := g.property
  obtain ⟨_,hk⟩ := k.property
  have le := g.val.one_le_dirichletFactor k.val
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (zero_le_one.trans le), dirichletCore_norm_sq,
    dirichletCore_norm_sq, mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) le)
    (g.val.dirichlet_le_factor k.val w ν (hg.diff hk) ξ.property)

end Kahler.ComplexCover.Potential
