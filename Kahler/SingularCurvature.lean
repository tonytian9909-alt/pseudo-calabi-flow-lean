module

public import Kahler.Dbar.DbarWeight
public import Kahler.Dbar.WeightCurvature
public import Kahler.LeviCurrentLimit
public import Kahler.LogIntegrable
import Kahler.HolomorphicNull
import Mathlib.Tactic.Positivity

/-! # Curvature at a logarithmic pole

The subtraction of δP takes place before the distributional limit.
The zero set may lie in the support of any test. No derivative of
log |h|² is evaluated there.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {U : Set (ι → ℂ)}
  {P : (ι → ℂ) → ℝ} {h : (ι → ℂ) → ℂ} {b : ℝ}

/-- A C² reference potential suffices. The statement makes sense for
any real δ, with no positivity condition on the reference Hessian. -/
theorem dbarWeight_current_of_log (op : IsOpen U)
    (sm : ContDiffOn ℝ 2 P U) (reg : ∀ y ∈ U, ContDiffAt ℂ 2 h y)
    (nz : ∀ᵐ y ∂ν.restrict U, h y ≠ 0)
    (loc : LocallyIntegrableOn (fun y => Real.log (‖h y‖ ^ 2)) U ν)
    (p : ι → ℂ) (δ : ℝ) (hb : b ≤ 2) :
    LocallyIntegrableOn (dbarWeight P p h δ b 0) U ν ∧
    PositiveLeviCurrent ν U (fun y => dbarWeight P p h δ b 0 y - δ * P y) := by
  have base : LocallyIntegrableOn (fun y => δ * P y) U ν :=
    (sm.continuousOn.const_mul _).locallyIntegrableOn op.measurableSet
  have c : LocallyIntegrableOn (fun _ => δ * P p) U ν :=
    continuousOn_const.locallyIntegrableOn op.measurableSet
  have int : LocallyIntegrableOn (dbarWeight P p h δ b 0) U ν := by
    unfold dbarWeight
    simpa only [add_zero, Pi.add_def, Pi.sub_def, Pi.smul_def, smul_eq_mul] using
      (base.add (loc.smul (1-b/2))).sub c
  refine ⟨int,?_⟩
  let ε (n : ℕ) := 1 / (n+1 : ℝ)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) (y) := dbarWeight P p h δ b (ε n) y - δ * P y
  refine PositiveLeviCurrent.of_ae_limit (f := f) op (int.sub base) ?_ ?_ ?_
  · intro n
    have cur (y) (hy : y ∈ U) := dbarWeight_curvature p δ hb (he n)
      (sm.contDiffAt (op.mem_nhds hy)) (reg y hy)
    have diff : ContDiffOn ℝ 2 (dbarWeight P p h δ b (ε n)) U :=
      fun y hy => (cur y hy).1.contDiffWithinAt
    exact ((line_curvature_iff ν op diff sm δ).mpr fun y hy => (cur y hy).2).weak
  · filter_upwards [nz] with y hy
    intro n
    have hp := pow_pos (norm_pos_iff.mpr hy) 2
    have hi : ε n ≤ ε 0 := by
      simp only [ε, Nat.cast_zero, zero_add, div_one]
      exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact ⟨sub_le_sub_right (dbarWeight_mono P p δ hb
      (by simpa using hp) (he n).le) _, sub_le_sub_right
        (dbarWeight_mono P p δ hb (add_pos hp (he n)) hi) _⟩
  · filter_upwards [nz] with y hy
    have hp := pow_pos (norm_pos_iff.mpr hy) 2
    have dl := (tendsto_const_nhds (x := ‖h y‖^2) |>.add small).log
      (show ‖h y‖^2 + 0 ≠ 0 by simpa using hp.ne')
    exact ((tendsto_const_nhds.add (dl.const_mul (1-b/2))).sub_const _).sub_const _

/-- A single nonzero value on the ball suffices for the logarithmic
pole. Both local integrability and the curvature bound hold across the divisor. -/
theorem dbarWeight_current {z p : ι → ℂ} {R : ℝ}
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (sm : ContDiffOn ℝ 2 P (Metric.ball z R))
    (reg : ∀ y ∈ Metric.ball z R, ContDiffAt ℂ 2 h y)
    (hp : p ∈ Metric.ball z R) (val : h p ≠ 0) (δ : ℝ) (hb : b ≤ 2) :
    LocallyIntegrableOn (dbarWeight P p h δ b 0) (Metric.ball z R) ν ∧
    PositiveLeviCurrent ν (Metric.ball z R)
      (fun y => dbarWeight P p h δ b 0 y - δ * P y) :=
  dbarWeight_current_of_log Metric.isOpen_ball sm reg (holomorphic_ae_ne ν reg hp val)
    (holomorphic_log_sq_locallyIntegrableOn ν reg hp val) p δ hb

end Kahler
