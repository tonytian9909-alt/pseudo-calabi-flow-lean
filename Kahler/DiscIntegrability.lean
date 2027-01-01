module

public import Kahler.DiscAlpha
import Kahler.DiscPotential
import Kahler.LogKernelDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Exponential integrability of negative subharmonic functions

An explicit exponent is the area of the unit disc divided by twice
the uniform mass bound for the localized Laplacian. In particular the
exponent does not depend on the smoothing radius or the actual mass.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set InnerProductSpace Laplacian

private theorem disc_volume_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (closedBall (0 : ℂ) r) :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne

private theorem disc_exp_le {a M u W : ℝ} (hM : 0 < M)
    (h : a * (-u - 1) ≤ W + M) :
    Real.exp (-(a/M) * u) ≤ Real.exp (1+a/M) * Real.exp (W/M) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith only [h]

theorem discAlpha : DiscAlpha := by
  intro B hB
  obtain ⟨D,hD,bd⟩ := Disc.bounds
  let a := volume.real (closedBall (0 : ℂ) 1) / 2
  let M := D * (volume.real (closedBall (0 : ℂ) 3) * B)
  have hM : 0 < M := mul_pos hD (mul_pos (disc_volume_pos (by norm_num)) hB)
  have ha : 0 < a := half_pos (disc_volume_pos (by norm_num))
  let C := volume.real (closedBall (0 : ℂ) 1) + ∫ z in closedBall (0 : ℂ) 6, ‖z‖⁻¹
  have hC : 0 < C := add_pos_of_pos_of_nonneg (disc_volume_pos (by norm_num))
    (integral_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _))
  refine ⟨a/M, Real.exp (1+a/M) * C, div_pos ha hM, mul_pos (Real.exp_pos _) hC,?_⟩
  intro u reg lap top low
  have mass := Disc.density_mass_le reg lap top low hD (fun y hy => (bd y hy).1)
  obtain ⟨δ,hδ,pot⟩ := Disc.potential_bound reg lap top low hD (fun y hy => (bd y hy).2)
  obtain ⟨int,cap⟩ := log_kernel_density_le hM hδ (Disc.density_continuous reg)
    (Disc.density_nonneg lap) mass
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (Real.exp_pos (1+a/M)).le)
  rw [← integral_const_mul]
  have cu : ContinuousOn u (closedBall (0 : ℂ) 1) := fun z hz =>
    (reg z (closedBall_subset_closedBall (by norm_num) hz)).continuousAt.continuousWithinAt
  apply setIntegral_mono_on
    ((continuousOn_const.mul cu).rexp.integrableOn_compact (isCompact_closedBall _ _))
    (int.const_mul _) measurableSet_closedBall
  exact fun x hx => disc_exp_le hM (pot x hx)

end Kahler
